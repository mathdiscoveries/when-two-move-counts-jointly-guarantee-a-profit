/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Replace

/-!
# Bounding the shortfall under arbitrary price laws

Keep an event of integrable duration and replace its complement. Any
guarantee against short laws then bounds the shortfall from the fine
travel allowance on that event. Exhausting the region of positive
shortfall yields an integrable lower bound.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

namespace Game
noncomputable section
variable {L N x : ℕ} {d : Fin (L+1) → ℕ} {m : Fin (L+1) → ℝ} {c v : ℝ}
  {Q : Measure (ℕ → ℤ)} {p : Pure}

def allowance (N a : ℕ) (c : ℝ) (ω : ℕ → ℤ) : ℝ :=
  ((1+2*c)*a) * countAt N a ω

theorem event_bound (hd : IsGrid N x d) (hQ : Q ∈ lawsWithMeans N x d m) (hc : 0 ≤ c)
    (hp : ∀ P : Short N x d m, v ≤ ∫ ω, payoff N c p ω ∂P.val)
    {s : Set (ℕ → ℤ)} (hs : NullMeasurableSet s Q) (ht : Integrable (duration N) (Q.restrict s)) :
    Integrable (payoff N c p) (Q.restrict s) ∧
      (∫ ω in s, allowance N (d 0) c ω - payoff N c p ω ∂Q) ≤
        (∫ ω, allowance N (d 0) c ω ∂Q) - v := by
  obtain ⟨P,hP,hT,he⟩ := splice hd hQ hs
  have ht' := ht.add_measure hT
  have hi := pure_integrable hP.1 hd.start_pos hd.start_lt ht' hc p
  obtain ⟨hi₁,hi₂⟩ := integrable_add_measure.mp hi
  refine ⟨hi₁,?_⟩
  have hb := hp ⟨_,hP,ht'⟩
  dsimp only at hb
  rw [integral_add_measure hi₁ hi₂] at hb
  have hw : ∀ᵐ ω ∂P, IsPricePath N x ω := (ae_add_measure_iff.mp hP.1.2).2
  have hu : (∫ ω, payoff N c p ω ∂P) ≤ ∫ ω in sᶜ, allowance N (d 0) c ω ∂Q := by
    have hl : (payoff N c p) ≤ᵐ[P] fun ω => (1+2*c)*duration N ω :=
      hw.mono fun _ h => (le_abs_self _).trans (profit_bound h hd.start_pos hd.start_lt hc _ _)
    refine (integral_mono_ae hi₂ (hT.const_mul (1+2*c)) hl).trans_eq ?_
    unfold allowance
    rw [integral_const_mul,he, integral_const_mul, mul_assoc]
  have ha : Integrable (allowance N (d 0) c) Q := (hQ.2 0).1.const_mul _
  rw [integral_sub ha.restrict hi₁]
  linarith only [hb,hu,integral_add_compl₀ hs ha]

theorem lower_integrable (hd : IsGrid N x d) (hQ : Q ∈ lawsWithMeans N x d m) (hc : 0 ≤ c)
    (hp : ∀ P : Short N x d m, v ≤ ∫ ω, payoff N c p ω ∂P.val) :
    ∃ g : (ℕ → ℤ) → ℝ, Integrable g Q ∧ (∀ ω, g ω ≤ payoff N c p ω) ∧
      v ≤ ∫ ω, g ω ∂Q := by
  have : IsProbabilityMeasure Q := hQ.1.1
  let a := allowance N (d 0) c
  let f := payoff N c p
  let b := fun ω => max (a ω - f ω) 0
  let B := (∫ ω, a ω ∂Q) - v
  have ha : Integrable a Q := (hQ.2 0).1.const_mul _
  have hf : Measurable f := measurable_payoff p
  have hb (ω) : 0 ≤ b ω := le_max_right _ _
  let U := {ω | f ω ≤ a ω}
  have hu : NullMeasurableSet U Q := nullMeasurableSet_le hf.aemeasurable ha.aemeasurable
  let S := fun n => U ∩ {ω | settleTime N ω ≤ n}
  have hs (n) : NullMeasurableSet (S n) Q :=
    hu.inter (measurableSet_le (measurable_settlement N) measurable_const).nullMeasurableSet
  have he (n) : Integrable b (Q.restrict (S n)) ∧ (∫ ω in S n, b ω ∂Q) ≤ B := by
    have ht : Integrable (duration N) (Q.restrict (S n)) := by
      apply (integrable_const (n : ℝ)).mono'
        ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_settlement N)).aestronglyMeasurable
      filter_upwards [ae_restrict_mem₀ (hs n)] with ω hw
      rw [Real.norm_eq_abs,abs_of_nonneg (by simp)]
      exact Nat.cast_le.mpr hw.2
    obtain ⟨hi,hl⟩ := event_bound hd hQ hc hp (hs n) ht
    have heq : b =ᵐ[Q.restrict (S n)] fun ω => a ω - f ω :=
      (ae_restrict_mem₀ (hs n)).mono fun ω h => max_eq_left (sub_nonneg.mpr h.1)
    exact ⟨(ha.restrict.sub hi).congr heq.symm,(integral_congr_ae heq).le.trans hl⟩
  have hB : 0 ≤ B := (integral_nonneg fun ω => hb ω).trans (he 0).2
  have hlin : (∫⁻ ω, ENNReal.ofReal (b ω) ∂Q) ≤ ENNReal.ofReal B := by
    have hcov : ⋃ n, S n = U := Set.ext fun ω =>
      ⟨fun h => (Set.mem_iUnion.mp h).choose_spec.1,
       fun h => Set.mem_iUnion.mpr ⟨settleTime N ω,h,le_refl (settleTime N ω)⟩⟩
    have hg : Monotone S := fun _ _ h _ hw => ⟨hw.1,le_trans hw.2 h⟩
    rw [← lintegral_add_compl₀ _ hu]
    have hz : (∫⁻ ω in Uᶜ, ENNReal.ofReal (b ω) ∂Q) = 0 := by
      rw [← lintegral_zero (μ := Q.restrict Uᶜ)]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem₀ hu.compl] with ω hω
      have hh : a ω < f ω := lt_of_not_ge hω
      simp [b, max_eq_right (sub_nonpos.mpr hh.le)]
    rw [hz,add_zero,← hcov,setLIntegral_iUnion_of_directed _ hg.directed_le]
    apply iSup_le
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (he n).1 (Filter.Eventually.of_forall hb)]
    exact ENNReal.ofReal_le_ofReal (he n).2
  have hi : Integrable b Q := by
    refine ⟨((ha.aestronglyMeasurable.sub hf.aestronglyMeasurable).sup
      aestronglyMeasurable_const),?_⟩
    unfold HasFiniteIntegral
    simp only [Real.enorm_of_nonneg (hb _)]
    exact lt_of_le_of_lt hlin ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hb),
    ENNReal.ofReal_le_ofReal_iff hB] at hlin
  refine ⟨fun ω => a ω - b ω,ha.sub hi,fun ω => sub_le_comm.mp (le_max_left _ _),?_⟩
  rw [integral_sub ha hi]
  exact le_sub_comm.mp hlin

end
end Game

end CoarseMoveCountTradeableVolatilitySynthesis

