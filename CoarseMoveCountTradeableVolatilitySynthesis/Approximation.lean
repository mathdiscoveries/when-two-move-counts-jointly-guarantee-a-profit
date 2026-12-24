/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Shortfall
public import CoarseMoveCountTradeableVolatilitySynthesis.Envelope

/-!
# A simultaneous upper bound near the game value

For any real number strictly above the game value the compact game
alternative must supply a short law. Otherwise the same deterministic
rule would guarantee that number even on laws of infinite mean duration.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

namespace Game
noncomputable section
variable {L N x : ℕ} {d : Fin (L+1) → ℕ} {m : Fin (L+1) → ℝ} {c v : ℝ}
  {Q : Measure (ℕ → ℤ)} {p : Pure}

theorem dominated {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
    (hg : Integrable g P) (hl : ∀ a, g a ≤ f a) :
    HasExtendedMean P f ∧ ((∫ a, g a ∂P : ℝ) : EReal) ≤ extendedMean P f := by
  have h₁ : (∫⁻ a, ENNReal.ofReal (-f a) ∂P) ≤ ∫⁻ a, ENNReal.ofReal (-g a) ∂P :=
    lintegral_mono fun a => ENNReal.ofReal_le_ofReal (neg_le_neg (hl a))
  have h₂ : (∫⁻ a, ENNReal.ofReal (g a) ∂P) ≤ ∫⁻ a, ENNReal.ofReal (f a) ∂P :=
    lintegral_mono fun a => ENNReal.ofReal_le_ofReal (hl a)
  refine ⟨.inr (lt_of_le_of_lt h₁ (lt_top_iff_ne_top.mpr (finite_pos hg.neg))).ne,?_⟩
  rw [← extended_integral hg]
  exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h₂)
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h₁)

theorem extended_guarantee (hd : IsGrid N x d) (hQ : Q ∈ lawsWithMeans N x d m) (hc : 0 ≤ c)
    (hp : ∀ P : Short N x d m, v ≤ ∫ ω, payoff N c p ω ∂P.val) :
    HasExtendedMean ((pureRule p).seedLaw.prod Q)
      (fun a => profit N c (pureRule p) a.1 a.2) ∧ (v : EReal) ≤ expectedProfit N c (pureRule p) Q := by
  have : IsProbabilityMeasure Q := hQ.1.1
  have : IsProbabilityMeasure (pureRule p).seedLaw := (pureRule p).isProbability
  obtain ⟨g,hg,hl,he⟩ := lower_integrable hd hQ hc hp
  have ho (a : ℝ × (ℕ → ℤ)) : g a.2 ≤ profit N c (pureRule p) a.1 a.2 := by
    rw [pure_profit]
    exact hl _
  obtain ⟨hi,hb⟩ := dominated (hg.comp_snd (pureRule p).seedLaw) ho
  refine ⟨hi,le_trans (EReal.coe_le_coe_iff.mpr he) ?_⟩
  rw [integral_fun_snd,probReal_univ,one_smul] at hb
  exact hb

theorem cap_above (hd : IsGrid N x d) (hc : 0 ≤ c)
    (hv : guaranteedValue N c (lawsWithMeans N x d m) < (v : EReal)) :
    ∃ Q : Short N x d m, CapsEveryRule N c Q.val v := by
  rcases short_alternative (m := m) hd hc v with h | ⟨p,hp⟩
  · exact h
  exfalso
  apply (not_le.mpr hv)
  have he := fun Q hQ => extended_guarantee hd (Q := Q) hQ hc hp
  exact le_iSup_of_le (pureRule p) (le_iSup_of_le (fun Q hQ => (he Q hQ).1)
    (le_iInf fun Q => le_iInf fun hQ => (he Q hQ).2))

theorem value_finite (hd : IsGrid N x d) (hc : 0 ≤ c) (hm : ∀ i, 0 ≤ gap N x d m i) :
    ∃ v : ℝ, guaranteedValue N c (lawsWithMeans N x d m) = (v : EReal) := by
  obtain ⟨Q,hQ,ht⟩ := hd.realize hm
  let u := ∫ ω, (1+2*c)*duration N ω ∂Q
  have hu : CapsEveryRule N c Q u := by
    apply cap_of_seed_bound hQ.1 hd.start_pos hd.start_lt ht hc
    intro H s
    have hi := pure_integrable hQ.1 hd.start_pos hd.start_lt ht hc (fixSeed H s)
    simp only [show payoff N c (fixSeed H s) = profit N c H s from funext (profit_fixed N c H s)] at hi
    exact integral_mono_ae hi (ht.const_mul _) (hQ.1.2.mono fun ω hw =>
      (le_abs_self _).trans (profit_bound hw hd.start_pos hd.start_lt hc H s))
  have hl := value_nonneg N c (lawsWithMeans N x d m)
  have hb := value_le_cap hQ hu
  exact ⟨_,(EReal.coe_toReal (lt_top_iff_ne_top.mp (hb.trans_lt (EReal.coe_lt_top _)))
    (ne_of_gt (lt_of_lt_of_le (by simp) hl))).symm⟩

end
end Game

/-- For each `ε > 0` one price law with exactly the means `m` and a finite expected settlement time
bounds the expected profit of every rule by the value plus `ε`. -/
theorem nearly_attaining_law {L N x : ℕ} {d : Fin (L + 1) → ℕ} (hd : IsGrid N x d) {c : ℝ}
    (hc : 0 ≤ c) {m : Fin (L + 1) → ℝ} (hm : ∀ i, 0 ≤ gap N x d m i) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q ∈ lawsWithMeans N x d m, Integrable (fun ω => (settleTime N ω : ℝ)) Q ∧
      CapsEveryRule N c Q (guaranteedValue N c (lawsWithMeans N x d m) + (ε : EReal)) := by
  obtain ⟨v,hv⟩ := Game.value_finite hd hc hm
  rw [hv,← EReal.coe_add]
  obtain ⟨Q,hQ⟩ := Game.cap_above (m := m) (v := v+ε) hd hc
    (by rw [hv,EReal.coe_lt_coe_iff]; linarith)
  exact ⟨Q.val,Q.property.1,Q.property.2,hQ⟩

end CoarseMoveCountTradeableVolatilitySynthesis

