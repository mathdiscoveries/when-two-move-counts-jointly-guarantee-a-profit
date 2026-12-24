/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Approximation
public import CoarseMoveCountTradeableVolatilitySynthesis.Refine

/-!
# Bounds attained by one law

For means `m` we record the numbers `v` such that one law of finite expected duration bounds
every rule by `v`. These pairs form a convex set that is closed upwards in `v`.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

variable {L N x : ℕ} {d : Fin (L+1) → ℕ} {m n : Fin (L+1) → ℝ} {c v w : ℝ}

/-- One price law with means `m` and finite expected duration bounds every rule by `v`. -/
def Attain (N x : ℕ) (d : Fin (L+1) → ℕ) (c : ℝ) (m : Fin (L+1) → ℝ) (v : ℝ) : Prop :=
  ∃ Q ∈ lawsWithMeans N x d m, Integrable (fun ω => (settleTime N ω : ℝ)) Q ∧
    CapsEveryRule N c Q (v : EReal)

theorem CapsEveryRule.mono {Q} {v w : EReal} (h : CapsEveryRule N c Q v) (hw : v ≤ w) :
    CapsEveryRule N c Q w := fun H hH => (h H hH).trans hw

theorem Attain.mono (h : Attain N x d c m v) (hw : v ≤ w) : Attain N x d c m w := by
  obtain ⟨Q,hQ,ht,hc⟩ := h
  exact ⟨Q,hQ,ht,hc.mono (EReal.coe_le_coe_iff.mpr hw)⟩

theorem Attain.value_le (h : Attain N x d c m v) :
    guaranteedValue N c (lawsWithMeans N x d m) ≤ (v : EReal) := by
  obtain ⟨Q,hQ,_,hc⟩ := h
  exact value_le_cap hQ hc

theorem Attain.gaps (h : Attain N x d c m v) (hd : IsGrid N x d) : ∀ i, 0 ≤ gap N x d m i := by
  obtain ⟨Q,hQ,_⟩ := h
  exact hd.necessary hQ

theorem Attain.nonneg (h : Attain N x d c m v) : 0 ≤ v :=
  EReal.coe_nonneg.mp ((value_nonneg _ _ _).trans h.value_le)

theorem cap_payoff (hd : IsGrid N x d) (hc : 0 ≤ c) {Q} (hQ : Q ∈ lawsWithMeans N x d m)
    (ht : Integrable (fun ω => (settleTime N ω : ℝ)) Q) :
    CapsEveryRule N c Q (v : EReal) ↔ ∀ p : Game.Pure, ∫ ω, Game.payoff N c p ω ∂Q ≤ v := by
  have : IsProbabilityMeasure Q := hQ.1.1
  constructor
  · intro h p
    have : IsProbabilityMeasure (Game.pureRule p).seedLaw := (Game.pureRule p).isProbability
    have hi := finite_profit hQ.1 hd.start_pos hd.start_lt ht hc (Game.pureRule p)
    have he := h _ (extended_defined hi)
    rw [expectedProfit,extended_integral hi,EReal.coe_le_coe_iff] at he
    simp only [Game.pure_profit] at he
    rwa [integral_fun_snd,probReal_univ,one_smul] at he
  · intro h
    apply cap_of_seed_bound hQ.1 hd.start_pos hd.start_lt ht hc
    intro H s
    simpa only [Game.profit_fixed] using h (Game.fixSeed H s)

theorem Attain.mix (hd : IsGrid N x d) (hc : 0 ≤ c) (h₁ : Attain N x d c m v)
    (h₂ : Attain N x d c n w) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    Attain N x d c (fun i => a * m i + b * n i) (a*v+b*w) := by
  obtain ⟨P,hP,hT,hp⟩ := h₁
  obtain ⟨Q,hQ,hU,hq⟩ := h₂
  have ha' := ENNReal.ofReal_ne_top (r := a)
  have hb' := ENNReal.ofReal_ne_top (r := b)
  have hR : ENNReal.ofReal a • P + ENNReal.ofReal b • Q ∈
      lawsWithMeans N x d (fun i => a * m i + b * n i) := by
    refine ⟨⟨⟨?_⟩,?_⟩,fun i => ?_⟩
    · rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,hP.1.1.measure_univ,
        hQ.1.1.measure_univ,smul_eq_mul,smul_eq_mul,mul_one,mul_one,← ENNReal.ofReal_add ha hb,hab,
        ENNReal.ofReal_one]
    · rw [ae_add_measure_iff]
      exact ⟨Measure.ae_smul_measure hP.1.2 _,Measure.ae_smul_measure hQ.1.2 _⟩
    · have h₁ := (hP.2 i).1.smul_measure ha'
      have h₂ := (hQ.2 i).1.smul_measure hb'
      refine ⟨h₁.add_measure h₂,?_⟩
      rw [integral_add_measure h₁ h₂,integral_smul_measure,integral_smul_measure,
        ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb,smul_eq_mul,smul_eq_mul,
        (hP.2 i).2,(hQ.2 i).2]
  have hV := (hT.smul_measure ha').add_measure (hU.smul_measure hb')
  refine ⟨_,hR,hV,(cap_payoff hd hc hR hV).mpr fun p => ?_⟩
  have hi := (Game.pure_integrable hP.1 hd.start_pos hd.start_lt hT hc p).smul_measure ha'
  have hj := (Game.pure_integrable hQ.1 hd.start_pos hd.start_lt hU hc p).smul_measure hb'
  rw [integral_add_measure hi hj,integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb,smul_eq_mul,smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ((cap_payoff hd hc hP hT).mp hp p) ha)
    (mul_le_mul_of_nonneg_left ((cap_payoff hd hc hQ hU).mp hq p) hb)

/-- Supplies the auxiliary law of Section 4, which carries the small weight left over after a
circulation is attached. -/
theorem attain_some (hd : IsGrid N x d) (hc : 0 ≤ c) (hm : ∀ i, 0 ≤ gap N x d m i) :
    ∃ v, Attain N x d c m v := by
  obtain ⟨v,hv⟩ := Game.value_finite hd hc hm
  obtain ⟨Q,hQ,ht,hcap⟩ := nearly_attaining_law hd hc hm one_pos
  exact ⟨v+1,Q,hQ,ht,by rwa [hv,← EReal.coe_add] at hcap⟩

theorem attain_near (hd : IsGrid N x d) (hc : 0 ≤ c) (hm : ∀ i, 0 ≤ gap N x d m i)
    (hv : guaranteedValue N c (lawsWithMeans N x d m) = (v : EReal)) {ε : ℝ} (hε : 0 < ε) :
    Attain N x d c m (v+ε) := by
  obtain ⟨Q,hQ,ht,hcap⟩ := nearly_attaining_law hd hc hm hε
  exact ⟨Q,hQ,ht,by rwa [hv,← EReal.coe_add] at hcap⟩

namespace Net
open scoped Classical

/-- Restates `Net.law` in terms of `Attain`, the form in which bounds are mixed and compared. -/
theorem attain {F : Arcs L} {α : Node L →₀ ℝ} {b : ℝ} (hd : IsGrid N x d) (hc : 0 ≤ c)
    (h : IsNet (N / d 0) (IsGrid.scales d) (c / d 0) F α)
    (hs : ∀ u, α u ≠ 0 → u.1 = fun _ => ((x / d 0 : ℕ) : ℤ)) (h₁ : pair (fun _ => 1) α = 1)
    (hr : Reach F α) (hb : CostLe F b) : Attain N x d c (fun i => count i F) (d 0 * b) :=
  law hd hc h hs h₁ hr hb

end Net

namespace IsGrid

/-- Used to apply the grid lemmas to the graph of the program, whose prices are in units of the
finest scale. -/
theorem normal (hd : IsGrid N x d) : IsGrid (N / d 0) (x / d 0) (scales d) := by
  have hp := hd.scale_pos
  have hdv (j) : d 0 * scales d j = d j := Nat.mul_div_cancel' (hd.divides (Fin.zero_le j))
  have hN : d 0 * (N / d 0) = N := Nat.mul_div_cancel' (hd.divides_end 0)
  have hx : d 0 * (x / d 0) = x := Nat.mul_div_cancel' (hd.divides_start 0)
  refine ⟨Nat.pos_of_mul_pos_left (hx.symm ▸ hd.start_pos),?_,?_,?_,fun i => ?_,?_,?_,?_⟩
  · exact (Nat.mul_lt_mul_left hp).mp (by rw [hN,hx]; exact hd.start_lt)
  · exact Nat.pos_of_mul_pos_left ((hdv 0).symm ▸ hd.pos 0)
  · exact fun i j hij => (Nat.mul_lt_mul_left hp).mp (by rw [hdv,hdv]; exact hd.strictMono hij)
  · exact (Nat.mul_dvd_mul_iff_left hp).mp (by rw [hdv,hdv]; exact hd.dvd_succ i)
  · exact (Nat.mul_dvd_mul_iff_left hp).mp (by rw [hdv,hx]; exact hd.dvd_start)
  · exact (Nat.mul_dvd_mul_iff_left hp).mp (by rw [hdv,hN]; exact hd.dvd_end)
  · have := hd.three_le
    rwa [← hN,← hdv (Fin.last L),Nat.mul_div_mul_left _ _ hp] at this

theorem scales_zero (hd : IsGrid N x d) : scales d 0 = 1 := Nat.div_self hd.scale_pos

theorem scale_mul (hd : IsGrid N x d) (j) : d 0 * scales d j = d j :=
  Nat.mul_div_cancel' (hd.divides (Fin.zero_le j))

/-- Used where means are added or mixed, since these comparisons are linear in the means. -/
theorem gaps_iff (hd : IsGrid N x d) :
    (∀ i, 0 ≤ gap N x d m i) ↔
      (∀ i : Fin L, (d i.succ : ℝ) * m i.succ ≤ d i.castSucc * m i.castSucc) ∧
        ((min x (N-x) : ℕ) : ℝ) ≤ d (Fin.last L) * m (Fin.last L) := by
  have hp (i) : (0 : ℝ) < d i := by exact_mod_cast hd.pos i
  have h₁ (i : Fin L) := hd.scaled_gap m i
  have h₂ := hd.scaled_last m
  constructor
  · intro h
    refine ⟨fun i => ?_,?_⟩
    · have := mul_nonneg (hp i.castSucc).le (h i.castSucc)
      linarith [h₁ i]
    · have := mul_nonneg (hp (Fin.last L)).le (h (Fin.last L))
      linarith
  · rintro ⟨h,h'⟩ i
    refine nonneg_of_mul_nonneg_right ?_ (hp i)
    cases i using Fin.lastCases with
    | last => linarith
    | cast i => linarith [h₁ i,h i]

theorem gap_scales (hd : IsGrid N x d) (m : Fin (L+1) → ℝ) :
    (∀ i, 0 ≤ gap N x d m i) ↔ ∀ i, 0 ≤ gap (N / d 0) (x / d 0) (scales d) m i := by
  have hp : (0 : ℝ) < d 0 := by exact_mod_cast hd.scale_pos
  rw [hd.gaps_iff,hd.normal.gaps_iff]
  have hs (i) : (d i : ℝ) * m i = d 0 * (scales d i * m i) := by
    rw [← mul_assoc,← Nat.cast_mul,hd.scale_mul]
  have ha : ((min x (N-x) : ℕ) : ℝ) = d 0 * (min (x / d 0) (N / d 0 - x / d 0) : ℕ) := by
    rw [← Nat.cast_mul,← Nat.mul_min_mul_left,Nat.mul_sub,Nat.mul_div_cancel' (hd.divides_end 0),
      Nat.mul_div_cancel' (hd.divides_start 0)]
  simp only [hs,ha,mul_le_mul_iff_right₀ hp]

end IsGrid

end CoarseMoveCountTradeableVolatilitySynthesis
