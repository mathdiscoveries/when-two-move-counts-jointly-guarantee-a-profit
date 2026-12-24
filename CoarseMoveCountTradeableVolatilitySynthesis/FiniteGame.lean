/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.CompactGame
public import CoarseMoveCountTradeableVolatilitySynthesis.Pure
public import CoarseMoveCountTradeableVolatilitySynthesis.Timely

/-!
# A common bound for all laws of finite expected duration

The count constraints are affine in the price law. For the trader,
mixing the positions can only reduce the turnover charge relative to
mixing the profits. This verifies both hypotheses of the compact game.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


namespace Game
noncomputable section
variable {L N x : ℕ} {d : Fin (L+1) → ℕ} {m : Fin (L+1) → ℝ} {c : ℝ}

/-- Admissible price laws with integrable settlement time. -/
abbrev Short (N x : ℕ) (d : Fin (L+1) → ℕ) (m : Fin (L+1) → ℝ) :=
  {Q // Q ∈ lawsWithMeans N x d m ∧ Integrable (fun ω => (settleTime N ω : ℝ)) Q}

theorem mix_short (P Q : Short N x d m) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) : ENNReal.ofReal a • P.val + ENNReal.ofReal b • Q.val ∈
      lawsWithMeans N x d m := by
  obtain ⟨P,⟨⟨hP,hP'⟩,hp⟩,_⟩ := P
  obtain ⟨Q,⟨⟨hQ,hQ'⟩,hq⟩,_⟩ := Q
  refine ⟨⟨⟨?_⟩,?_⟩,?_⟩
  · rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,hP.measure_univ,hQ.measure_univ,
      smul_eq_mul,smul_eq_mul,mul_one,mul_one,← ENNReal.ofReal_add ha hb,hab,ENNReal.ofReal_one]
  · rw [ae_add_measure_iff]
    simp only [ae_iff,Measure.smul_apply,smul_eq_mul] at hP' hQ' ⊢
    simp [hP',hQ']
  · intro i
    have h₁ := (hp i).1.smul_measure (ENNReal.ofReal_ne_top (r := a))
    have h₂ := (hq i).1.smul_measure (ENNReal.ofReal_ne_top (r := b))
    refine ⟨h₁.add_measure h₂,?_⟩
    rw [integral_add_measure h₁ h₂,integral_smul_measure,integral_smul_measure,
      ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb,smul_eq_mul,smul_eq_mul,
      (hp i).2,(hq i).2,← add_mul,hab,one_mul]

theorem mixed (hd : IsGrid N x d) (hc : 0 ≤ c) (v : ℝ) : Mixtures
    (fun (p : Pure) (Q : Short N x d m) => (∫ ω, payoff N c p ω ∂Q.val) - v) := by
  have hi (p) (Q : Short N x d m) :=
    pure_integrable Q.property.1.1 hd.start_pos hd.start_lt Q.property.2 hc p
  constructor
  · intro p q a b ha hb hab
    obtain ⟨r,hr⟩ := mix_pure (N := N) p q a b ha hb hab hc
    refine ⟨r,fun Q => ?_⟩
    have he := integral_mono (((hi p Q).const_mul a).add ((hi q Q).const_mul b)) (hi r Q) hr
    simp only [Pi.add_apply] at he
    rw [integral_add ((hi p Q).const_mul a) ((hi q Q).const_mul b),integral_const_mul,
      integral_const_mul] at he
    linear_combination he - v * hab
  · intro P Q a b ha hb hab
    have ha' := ENNReal.ofReal_ne_top (r := a)
    have hb' := ENNReal.ofReal_ne_top (r := b)
    refine ⟨⟨_,mix_short P Q a b ha hb hab,
      (P.property.2.smul_measure ha').add_measure (Q.property.2.smul_measure hb')⟩,?_⟩
    intro p
    dsimp only
    rw [integral_add_measure ((hi p P).smul_measure ha') ((hi p Q).smul_measure hb'),
      integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb,
      smul_eq_mul,smul_eq_mul]
    linear_combination v * hab

theorem short_alternative (hd : IsGrid N x d) (hc : 0 ≤ c) (v : ℝ) :
    (∃ Q : Short N x d m, CapsEveryRule N c Q.val v) ∨
    ∃ p : Pure, ∀ Q : Short N x d m, v ≤ ∫ ω, payoff N c p ω ∂Q.val := by
  by_cases h : ∃ Q : Short N x d m, CapsEveryRule N c Q.val v
  · exact .inl h
  right
  have hh (Q : Short N x d m) : ∃ p : Pure, 0 < (∫ ω, payoff N c p ω ∂Q.val) - v := by
    by_contra! he
    apply h
    refine ⟨Q,cap_of_seed_bound Q.property.1.1 hd.start_pos hd.start_lt Q.property.2 hc ?_⟩
    intro H s
    simpa only [profit_fixed,sub_nonpos] using he (fixSeed H s)
  obtain ⟨p,hp⟩ := simultaneous (mixed (m := m) hd hc v)
    (fun Q => (continuous_average Q.property.1.1 hd.start_pos hd.start_lt Q.property.2 hc).sub
      continuous_const) hh
  exact ⟨p,fun Q => sub_nonneg.mp (hp Q)⟩

end
end Game

end CoarseMoveCountTradeableVolatilitySynthesis

