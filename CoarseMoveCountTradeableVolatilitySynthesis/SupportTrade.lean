/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.PathBounds
public import CoarseMoveCountTradeableVolatilitySynthesis.Expectation
public import CoarseMoveCountTradeableVolatilitySynthesis.Feasibility

/-!
# Integrating a supporting inequality

Each count is integrable under the prescribed law. Its mean determines the
expected charge. Forms with zero cost coefficient yield a zero position and
therefore impose a necessary condition on the mean vector.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


namespace LP
open IsGrid
variable {L N x : ℕ} {d : Fin (L+1) → ℕ} {l : Data L →ₗ[ℝ] ℝ} {c : ℝ}

theorem Support.expected (hd : IsGrid N x d) (hc : 0 ≤ c)
    (h : Support (N/d 0) (x/d 0) (scales d) (c/d 0) l) (hl : l (costDir L) ≤ 1) :
    ∃ (g : (Fin (L+1) → ℤ) → ℝ → ℝ) (H : Rule), FollowsReferences d g H ∧
      (∀ s ω t, |holding H s ω t| ≤ l (costDir L)) ∧
      ∀ m Q, Q ∈ lawsWithMeans N x d m →
      Integrable (fun a : ℝ × (ℕ → ℤ) => profit N c H a.1 a.2) (H.seedLaw.prod Q) ∧
        (d 0 : ℝ) * -l (rhs m) ≤ ∫ a, profit N c H a.1 a.2 ∂H.seedLaw.prod Q := by
  obtain ⟨g,H,hH,hb,hp⟩ := h.trader hd hc hl
  refine ⟨g,H,hH,hb,?_⟩
  intro m Q hQ
  have : IsProbabilityMeasure Q := hQ.1.1
  have : IsProbabilityMeasure H.seedLaw := H.isProbability
  let F := fun i ω => price l i * (moveCount N (d i) ω : ℝ)
  have hi (i) (_ : i ∈ (univ : Finset (Fin (L+1)))) : Integrable (F i) Q :=
    (hQ.2 i).1.const_mul _
  have hs := integrable_finsetSum univ hi
  let b := fun ω => (d 0 : ℝ) * (-l (rhs 0) + ∑ i, F i ω)
  have hu : Integrable b Q := ((integrable_const _).add hs).const_mul _
  let π := fun a : ℝ × (ℕ → ℤ) => profit N c H a.1 a.2
  have h₁ : (fun a => b a.2) ≤ᵐ[H.seedLaw.prod Q] π := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hQ.1.2] with a ha
    exact h.path_lower hd hc ha hH (hp a.1 a.2)
  have hπ : Integrable π (H.seedLaw.prod Q) := by
    apply integrable_of_le_of_le (measurable_profit _ _ _).aestronglyMeasurable h₁ _
      (hu.comp_snd _) (((hQ.2 0).1.const_mul (d 0 : ℝ)).comp_snd _)
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hQ.1.2] with a ha
    exact hH.upper hd ha hc _
  refine ⟨hπ,?_⟩
  have he := integral_mono_ae (hu.comp_snd H.seedLaw) hπ h₁
  rw [integral_fun_snd,probReal_univ,one_smul] at he
  have heq : ∫ ω, b ω ∂Q = (d 0 : ℝ) * -l (rhs m) := by
    unfold b
    rw [integral_const_mul,integral_add (integrable_const _) hs,integral_const,
      probReal_univ,one_smul,integral_finsetSum _ hi,eval_rhs l m]
    have he' (i) : ∫ ω, F i ω ∂Q = -(l (countDir i) * m i) := by
      unfold F price
      rw [integral_const_mul, (hQ.2 i).2,neg_mul]
    simp only [he',sum_neg_distrib]
    ring
  rwa [heq] at he

theorem Support.no_cost (hd : IsGrid N x d) (hc : 0 ≤ c)
    (h : Support (N/d 0) (x/d 0) (scales d) (c/d 0) l) (hl : l (costDir L) = 0)
    {m} (hm : ∀ i, 0 ≤ gap N x d m i) : 0 ≤ l (rhs m) := by
  obtain ⟨Q,hQ⟩ := (feasible_means_iff hd m).mpr hm
  obtain ⟨_,H,_,hb,he⟩ := h.expected hd hc (hl.le.trans zero_le_one)
  have hh (s ω t) : holding H s ω t = 0 := abs_nonpos_iff.mp ((hb s ω t).trans hl.le)
  have hp (s ω) : profit N c H s ω = 0 := by
    apply sum_eq_zero
    intro t _
    cases t <;> simp [hh,prevHolding]
  have ht := (he m Q hQ).2
  simp only [hp, integral_zero] at ht
  have hd' : (0 : ℝ) < d 0 := by exact_mod_cast hd.scale_pos
  exact neg_nonpos.mp (nonpos_of_mul_nonpos_right ht hd')

end LP

end CoarseMoveCountTradeableVolatilitySynthesis

