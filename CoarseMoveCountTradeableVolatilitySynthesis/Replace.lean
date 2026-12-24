/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.FiniteGame

/-!
# Replacing a submeasure by short paths

The replacement preserves mass and the integrals of all counts. It has
mean tick duration, before normalization, equal to the integral of fine
travel against the original submeasure.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

namespace Game
noncomputable section
variable {L N x : ℕ} {d : Fin (L+1) → ℕ} {m : Fin (L+1) → ℝ} {c v : ℝ}
  {Q : Measure (ℕ → ℤ)} {p : Pure}

abbrev duration (N : ℕ) (ω : ℕ → ℤ) : ℝ := settleTime N ω
abbrev countAt (N a : ℕ) (ω : ℕ → ℤ) : ℝ := moveCount N a ω

theorem replace [IsFiniteMeasure Q] (hd : IsGrid N x d)
    (hQ : ∀ᵐ ω ∂Q, IsPricePath N x ω)
    (hi : ∀ i, Integrable (countAt N (d i)) Q) :
    ∃ P : Measure (ℕ → ℤ), P Set.univ = Q Set.univ ∧ (∀ᵐ ω ∂P, IsPricePath N x ω) ∧
      Integrable (duration N) P ∧
      (∫ ω, duration N ω ∂P) = d 0 * ∫ ω, countAt N (d 0) ω ∂Q ∧
      ∀ i, HasMeanCount N (d i) (∫ ω, countAt N (d i) ω ∂Q) P := by
  by_cases hz : Q Set.univ = 0
  · rw [Measure.measure_univ_eq_zero] at hz
    subst Q
    exact ⟨0,rfl,hQ,integrable_zero_measure,by simp,fun i => ⟨hi i,rfl⟩⟩
  let r := Q Set.univ
  have hr : r ≠ ⊤ := measure_ne_top _ _
  have h₁ : r⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hz
  let A := r⁻¹ • Q
  let u := fun i => ∫ ω, countAt N (d i) ω ∂A
  have hA : A ∈ lawsWithMeans N x d u := by
    refine ⟨⟨⟨?_⟩,Measure.ae_smul_measure hQ _⟩,fun i => ⟨(hi i).smul_measure h₁,rfl⟩⟩
    rw [show A = r⁻¹ • Q from rfl,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hz hr]
  obtain ⟨P,hP,ht,he⟩ := hd.timely (hd.necessary hA)
  have hu (i) : r.toReal * u i = ∫ ω, countAt N (d i) ω ∂Q := by
    unfold u A
    rw [integral_smul_measure,smul_eq_mul,← mul_assoc,← ENNReal.toReal_mul,
      ENNReal.mul_inv_cancel hz hr, ENNReal.toReal_one, one_mul]
  refine ⟨r • P,?_,Measure.ae_smul_measure hP.1.2 _,ht.smul_measure hr,?_,?_⟩
  · rw [Measure.smul_apply,hP.1.1.measure_univ,smul_eq_mul,mul_one]
  · unfold duration
    rw [integral_smul_measure,he,smul_eq_mul,mul_left_comm,hu]
  · intro i
    refine ⟨(hP.2 i).1.smul_measure hr,?_⟩
    rw [integral_smul_measure,(hP.2 i).2,smul_eq_mul,hu]

theorem splice (hd : IsGrid N x d) (hQ : Q ∈ lawsWithMeans N x d m)
    {s : Set (ℕ → ℤ)} (hs : NullMeasurableSet s Q) :
    ∃ P : Measure (ℕ → ℤ), Q.restrict s + P ∈ lawsWithMeans N x d m ∧
      Integrable (duration N) P ∧
      (∫ ω, duration N ω ∂P) = d 0 * ∫ ω in sᶜ, countAt N (d 0) ω ∂Q := by
  have : IsProbabilityMeasure Q := hQ.1.1
  obtain ⟨P,hP,hP',hi,he,hc⟩ := replace (Q := Q.restrict sᶜ) hd
    (ae_restrict_of_ae hQ.1.2) (fun i => (hQ.2 i).1.restrict)
  refine ⟨P,⟨⟨⟨?_⟩,ae_add_measure_iff.mpr ⟨ae_restrict_of_ae hQ.1.2,hP'⟩⟩,?_⟩,hi,he⟩
  · rw [Measure.add_apply,hP,← Measure.add_apply,Measure.restrict_add_restrict_compl₀ hs,
      measure_univ]
  · intro i
    refine ⟨(hQ.2 i).1.restrict.add_measure (hc i).1,?_⟩
    rw [integral_add_measure (hQ.2 i).1.restrict (hc i).1,(hc i).2,
      integral_add_compl₀ hs (hQ.2 i).1,(hQ.2 i).2]

end
end Game

end CoarseMoveCountTradeableVolatilitySynthesis

