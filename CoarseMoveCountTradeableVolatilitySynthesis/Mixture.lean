/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Trips

/-!
# Mixing the excursion paths

A separate law for each gap mixes a straight exit with a path making sufficiently
many trips. Averaging two such laws after doubling their desired excesses realizes
the sum of the excesses.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


variable {L N x : ℕ} {d : Fin (L+1) → ℕ}

/-- Realizability of excess travel over the shortest exit, in ticks, with integrable duration. -/
def Realizes (N x : ℕ) (d : Fin (L+1) → ℕ) (w : Fin (L+1) → ℝ) : Prop :=
  ∃ Q, IsPriceLaw N x Q ∧ Integrable (fun ω => (settleTime N ω : ℝ)) Q ∧
    ∀ i, Integrable (fun ω => (moveCount N (d i) ω : ℝ)) Q ∧
      (d i : ℝ) * (∫ ω, (moveCount N (d i) ω : ℝ) ∂Q) = (min x (N-x) : ℕ) + w i

theorem Realizes.mix {w v : Fin (L+1) → ℝ} (hw : Realizes N x d w) (hv : Realizes N x d v)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Realizes N x d (fun i => p * w i + (1-p) * v i) := by
  obtain ⟨Q,⟨hQ,hQ'⟩,hT,h⟩ := hw
  obtain ⟨P,⟨hP,hP'⟩,hU,h'⟩ := hv
  let a := ENNReal.ofReal p
  let b := ENNReal.ofReal (1-p)
  have ha : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hb : b ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq := sub_nonneg.mpr hp'
  refine ⟨a • Q + b • P, ⟨⟨?_⟩,?_⟩, (hT.smul_measure ha).add_measure (hU.smul_measure hb),?_⟩
  · rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, hQ.measure_univ,
      hP.measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add hp hq, add_sub_cancel, ENNReal.ofReal_one]
  · rw [ae_add_measure_iff]
    simp only [ae_iff, Measure.smul_apply, smul_eq_mul] at hQ' hP' ⊢
    simp [hQ', hP']
  · intro i
    have h₁ := (h i).1.smul_measure ha
    have h₂ := (h' i).1.smul_measure hb
    refine ⟨h₁.add_measure h₂, ?_⟩
    rw [integral_add_measure h₁ h₂, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq, smul_eq_mul, smul_eq_mul,
      mul_add, mul_left_comm _ p, mul_left_comm _ (1-p), (h i).2, (h' i).2]
    ring

theorem IsGrid.single_trips (hd : IsGrid N x d) (j : Fin (L+1)) (r : ℕ) :
    Realizes N x d (fun i => if i ≤ j then (r : ℝ) * (2 * d j) else 0) := by
  obtain ⟨ω,hω,he⟩ := hd.excursion_path j r
  refine ⟨Measure.dirac ω, ⟨inferInstance, by simpa [ae_dirac_eq]⟩,
    integrable_dirac (by simp),fun i => ⟨integrable_dirac (by simp),?_⟩⟩
  simpa using he i

theorem IsGrid.realize_zero (hd : IsGrid N x d) : Realizes N x d (fun _ => 0) := by
  simpa using hd.single_trips 0 0

theorem IsGrid.single_gap (hd : IsGrid N x d) (j : Fin (L+1)) {z : ℝ} (hz : 0 ≤ z) :
    Realizes N x d (fun i => if i ≤ j then z else 0) := by
  obtain ⟨r,hr⟩ := exists_nat_gt z
  have hj : (1 : ℝ) ≤ d j := by exact_mod_cast hd.pos j
  have h₀ : z < r * (2 * (d j : ℝ)) := by nlinarith
  have h₁ := hz.trans_lt h₀
  have h := (hd.single_trips j r).mix hd.realize_zero (div_nonneg hz h₁.le)
    ((div_le_one h₁).mpr h₀.le)
  convert h using 1
  funext i
  split <;> simp [*, div_mul_cancel₀ _ h₁.ne']

theorem IsGrid.realize_sum (hd : IsGrid N x d) (s : Finset (Fin (L+1))) (z : Fin (L+1) → ℝ)
    (hz : ∀ j, 0 ≤ z j) :
    Realizes N x d (fun i => ∑ j ∈ s, if i ≤ j then z j else 0) := by
  induction s using Finset.induction_on generalizing z with
  | empty => simpa using hd.realize_zero
  | @insert j s hj ih =>
    have h₁ := hd.single_gap j (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hz j))
    have h₂ := ih (fun k => 2 * z k) (fun k => mul_nonneg (by norm_num) (hz k))
    have h := h₁.mix h₂ (p := 1/2) (by norm_num) (by norm_num)
    convert h using 1
    funext i
    rw [sum_insert hj]
    have he : (∑ k ∈ s, if i ≤ k then 2 * z k else 0) =
        2 * (∑ k ∈ s, if i ≤ k then z k else 0) := by simp [mul_sum, mul_ite]
    rw [he]
    split <;> ring

end CoarseMoveCountTradeableVolatilitySynthesis

