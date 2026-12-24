/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Mixture

/-!
# The feasible region of nested mean counts

Multiplying each gap by its scale converts the constraints into successive
differences of mean travel, ending at the distance to the nearer boundary.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


variable {L N x : ℕ} {d : Fin (L+1) → ℕ} {m : Fin (L+1) → ℝ}

theorem IsGrid.scaled_gap (hd : IsGrid N x d) (m : Fin (L+1) → ℝ) (i : Fin L) :
    (d i.castSucc : ℝ) * gap N x d m i.castSucc =
      d i.castSucc * m i.castSucc - d i.succ * m i.succ := by
  have hp : (d i.castSucc : ℝ) ≠ 0 := by exact_mod_cast (hd.pos _).ne'
  rw [gap, dite_eq_left (show i.castSucc.val < L from i.isLt)]
  change _ * (_ - (d i.succ : ℝ) / d i.castSucc * m i.succ) = _
  rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hp]

theorem IsGrid.scaled_last (hd : IsGrid N x d) (m : Fin (L+1) → ℝ) :
    (d (Fin.last L) : ℝ) * gap N x d m (Fin.last L) =
      d (Fin.last L) * m (Fin.last L) - (min x (N-x) : ℕ) := by
  rw [gap, dite_eq_right (show ¬ (Fin.last L).val < L from lt_irrefl _), mul_sub, ← Nat.cast_mul,
    ← Nat.mul_min_mul_left, Nat.mul_div_cancel' hd.dvd_start,
    Nat.mul_div_cancel' (Nat.dvd_sub hd.dvd_end hd.dvd_start)]

theorem IsGrid.travel_sum (hd : IsGrid N x d) (m : Fin (L+1) → ℝ) (i) :
    (min x (N-x) : ℕ) + (∑ j, if i ≤ j then (d j : ℝ) * gap N x d m j else 0) =
      d i * m i := by
  induction i using Fin.reverseInduction with
  | last =>
    have he (j : Fin (L+1)) : Fin.last L ≤ j ↔ Fin.last L = j :=
      ⟨fun h => le_antisymm h (Fin.le_last _), Eq.le⟩
    simp only [he, sum_ite_eq, mem_univ, ite_true, hd.scaled_last]
    ring
  | cast i ih =>
    let z := fun j => (d j : ℝ) * gap N x d m j
    have he (j : Fin (L+1)) : (if i.castSucc ≤ j then z j else 0) =
        (if i.castSucc = j then z j else 0) + if i.succ ≤ j then z j else 0 := by
      by_cases h : i.castSucc = j
      · subst j
        simp [not_le.mpr i.castSucc_lt_succ]
      · have he' : i.castSucc ≤ j ↔ i.succ ≤ j :=
          ⟨fun h' => Nat.succ_le_of_lt (lt_of_le_of_ne h' h : i.castSucc < j),
            fun h' => i.castSucc_lt_succ.le.trans h'⟩
        simp [he', h]
    change _ + (∑ j, if i.castSucc ≤ j then z j else 0) = _
    simp only [he, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, z, hd.scaled_gap]
    linarith

theorem IsGrid.realize (hd : IsGrid N x d) (hm : ∀ i, 0 ≤ gap N x d m i) :
    ∃ Q ∈ lawsWithMeans N x d m, Integrable (fun ω => (settleTime N ω : ℝ)) Q := by
  obtain ⟨Q,hQ,hT,h⟩ := hd.realize_sum univ (fun j => d j * gap N x d m j)
    (fun j => mul_nonneg (Nat.cast_nonneg _) (hm j))
  refine ⟨Q,⟨hQ,fun i => ⟨(h i).1,?_⟩⟩,hT⟩
  have hp : (d i : ℝ) ≠ 0 := by exact_mod_cast (hd.pos _).ne'
  exact mul_left_cancel₀ hp ((h i).2.trans (hd.travel_sum m i))

theorem IsGrid.necessary (hd : IsGrid N x d) {Q} (hQ : Q ∈ lawsWithMeans N x d m) :
    ∀ i, 0 ≤ gap N x d m i := by
  have : IsProbabilityMeasure Q := hQ.1.1
  have hmean (i) : (∫ ω, (d i : ℝ) * moveCount N (d i) ω ∂Q) = d i * m i := by
    rw [integral_const_mul, (hQ.2 i).2]
  intro i
  have hp : (0 : ℝ) < d i := by exact_mod_cast hd.pos i
  apply (mul_nonneg_iff_of_pos_left hp).mp
  cases i using Fin.lastCases with
  | last =>
    rw [hd.scaled_last, sub_nonneg, ← hmean]
    let j := Fin.last L
    have h₁ := (hQ.2 j).1.const_mul (d j : ℝ)
    have h₂ : (∫ _ω, ((min x (N-x) : ℕ) : ℝ) ∂Q) ≤
        ∫ ω, (d j : ℝ) * moveCount N (d j) ω ∂Q := by
      refine integral_mono_ae (integrable_const _) h₁ ?_
      filter_upwards [hQ.1.2] with ω hω
      have := (hω.before hd.start_pos hd.start_lt).displacement (hd.pos j) hd.dvd_start
      have hit := hω.hit
      have hdiv : (d j : ℤ) ∣ ω (settleTime N ω) := by
        rcases hit with he | he <;> rw [he]
        · exact dvd_zero _
        · exact_mod_cast hd.dvd_end
      rw [travel_final, reference_hit hdiv, abs_eq_max_neg] at this
      have hx := hd.start_lt
      have ht : ((min x (N-x) : ℕ) : ℤ) ≤ (d j : ℤ) * moveCount N (d j) ω := by omega
      exact_mod_cast ht
    simpa using h₂
  | cast i =>
    rw [hd.scaled_gap, sub_nonneg, ← hmean, ← hmean]
    refine integral_mono_ae ((hQ.2 _).1.const_mul _) ((hQ.2 _).1.const_mul _) ?_
    filter_upwards [hQ.1.2] with ω hω
    have he := (hω.before hd.start_pos hd.start_lt).nested
      (hd.pos _) (hd.pos _) (hd.dvd_succ i) (hd.divides_start _)
    rw [travel_final, travel_final] at he
    exact_mod_cast (le_trans (le_add_of_nonneg_right (abs_nonneg _)) he)

/-- The feasible region is exactly `z ≥ 0`: some price law has the means `m` if and only if every gap
is nonnegative. -/
theorem feasible_means_iff {L N x : ℕ} {d : Fin (L + 1) → ℕ} (hd : IsGrid N x d)
    (m : Fin (L + 1) → ℝ) :
    (lawsWithMeans N x d m).Nonempty ↔ ∀ i, 0 ≤ gap N x d m i := by
  constructor
  · rintro ⟨Q,hQ⟩
    exact hd.necessary hQ
  · intro hm
    obtain ⟨Q,hQ,_⟩ := hd.realize hm
    exact ⟨Q,hQ⟩

end CoarseMoveCountTradeableVolatilitySynthesis

