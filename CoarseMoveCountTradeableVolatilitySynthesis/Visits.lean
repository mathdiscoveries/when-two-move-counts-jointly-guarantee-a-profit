/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Grid
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Recovering expected visits from a reachable balance equation

For a finite nonnegative transition matrix, partial visit sums are bounded
by any nonnegative solution of balance. The least solution equals a proposed
solution on its reachable support by a minimum-ratio argument. This avoids a
separate spectral-radius or uniform absorption estimate.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


namespace Occupation

variable {I : Type} [Fintype I]

/-- A nonnegative finite balance system. The vector v includes terminal arrivals
when terminal rows of P are zero. -/
structure Balance (P : I → I → ℝ) (α v : I → ℝ) : Prop where
  transition : ∀ i j, 0 ≤ P i j
  source : ∀ i, 0 ≤ α i
  visits : ∀ i, 0 ≤ v i
  eqn : ∀ j, v j = α j + ∑ i, v i * P i j

/-- Mass at step n obtained by successive applications of the transition matrix. -/
noncomputable def mass (P : I → I → ℝ) (α : I → ℝ) : ℕ → I → ℝ
  | 0 => α
  | n+1 => fun j => ∑ i, mass P α n i * P i j

variable {P : I → I → ℝ} {α v : I → ℝ}

theorem Balance.nonneg (h : Balance P α v) (n : ℕ) (i : I) : 0 ≤ mass P α n i := by
  induction n generalizing i with
  | zero => exact h.source _
  | succ n ih => exact sum_nonneg fun j _ => mul_nonneg (ih j) (h.transition j i)

theorem Balance.partial_le (h : Balance P α v) (n : ℕ) (j : I) :
    (∑ k ∈ range n, mass P α k j) ≤ v j := by
  induction n generalizing j with
  | zero => simpa using h.visits j
  | succ n ih =>
    rw [sum_range_succ',mass, h.eqn j, add_comm]
    simp only [mass]
    rw [sum_comm]
    apply add_le_add_right
    apply sum_le_sum
    intro i _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (ih i) (h.transition i j)

theorem Balance.summable (h : Balance P α v) (j : I) : Summable fun k => mass P α k j :=
  summable_of_sum_range_le (fun k => h.nonneg k j) (fun n => h.partial_le n j)

theorem Balance.limit (h : Balance P α v) :
    Balance P α (fun j => ∑' k, mass P α k j) := by
  refine ⟨h.transition,h.source,fun j => tsum_nonneg (fun k => h.nonneg k j),?_⟩
  intro j
  rw [(h.summable j).tsum_eq_zero_add]
  simp only [mass]
  rw [Summable.tsum_finsetSum (f := fun i n => mass P α n i * P i j)
    (fun i _ => (h.summable i).mul_right (P i j))]
  simp only [(h.summable _).tsum_mul_right]

theorem Balance.reachable_strict (h : Balance P α v) {w : I → ℝ} (hw : Balance P α w)
    {r : ℝ} (hr : r < 1) (hle : ∀ i, r * v i ≤ w i) {i j : I}
    (hi : 0 < α i) (hp : Relation.ReflTransGen (fun a b => 0 < P a b) i j) :
    r * v j < w j := by
  have base (k) : r * v k = r * α k + ∑ a, r * v a * P a k := by
    rw [h.eqn k,mul_add,mul_sum]
    simp only [mul_assoc]
  have inc (a b) : r * v a * P a b ≤ w a * P a b :=
    mul_le_mul_of_nonneg_right (hle a) (h.transition a b)
  induction hp with
  | refl =>
    rw [base,hw.eqn i]
    exact add_lt_add_of_lt_of_le (mul_lt_of_lt_one_left hi hr) (sum_le_sum fun a _ => inc a i)
  | @tail b c _ hbc ih =>
    rw [base,hw.eqn c]
    apply add_lt_add_of_le_of_lt (mul_le_of_le_one_left (h.source c) hr.le)
    exact sum_lt_sum (fun a _ => inc a c)
      ⟨b, mem_univ b,mul_lt_mul_of_pos_right ih hbc⟩

theorem Balance.hasSum (h : Balance P α v)
    (hr : ∀ j, 0 < v j → ∃ i, 0 < α i ∧ Relation.ReflTransGen (fun a b => 0 < P a b) i j)
    (j : I) : HasSum (fun n => mass P α n j) (v j) := by
  classical
  let w := fun i => ∑' n, mass P α n i
  have hw : Balance P α w := h.limit
  have hu (i) : w i ≤ v i := (h.summable i).tsum_le_of_sum_range_le (fun n => h.partial_le n i)
  suffices he : w j = v j by rw [← he]; exact (h.summable j).hasSum
  by_contra hn
  have hj := lt_of_le_of_ne (hu j) hn
  let S := univ.filter fun i => 0 < v i
  have hj' := (hw.visits j).trans_lt hj
  have hmem : j ∈ S := mem_filter.mpr ⟨mem_univ _,hj'⟩
  obtain ⟨k,hk,hmin⟩ := S.exists_min_image (fun i => w i / v i) ⟨j,hmem⟩
  have hk' := (mem_filter.mp hk).2
  let r := w k / v k
  have hlt : r < 1 := (hmin j hmem).trans_lt ((div_lt_one hj').mpr hj)
  have hle (i) : r * v i ≤ w i := by
    rcases (h.visits i).eq_or_lt with he | hp
    · rw [← he,mul_zero]
      exact hw.visits i
    · exact (le_div_iff₀ hp).mp (hmin i (mem_filter.mpr ⟨mem_univ i,hp⟩))
  obtain ⟨i,hi,hip⟩ := hr k hk'
  exact (h.reachable_strict hw hlt hle hi hip).ne (div_mul_cancel₀ _ hk'.ne')

end Occupation

end CoarseMoveCountTradeableVolatilitySynthesis

