/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Nested scales and the reference invariant

A unit step can reach the edge of a reference band only at a multiple of the spacing.
This gives a strict bound on the distance to the updated reference.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

variable {L N x : ℕ} {d : Fin (L+1) → ℕ}

namespace IsGrid

theorem pos (hd : IsGrid N x d) (i) : 0 < d i :=
  hd.scale_pos.trans_le (hd.strictMono.monotone (Fin.zero_le i))

theorem divides (hd : IsGrid N x d) {i j} (h : i ≤ j) : d i ∣ d j := by
  induction j using Fin.induction with
  | zero =>
    rw [le_antisymm h (Fin.zero_le i)]
  | succ j ih =>
    rcases h.eq_or_lt with rfl | h
    · exact dvd_refl _
    · exact dvd_trans (ih (show i.val ≤ j.val from Nat.le_of_lt_succ h)) (hd.dvd_succ j)

theorem divides_start (hd : IsGrid N x d) (i) : d i ∣ x :=
  dvd_trans (hd.divides (Fin.le_last i)) hd.dvd_start

theorem divides_end (hd : IsGrid N x d) (i) : d i ∣ N :=
  dvd_trans (hd.divides (Fin.le_last i)) hd.dvd_end

theorem scale_bound (hd : IsGrid N x d) (i) : 2 ^ i.val * d 0 ≤ d i := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have ht := hd.strictMono i.castSucc_lt_succ
    obtain ⟨k,hk⟩ := hd.dvd_succ i
    have h2 : 2 ≤ k := by
      by_contra! h
      rcases (show k = 0 ∨ k = 1 by omega) with h | h <;> simp [h] at hk <;> omega
    rw [hk, Fin.val_succ, pow_succ, mul_right_comm]
    exact Nat.mul_le_mul ih h2

theorem num_bound (hd : IsGrid N x d) : 2 ^ L ≤ N / d 0 := by
  apply (Nat.le_div_iff_mul_le hd.scale_pos).mpr
  exact (hd.scale_bound (Fin.last L)).trans
    (Nat.le_of_dvd (hd.start_pos.trans hd.start_lt) hd.dvd_end)

end IsGrid

theorem updated_near {r z y a : ℤ} (ha : a ∣ r) (hr : r - a < z ∧ z < r + a)
    (hy : y = z + 1 ∨ y = z - 1) :
    let s := if a ∣ y then y else r
    a ∣ s ∧ s - a < y ∧ y < s + a := by
  dsimp only
  split
  · exact ⟨by assumption, by omega, by omega⟩
  · have h₁ : y ≠ r - a := by
      rintro rfl
      exact absurd (dvd_sub ha (dvd_refl a)) (by assumption)
    have h₂ : y ≠ r + a := by
      rintro rfl
      exact absurd (dvd_add ha (dvd_refl a)) (by assumption)
    exact ⟨ha, by omega, by omega⟩

end CoarseMoveCountTradeableVolatilitySynthesis

