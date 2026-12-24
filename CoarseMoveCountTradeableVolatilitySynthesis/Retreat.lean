/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Corridors

/-!
# A pathwise budget for clipped retreat

Between successive ticks the old coarse reference remains the anchor for measuring
retreat. On a coarse update the fine reference also reaches the new coarse point.
This lets the intermediate distances telescope.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


namespace Outer

/-- Arithmetic assumptions used on the two nested grids, with saturation at J ticks. -/
structure Market (N x h d J : ℕ) : Prop where
  hx : 0 < x
  hxN : x < N
  hh : 0 < h
  hJ : 0 < J
  hJd : J < d
  hdN : 2*d ≤ N
  hd : h ∣ d
  hdJ : h ∣ J
  hdx : d ∣ x
  hdvdN : d ∣ N

variable {N x h d J t : ℕ} {ω : ℕ → ℤ}

theorem Market.pos (m : Market N x h d J) : 0 < d := m.hJ.trans m.hJd

theorem Market.middle (m : Market N x h d J) {r : ℤ}
    (hr : 0 < r ∧ r < N) (hd : (d : ℤ) ∣ r) : (d : ℤ) ≤ r ∧ r ≤ (N : ℤ)-d := by
  have := Int.le_of_dvd (sub_pos.mpr hr.2) (dvd_sub (Int.ofNat_dvd.mpr m.hdvdN) hd)
  exact ⟨Int.le_of_dvd hr.1 hd, by omega⟩

theorem Market.center (m : Market N x h d J) (ht : Prefix N x ω (t+1)) :
    (d : ℤ) ≤ reference d ω t ∧ reference d ω t ≤ (N : ℤ)-d := by
  induction t with
  | zero =>
    rw [reference, ht.start]
    exact m.middle (by exact_mod_cast And.intro m.hx m.hxN) (Int.ofNat_dvd.mpr m.hdx)
  | succ t ih =>
    rw [reference]
    split
    · exact m.middle (ht.interior _ (Nat.lt_succ_self _)) (by assumption)
    · exact ih (ht.take (Nat.le_succ _))

theorem Market.fine_step (m : Market N x h d J) (ht : Prefix N x ω (t+1)) :
    |reference h ω (t+1) - reference h ω t| = (h : ℤ) ∨
    reference h ω (t+1) = reference h ω t := by
  have he := ht.travel_step m.hh (dvd_trans m.hd m.hdx)
  rw [travel, travel, sum_range_succ, mul_add] at he
  by_cases hn : reference h ω (t+1) = reference h ω t
  · exact Or.inr hn
  · rw [ite_eq_left hn, mul_one] at he
    exact Or.inl (add_left_cancel he).symm

/-- Total clipped retreat, in ticks, through time t. -/
def retreats (N d h J : ℕ) (ω : ℕ → ℤ) (t : ℕ) : ℤ :=
  ∑ i ∈ range t, loss N d J (reference h ω i) (reference h ω (i+1))

theorem retreats_nonneg : 0 ≤ retreats N d h J ω t :=
  sum_nonneg fun _ _ => add_nonneg (le_max_left _ _) (le_max_left _ _)

theorem Market.budget (m : Market N x h d J) (ht : Prefix N x ω t) :
    2 * retreats N d h J ω t + travel d ω t + |reference h ω t - reference d ω t| ≤
      travel h ω t := by
  induction t with
  | zero => simp [retreats, reference]
  | succ t ih =>
    have hu := ht.take (Nat.le_succ _)
    have hi := ih hu
    have hx := dvd_trans m.hd m.hdx
    have he := retreat_bound (hJ := Int.natCast_nonneg J) (m.center ht)
      (hu.near m.hh hx).1 (Int.ofNat_dvd.mpr m.hd)
      (Int.ofNat_dvd.mpr (dvd_trans m.hd m.hdvdN)) (m.fine_step ht)
    have ht' : |reference d ω (t+1) - reference d ω t| +
        |reference h ω (t+1) - reference d ω (t+1)| =
        |reference h ω (t+1) - reference d ω t| := by
      by_cases hc : (d : ℤ) ∣ ω (t+1)
      · rw [reference_hit hc, reference_hit (dvd_trans (Int.ofNat_dvd.mpr m.hd) hc)]
        simp
      · rw [show reference d ω (t+1) = reference d ω t by rw [reference, ite_eq_right hc]]
        simp
    rw [ht.travel_step m.hh hx, ht.travel_step m.pos m.hdx, retreats, sum_range_succ]
    unfold retreats at hi
    unfold loss at *
    omega

/-- Scaled gain with the turnover charged on arrival. -/
noncomputable def proceeds (N d h J : ℕ) (c : ℝ) (ω : ℕ → ℤ) (t : ℕ) : ℝ :=
  ∑ i ∈ range t,
    ((weight N d J (reference h ω i) : ℝ) *
      ((reference h ω (i+1) : ℝ) - reference h ω i) -
        c * |(weight N d J (reference h ω (i+1)) : ℝ) - weight N d J (reference h ω i)|)

theorem Market.account (m : Market N x h d J) (ht : Prefix N x ω t) (c : ℝ) :
    proceeds N d h J c ω t = book N d h J c (reference h ω t) -
      (h + 2*c) * retreats N d h J ω t := by
  induction t with
  | zero =>
    have hb := m.middle (r := x) (by exact_mod_cast And.intro m.hx m.hxN) (Int.ofNat_dvd.mpr m.hdx)
    simp [proceeds, retreats, reference, ht.start, book_zero (Int.natCast_nonneg J) hb]
  | succ t ih =>
    have hu := ht.take (Nat.le_succ _)
    have hx := dvd_trans m.hd m.hdx
    have he := gain (show (0 : ℤ) < h by exact_mod_cast m.hh) (Int.natCast_nonneg J)
      (Int.ofNat_dvd.mpr m.hdJ) (Int.ofNat_dvd.mpr m.hd)
      (Int.ofNat_dvd.mpr (dvd_trans m.hd m.hdvdN)) (hu.near m.hh hx).1
      (ht.near m.hh hx).1 (m.fine_step ht) c
    specialize ih hu
    unfold proceeds retreats at ih ⊢
    rw [sum_range_succ, sum_range_succ, ih, he, Int.cast_add, Int.cast_natCast]
    ring

end Outer

end CoarseMoveCountTradeableVolatilitySynthesis

