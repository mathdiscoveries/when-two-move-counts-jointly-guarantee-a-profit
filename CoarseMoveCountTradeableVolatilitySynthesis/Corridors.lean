/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Potential

/-!
# Combining both outer corridors

The two clipped positions change in opposite directions, so the absolute turnover
of their difference is the sum of their absolute turnovers. The combined potential
tracks the gain on fine reference moves.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


namespace Outer

/-- Signed holding multiplied by the saturation depth. -/
def weight (N d J a : ℤ) : ℤ := clip J (a-N+d) - clip J (d-a)

/-- Combined potential in units of profit times saturation depth. -/
noncomputable def book (N d h J : ℤ) (c : ℝ) (a : ℤ) : ℝ :=
  potential h J c (a-N+d) + potential h J c (d-a)

/-- Total retreat in clipped depth over a single transition. -/
def loss (N d J a b : ℤ) : ℤ :=
  max 0 (clip J (d-a) - clip J (d-b)) + max 0 (clip J (a-N+d) - clip J (b-N+d))

variable {N d h J a b r : ℤ}

theorem weight_bound (hJ : 0 ≤ J) : |weight N d J a| ≤ J := by
  have := clip_bounds (y := a-N+d) hJ
  have := clip_bounds (y := d-a) hJ
  rw [weight,abs_le]
  omega

theorem weight_zero (hJ : 0 ≤ J) (ha : d ≤ a ∧ a ≤ N-d) : weight N d J a = 0 := by
  rw [weight, clip_zero hJ (by omega : a-N+d ≤ 0), clip_zero hJ (by omega : d-a ≤ 0), sub_self]

theorem book_zero (hJ : 0 ≤ J) (ha : d ≤ a ∧ a ≤ N-d) (h : ℤ) (c : ℝ) :
    book N d h J c a = 0 := by
  rw [book, potential_zero hJ (by omega : a-N+d ≤ 0), potential_zero hJ (by omega : d-a ≤ 0),
    add_zero]

theorem book_end (hJ : 0 ≤ J) (hJd : J ≤ d) (hdN : d ≤ N) (ha : a = 0 ∨ a = N)
    (h : ℤ) (c : ℝ) : book N d h J c a = J * ((d : ℝ) - (J + (h : ℝ))/2 - c) := by
  have hp : potential h J c d = J * ((d : ℝ) - (J + (h : ℝ))/2 - c) := by
    rw [potential, show clip J d = J by unfold clip; omega, max_eq_right (show 0 ≤ d-J by omega)]
    push_cast
    ring
  rcases ha with rfl | rfl
  · rw [book, potential_zero hJ (by omega : 0-N+d ≤ 0), sub_zero, zero_add, hp]
  · rw [book, potential_zero hJ (by omega : d-a ≤ 0), sub_self, zero_add, add_zero, hp]

theorem weight_eq {N d h j : ℕ} (hN : 2*d ≤ N) (hj : 0 < j*h) (a : ℤ) :
    outerPosition N h d j a = (weight N d (j*h : ℕ) a : ℝ) / ((j*h : ℕ) : ℝ) := by
  have hJ : 0 < ((j*h : ℕ) : ℝ) := by exact_mod_cast hj
  have hJ' : (0 : ℤ) ≤ (j*h : ℕ) := by omega
  unfold outerPosition
  split
  next ha =>
    rw [weight, clip_zero hJ' (by omega : a-N+d ≤ 0), zero_sub, clip,
        max_eq_right (by omega : (0 : ℤ) ≤ d-a), Int.cast_neg, Int.cast_min, neg_div,
        Int.cast_natCast, ← min_div_div_right hJ.le, div_self hJ.ne']
    push_cast
    rfl
  next ha =>
    split
    next hb =>
      rw [weight, clip_zero hJ' (by omega : (d : ℤ)-a ≤ 0), sub_zero, clip,
        max_eq_right (by omega : (0 : ℤ) ≤ a-N+d), Int.cast_min,
        Int.cast_natCast, ← min_div_div_right hJ.le, div_self hJ.ne']
      push_cast
      rfl
    next hb =>
      rw [weight_zero hJ' ⟨by omega,by omega⟩, Int.cast_zero, zero_div]

theorem turnover (N d J a b : ℤ) :
    |(weight N d J b : ℝ) - weight N d J a| =
      |(clip J (b-N+d) : ℝ) - clip J (a-N+d)| + |(clip J (d-b) : ℝ) - clip J (d-a)| := by
  have he : |weight N d J b - weight N d J a| =
      |clip J (b-N+d) - clip J (a-N+d)| + |clip J (d-b) - clip J (d-a)| := by
    simp only [weight, abs_eq_max_neg]
    rcases le_total a b with hl | hl
    · have := clip_mono (J := J) (by omega : a-N+d ≤ b-N+d)
      have := clip_mono (J := J) (by omega : d-b ≤ d-a)
      omega
    · have := clip_mono (J := J) (by omega : b-N+d ≤ a-N+d)
      have := clip_mono (J := J) (by omega : d-a ≤ d-b)
      omega
  exact_mod_cast he

theorem gain (hh : 0 < h) (hJ : 0 ≤ J) (hdJ : h ∣ J) (hd : h ∣ d) (hN : h ∣ N)
    (ha : h ∣ a) (hb : h ∣ b) (hs : |b-a| = h ∨ b = a) (c : ℝ) :
    (weight N d J a : ℝ) * ((b : ℝ) - a) - c * |(weight N d J b : ℝ) - weight N d J a| =
    book N d h J c b - book N d h J c a - (h+2*c) * loss N d J a b := by
  have hr := step_gain hh hJ hdJ (dvd_add (dvd_sub ha hN) hd) (dvd_add (dvd_sub hb hN) hd)
    (by rw [abs_eq_max_neg] at hs ⊢; omega) c
  have hl := step_gain hh hJ hdJ (dvd_sub hd ha) (dvd_sub hd hb)
    (by rw [abs_eq_max_neg] at hs ⊢; omega) c
  rw [turnover, weight, book, book, loss, Int.cast_add, Int.cast_sub]
  rw [Int.cast_add,Int.cast_add,Int.cast_sub,Int.cast_sub] at hr
  rw [Int.cast_sub,Int.cast_sub] at hl
  linear_combination hl + hr

end Outer

end CoarseMoveCountTradeableVolatilitySynthesis

