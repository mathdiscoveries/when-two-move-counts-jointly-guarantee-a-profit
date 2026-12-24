/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Paths

/-!
# Outer corridor potential

Depth is signed, positive toward settlement. The clipped depth is the position
magnitude multiplied by the saturation depth J. The potential measures profit in
the same scaling and includes the cost of the trade at the new depth.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


namespace Outer

/-- Clipped depth on one side of the market, in ticks. -/
def clip (J y : ℤ) : ℤ := min J (max 0 y)

/-- Scaled potential of one corridor, with the straight part beyond saturation. -/
noncomputable def potential (h J : ℤ) (c : ℝ) (y : ℤ) : ℝ :=
  (clip J y : ℝ) * ((clip J y : ℝ) - h - 2*c) / 2 + J * (max 0 (y-J) : ℤ)

variable {h J y z : ℤ}

theorem clip_mono (hle : y ≤ z) : clip J y ≤ clip J z := by unfold clip; omega

theorem clip_bounds (hJ : 0 ≤ J) : 0 ≤ clip J y ∧ clip J y ≤ J := by unfold clip; omega

theorem clip_zero (hJ : 0 ≤ J) (hy : y ≤ 0) : clip J y = 0 := by unfold clip; omega

theorem potential_zero (hJ : 0 ≤ J) (hy : y ≤ 0) (h : ℤ) (c : ℝ) :
    potential h J c y = 0 := by
  simp [potential, clip_zero hJ hy, max_eq_left (show y - J ≤ 0 by omega)]

/-- Used in the case analysis of the potential at the ends of the clipped range. -/
theorem up_cases (hd : h ∣ J) (hy : h ∣ y) (hz : z = y + h) :
    z ≤ 0 ∨ (0 ≤ y ∧ z ≤ J) ∨ J ≤ y := by
  by_cases h₁ : y < 0
  · have := Int.le_of_dvd (neg_pos.mpr h₁) (dvd_neg.mpr hy)
    omega
  by_cases h₂ : y < J
  · have := Int.le_of_dvd (sub_pos.mpr h₂) (dvd_sub hd hy)
    omega
  omega

theorem up_gain (hh : 0 < h) (hJ : 0 ≤ J) (hd : h ∣ J) (hy : h ∣ y)
    (hz : z = y + h) (c : ℝ) :
    potential h J c z - potential h J c y =
      (clip J y : ℝ) * (z - (y : ℝ)) - c * ((clip J z : ℝ) - clip J y) := by
  rcases up_cases hd hy hz with h₁ | ⟨h₁,h₂⟩ | h₁
  · rw [potential_zero hJ h₁, potential_zero hJ (by omega : y ≤ 0),
      clip_zero hJ h₁, clip_zero hJ (by omega : y ≤ 0)]
    simp
  · have hcy : clip J y = y := by unfold clip; omega
    have hcz : clip J z = z := by unfold clip; omega
    unfold potential
    rw [hcy,hcz,max_eq_left (show z-J ≤ 0 by omega),max_eq_left (show y-J ≤ 0 by omega),hz]
    push_cast
    ring
  · have hcy : clip J y = J := by unfold clip; omega
    have hcz : clip J z = J := by unfold clip; omega
    unfold potential
    rw [hcy,hcz,max_eq_right (show 0 ≤ z-J by omega),max_eq_right (show 0 ≤ y-J by omega)]
    push_cast
    ring

theorem step_gain (hh : 0 < h) (hJ : 0 ≤ J) (hd : h ∣ J) (hy : h ∣ y)
    (hz : h ∣ z) (hs : |z-y| = h ∨ z = y) (c : ℝ) :
    (clip J y : ℝ) * ((z : ℝ) - y) - c * |(clip J z : ℝ) - clip J y| =
    potential h J c z - potential h J c y -
      (h + 2*c) * (max 0 (clip J y - clip J z) : ℤ) := by
  rcases hs with hs | rfl
  · rw [abs_eq_max_neg] at hs
    rcases le_total y z with hl | hl
    · have hle := clip_mono (J := J) hl
      rw [up_gain hh hJ hd hy (by omega : z = y+h), max_eq_left (by omega : clip J y - clip J z ≤ 0),
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))]
      simp
    · have hle := clip_mono (J := J) hl
      rw [← neg_sub (potential h J c y), up_gain hh hJ hd hz (by omega : y = z+h),
        max_eq_right (by omega : 0 ≤ clip J y - clip J z),
        abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hle))]
      have he : (y : ℝ) = z + (h : ℝ) := by exact_mod_cast (by omega : y = z+h)
      push_cast
      rw [he]
      ring
  · simp

/-- Used between two coarse updates, where the coarse reference is the anchor for measuring retreat.
-/
theorem retreat_bound {N d r a b : ℤ} (hJ : 0 ≤ J) (hr : d ≤ r ∧ r ≤ N-d)
    (ha : h ∣ a) (hd : h ∣ d) (hN : h ∣ N) (hs : |b-a| = h ∨ b = a) :
    2 * (max 0 (clip J (d-a) - clip J (d-b)) +
         max 0 (clip J (a-N+d) - clip J (b-N+d))) + |b-r| ≤ |b-a| + |a-r| := by
  have hl : a < d → b ≤ d := by
    intro h'
    have := Int.le_of_dvd (sub_pos.mpr h') (dvd_sub hd ha)
    simp only [abs_eq_max_neg] at hs
    omega
  have hu : N-d < a → N-d ≤ b := by
    intro h'
    have := Int.le_of_dvd (sub_pos.mpr h') (dvd_sub ha (dvd_sub hN hd))
    simp only [abs_eq_max_neg] at hs
    omega
  have htri := abs_sub_le b a r
  by_cases ht : a < d
  · rw [clip_zero hJ (by omega : a-N+d ≤ 0), clip_zero hJ (by omega : b-N+d ≤ 0)]
    simp only [clip, abs_eq_max_neg]
    omega
  by_cases ht' : N-d < a
  · rw [clip_zero hJ (by omega : d-a ≤ 0), clip_zero hJ (by omega : d-b ≤ 0)]
    simp only [clip, abs_eq_max_neg]
    omega
  rw [clip_zero hJ (by omega : d-a ≤ 0), clip_zero hJ (by omega : a-N+d ≤ 0)]
  have := clip_bounds (y := d-b) hJ
  have := clip_bounds (y := b-N+d) hJ
  omega

end Outer

end CoarseMoveCountTradeableVolatilitySynthesis

