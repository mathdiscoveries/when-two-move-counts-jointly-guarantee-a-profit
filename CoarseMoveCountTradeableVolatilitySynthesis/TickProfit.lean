/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Retreat
public import CoarseMoveCountTradeableVolatilitySynthesis.Segments

/-!
# Lifting the outer position to ticks

The correction to the reference account is the current marked displacement and
the turnover charged on arrival. Both vanish at settlement because the position
has already saturated before the last fine move.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


namespace Outer

variable {N x h d J t : ℕ} {ω : ℕ → ℤ} {H : Rule} {s c : ℝ}

theorem Market.tick (m : Market N x h d J) (hx : ω 0 = x)
    (hH : ∀ i, (J : ℝ) * holding H s ω i = weight N d J (reference h ω i)) (t : ℕ) :
    (J : ℝ) * (∑ i ∈ range t,
      (holding H s ω i * ((ω (i+1) : ℝ) - ω i) - c * |holding H s ω i - prevHolding H s ω i|)) =
    proceeds N d h J c ω t +
      (weight N d J (reference h ω t) : ℝ) * ((ω t : ℝ) - reference h ω t) +
      c * |(weight N d J (reference h ω t) : ℝ) - J * prevHolding H s ω t| := by
  induction t with
  | zero =>
    have hb := m.middle (r := x) (by exact_mod_cast And.intro m.hx m.hxN) (Int.ofNat_dvd.mpr m.hdx)
    simp [proceeds,prevHolding,reference,hx,weight_zero (Int.natCast_nonneg J) hb]
  | succ t ih =>
    have same : (weight N d J (reference h ω (t+1)) : ℝ) *
        ((ω (t+1) : ℝ) - reference h ω (t+1)) =
        (weight N d J (reference h ω t) : ℝ) *
        ((ω (t+1) : ℝ) - reference h ω (t+1)) := by
      rw [reference]
      split <;> simp
    have ha : (J : ℝ) * |holding H s ω t - prevHolding H s ω t| =
        |(weight N d J (reference h ω t) : ℝ) - J * prevHolding H s ω t| := by
      rw [← hH t, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) J)]
    unfold proceeds at ih ⊢
    rw [sum_range_succ, sum_range_succ, mul_add, ih, mul_sub (J : ℝ), ← mul_assoc, hH t,
      mul_left_comm (J : ℝ) c, ha, prevHolding, hH t, same]
    ring

theorem Market.last_trade (m : Market N x h d J) (ht : Prefix N x ω (t+1))
    (he : ω (t+1) = 0 ∨ ω (t+1) = N) :
    weight N d J (reference h ω (t+1)) = weight N d J (reference h ω t) := by
  have hv : (h : ℤ) ∣ ω (t+1) := by
    rcases he with he | he <;> rw [he]
    · exact dvd_zero _
    · exact_mod_cast dvd_trans m.hd m.hdvdN
  have hs := m.fine_step ht
  rw [reference_hit hv] at hs ⊢
  have hle : J + h ≤ d := by
    have h' := Nat.le_of_dvd (Nat.sub_pos_of_lt m.hJd) (Nat.dvd_sub m.hd m.hdJ)
    have := m.hJd
    omega
  have := m.hdN
  rw [abs_eq_max_neg] at hs
  unfold weight clip
  rcases he with he | he <;> omega

theorem Market.profit_eq (m : Market N x h d J) (hw : IsPricePath N x ω)
    (hH : ∀ i, (J : ℝ) * holding H s ω i = weight N d J (reference h ω i)) (c : ℝ) :
    (J : ℝ) * profit N c H s ω =
      J * ((d : ℝ) - (J + (h : ℝ))/2 - c) -
        (h + 2*c) * retreats N d h J ω (settleTime N ω) := by
  have ht := hw.before m.hx m.hxN
  have he := hw.hit
  have hd : (h : ℤ) ∣ ω (settleTime N ω) := by
    rcases he with he | he <;> rw [he]
    · exact dvd_zero _
    · exact_mod_cast dvd_trans m.hd m.hdvdN
  have hs : (J : ℝ) * prevHolding H s ω (settleTime N ω) =
      weight N d J (reference h ω (settleTime N ω)) := by
    generalize settleTime N ω = u at ht he ⊢
    cases u with
    | zero =>
      have := hw.1
      have := m.hx
      have := m.hxN
      omega
    | succ t => rw [prevHolding, hH, m.last_trade ht he]
  have hJd : (J : ℤ) ≤ d := by exact_mod_cast m.hJd.le
  have hdN : (d : ℤ) ≤ N := by have := m.hdN; omega
  rw [profit, m.tick hw.1 hH, hs, m.account ht, reference_hit hd, book_end
    (Int.natCast_nonneg J) hJd hdN he]
  simp

theorem Market.profit_bounds (m : Market N x h d J) (hw : IsPricePath N x ω)
    (hH : ∀ i, (J : ℝ) * holding H s ω i = weight N d J (reference h ω i)) (hc : 0 ≤ c) :
    let A := (d : ℝ) - (J + (h : ℝ))/2 - c
    A - (h + 2*c) * (h * (moveCount N h ω : ℝ) - d * (moveCount N d ω : ℝ)) / (2*J) ≤
      profit N c H s ω ∧ profit N c H s ω ≤ A := by
  have h₁ := m.budget (hw.before m.hx m.hxN)
  rw [travel_final, travel_final] at h₁
  have h₂ : 2 * (retreats N d h J ω (settleTime N ω) : ℝ) ≤
      h * (moveCount N h ω : ℝ) - d * (moveCount N d ω : ℝ) := by
    have h' := (le_add_of_nonneg_right (abs_nonneg _)).trans h₁
    exact_mod_cast (le_sub_iff_add_le.mpr h')
  have h₃ : (0 : ℝ) ≤ retreats N d h J ω (settleTime N ω) := by exact_mod_cast retreats_nonneg
  have h₄ : (0 : ℝ) < J := by exact_mod_cast m.hJ
  have h₅ : (0 : ℝ) ≤ h + 2*c := by positivity
  have he := m.profit_eq hw hH c
  dsimp only
  constructor
  · rw [sub_le_comm, le_div_iff₀ (by positivity)] -- orient the budget after clearing the denominator
    linarith only [he, mul_le_mul_of_nonneg_left h₂ h₅]
  · apply (mul_le_mul_iff_right₀ h₄).mp
    rw [he]
    exact sub_le_self _ (mul_nonneg h₅ h₃)

end Outer

end CoarseMoveCountTradeableVolatilitySynthesis

