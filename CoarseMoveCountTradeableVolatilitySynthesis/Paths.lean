/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Grid

/-!
# Reference travel on finite prefixes

We measure total variation in ticks. For nested grids the excess travel of the fine
reference pays for its current distance from the coarse reference.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


variable {N x t a b : ℕ} {ω η : ℕ → ℤ}

/-- A walk checked up to time t, with no requirements after that time. -/
structure Prefix (N x : ℕ) (ω : ℕ → ℤ) (t : ℕ) : Prop where
  start : ω 0 = x
  interior : ∀ i < t, 0 < ω i ∧ ω i < N
  step : ∀ i < t, ω (i+1) = ω i + 1 ∨ ω (i+1) = ω i - 1

theorem Prefix.take (h : Prefix N x ω t) {u : ℕ} (hu : u ≤ t) : Prefix N x ω u :=
  ⟨h.start, fun i hi => h.interior i (hi.trans_le hu), fun i hi => h.step i (hi.trans_le hu)⟩

theorem IsPricePath.hit (h : IsPricePath N x ω) :
    ω (settleTime N ω) = 0 ∨ ω (settleTime N ω) = N :=
  Nat.sInf_mem (s := {i | ω i = 0 ∨ ω i = N}) h.2.2.2

theorem IsPricePath.before (h : IsPricePath N x ω) (hx : 0 < x) (hx' : x < N) :
    Prefix N x ω (settleTime N ω) := by
  have hne (i) (hi : i < settleTime N ω) : ¬ (ω i = 0 ∨ ω i = N) :=
    fun he => hi.not_ge (Nat.sInf_le (s := {j | ω j = 0 ∨ ω j = N}) he)
  have step (i) (hi : i < settleTime N ω) :=
    h.2.1 i (fun he => hne i hi (.inl he)) (fun he => hne i hi (.inr he))
  refine ⟨h.1, ?_, step⟩
  intro i hi
  induction i with
  | zero => rw [h.1]; omega
  | succ i ih =>
    have hi' := Nat.lt_of_succ_lt hi
    have := ih hi'
    have := step i hi'
    have := hne (i+1) hi
    omega

/-- Travel measured in ticks, including any move at time t. -/
def travel (a : ℕ) (ω : ℕ → ℤ) (t : ℕ) : ℤ :=
  (a : ℤ) * ∑ i ∈ range t, if reference a ω (i+1) ≠ reference a ω i then 1 else 0

@[simp] theorem travel_zero : travel a ω 0 = 0 := by simp [travel]

theorem travel_final : travel a ω (settleTime N ω) = (a : ℤ) * moveCount N a ω := by
  rw [travel, moveCount, sum_boole]

theorem reference_hit (h : (a : ℤ) ∣ ω t) : reference a ω t = ω t := by
  cases t with
  | zero => rfl
  | succ t => rw [reference, ite_eq_left h]

theorem Prefix.near (h : Prefix N x ω t) (ha : 0 < a) (hx : a ∣ x) :
    (a : ℤ) ∣ reference a ω t ∧ reference a ω t - a < ω t ∧ ω t < reference a ω t + a := by
  induction t with
  | zero =>
    rw [reference, h.start]
    exact ⟨by exact_mod_cast hx, by omega, by omega⟩
  | succ t ih =>
    have hr := ih (h.take (Nat.le_succ _))
    rw [reference]
    exact updated_near hr.1 hr.2 (h.step _ (Nat.lt_succ_self _))

theorem Prefix.travel_step (h : Prefix N x ω (t+1)) (ha : 0 < a) (hx : a ∣ x) :
    travel a ω (t+1) = travel a ω t + |reference a ω (t+1) - reference a ω t| := by
  have hr := (h.take (Nat.le_succ t)).near ha hx
  have hs := h.step t (Nat.lt_succ_self _)
  rw [travel, travel, sum_range_succ, mul_add]
  congr 1
  by_cases he : reference a ω (t+1) = reference a ω t
  · simp [he]
  have ht : (a : ℤ) ∣ ω (t+1) := by
    by_contra hn
    exact he (by rw [reference, ite_eq_right hn])
  rw [ite_eq_left he, mul_one, reference_hit ht]
  rw [reference_hit ht] at he
  rcases lt_or_gt_of_ne he with hl | hl
  · have := Int.le_of_dvd (sub_pos.mpr hl) (dvd_sub hr.1 ht)
    rw [abs_of_neg (sub_neg.mpr hl)]
    omega
  · have := Int.le_of_dvd (sub_pos.mpr hl) (dvd_sub ht hr.1)
    rw [abs_of_pos (sub_pos.mpr hl)]
    omega

theorem Prefix.displacement (h : Prefix N x ω t) (ha : 0 < a) (hx : a ∣ x) :
    |reference a ω t - x| ≤ travel a ω t := by
  induction t with
  | zero => simp [reference, h.start]
  | succ t ih =>
    rw [h.travel_step ha hx]
    have := ih (h.take (Nat.le_succ _))
    have := abs_sub_le (reference a ω (t+1)) (reference a ω t) (x : ℤ)
    omega

theorem Prefix.nested (h : Prefix N x ω t) (ha : 0 < a) (hb : 0 < b)
    (hab : a ∣ b) (hx : b ∣ x) :
    travel b ω t + |reference a ω t - reference b ω t| ≤ travel a ω t := by
  induction t with
  | zero => simp [reference]
  | succ t ih =>
    rw [h.travel_step ha (dvd_trans hab hx), h.travel_step hb hx]
    have := ih (h.take (Nat.le_succ _))
    by_cases he : (b : ℤ) ∣ ω (t+1)
    · rw [reference_hit he, reference_hit (dvd_trans (Int.ofNat_dvd.mpr hab) he)]
      have := abs_sub_le (ω (t+1)) (reference a ω t) (reference b ω t)
      rw [sub_self, abs_zero]
      omega
    · rw [show reference b ω (t+1) = reference b ω t by rw [reference, ite_eq_right he], sub_self, abs_zero]
      have := abs_sub_le (reference a ω (t+1)) (reference a ω t) (reference b ω t)
      omega

end CoarseMoveCountTradeableVolatilitySynthesis

