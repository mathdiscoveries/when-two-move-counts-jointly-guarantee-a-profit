/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Cash

/-!
# Bounds on the profit of reference rules

Inventory is marked at the most recent fine reference for an upper bound.
At the terminal tick the fine reference coincides with the settlement price
and the continuation reserve pays exactly the marked inventory.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


open IsGrid
variable {L N x t : ℕ} {d : Fin (L+1) → ℕ} {ω : ℕ → ℤ} {s c : ℝ} {H : Rule}
  {g : (Fin (L+1) → ℤ) → ℝ → ℝ}

theorem IsGrid.at_end (hd : IsGrid N x d) (hw : IsPricePath N x ω) :
    reference (d 0) ω (settleTime N ω) = ω (settleTime N ω) ∧
    ¬ (0 < state d ω (settleTime N ω) 0 ∧ state d ω (settleTime N ω) 0 < (N/d 0 : ℕ)) := by
  have he : (d 0 : ℤ) ∣ ω (settleTime N ω) := by
    rcases hw.hit with he | he <;> rw [he]
    · exact dvd_zero _
    · exact_mod_cast hd.divides_end _
  refine ⟨reference_hit he,?_⟩
  rw [state,reference_hit he]
  rcases hw.hit with ht | ht <;> simp [ht,Int.natCast_ediv]

theorem IsGrid.last_update (hd : IsGrid N x d) (hw : IsPricePath N x ω) :
    settleTime N ω = 0 ∨ reference (d 0) ω (settleTime N ω) ≠
      reference (d 0) ω (settleTime N ω - 1) := by
  have ht := hw.before hd.start_pos hd.start_lt
  have he := (hd.at_end hw).2
  generalize settleTime N ω = t at *
  cases t with
  | zero => exact Or.inl rfl
  | succ t =>
    right
    intro hs
    rw [Nat.add_sub_cancel] at hs
    apply he
    unfold state
    rw [hs]
    exact hd.state_interior ht

theorem FollowsReferences.upper (hH : FollowsReferences d g H) (hd : IsGrid N x d)
    (hw : IsPricePath N x ω) (hc : 0 ≤ c) (s : ℝ) :
    profit N c H s ω ≤ d 0 * (moveCount N (d 0) ω : ℝ) := by
  have hu (t) (ht : Prefix N x ω t) : cash c H s ω t +
      (reference (d 0) ω t : ℝ) * prevHolding H s ω t ≤ travel (d 0) ω t := by
    induction t with
    | zero => simp [cash,prevHolding]
    | succ t ih =>
      have hi := ih (ht.take (Nat.le_succ _))
      have ha : (ω t : ℝ) * (holding H s ω t - prevHolding H s ω t) =
          (reference (d 0) ω t : ℝ) * (holding H s ω t - prevHolding H s ω t) := by
        cases t with
        | zero => rfl
        | succ t =>
          by_cases he : reference (d 0) ω (t+1) = reference (d 0) ω t
          · rw [(hH s ω).2,ite_eq_left he,prevHolding,sub_self,mul_zero,mul_zero]
          · rw [(hd.changed (ht.take (Nat.le_succ _)) he).1]
      have hb : |holding H s ω t| ≤ 1 := H.abs_position_le _ _ _
      have hg := le_trans (le_abs_self (((reference (d 0) ω (t+1) : ℝ) - reference (d 0) ω t)
         * holding H s ω t)) ((abs_mul _ _).le.trans (mul_le_of_le_one_right (abs_nonneg _) hb))
      rw [cash_step,ha,prevHolding,ht.travel_step hd.scale_pos (hd.divides_start _),
        Int.cast_add, Int.cast_abs, Int.cast_sub]
      linarith only [hi,hg,mul_nonneg hc (abs_nonneg (holding H s ω t - prevHolding H s ω t))]
  have he := hu _ (hw.before hd.start_pos hd.start_lt)
  rw [travel_final,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,(hd.at_end hw).1,cash,
    sub_add_cancel] at he
  exact he

namespace LP
variable {l : Data L →ₗ[ℝ] ℝ}

theorem Support.path_lower (hd : IsGrid N x d) (hc : 0 ≤ c)
    (h : Support (N/d 0) (x/d 0) (scales d) (c/d 0) l)
    (hw : IsPricePath N x ω) (hH : FollowsReferences d g H)
    (hp : ∀ i, Prefix N x ω i →
      (i = 0 ∨ reference (d 0) ω i ≠ reference (d 0) ω (i-1)) →
      Pays (N/d 0) (x/d 0) (scales d) (c/d 0) l (state d ω i)
        (prevHolding H s ω i) (holding H s ω i)) :
    d 0 * (-l (rhs 0) + ∑ i, price l i * (moveCount N (d i) ω : ℝ)) ≤ profit N c H s ω := by
  have ht := hw.before hd.start_pos hd.start_lt
  have hb := (h.accounts hd hc ht hH hp).2 (hd.last_update hw)
  rw [Covered,accrued_final hd hw,h.closing (hd.at_end hw).2,← mul_assoc,cash] at hb
  have he : (d 0 : ℝ) * state d ω (settleTime N ω) 0 = ω (settleTime N ω) := by
    exact_mod_cast (hd.mul_state ht 0).trans (hd.at_end hw).1
  rw [he,sub_add_cancel] at hb
  exact hb

end LP

end CoarseMoveCountTradeableVolatilitySynthesis

