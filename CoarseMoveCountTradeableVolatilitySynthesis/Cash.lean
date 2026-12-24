/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Feedback

/-!
# Cash accounting along a tick path

Before a trade the account is cash plus the marked inventory. Between reference
updates, cash after the most recent trade stays fixed. We retain a bound for
every possible next edge until the next update reveals which edge was taken.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


open IsGrid

variable {L N x t : ℕ} {d : Fin (L+1) → ℕ} {ω : ℕ → ℤ} {s c : ℝ} {H : Rule}

/-- Cash before the trade at time t. -/
noncomputable def cash (c : ℝ) (H : Rule) (s : ℝ) (ω : ℕ → ℤ) (t : ℕ) :=
  (∑ i ∈ range t, (holding H s ω i * ((ω (i+1) : ℝ) - ω i) -
    c * |holding H s ω i - prevHolding H s ω i|)) - ω t * prevHolding H s ω t

theorem cash_step :
    cash c H s ω (t+1) = cash c H s ω t -
      (ω t * (holding H s ω t - prevHolding H s ω t) +
      c * |holding H s ω t - prevHolding H s ω t|) := by
  rw [cash,cash,sum_range_succ,prevHolding]
  ring

namespace LP
open scoped Classical
noncomputable section

variable {l : Data L →ₗ[ℝ] ℝ} {g : (Fin (L+1) → ℤ) → ℝ → ℝ}

/-- Cumulative charge, including the constant part of the guarantee. -/
def accrued (l : Data L →ₗ[ℝ] ℝ) (d : Fin (L+1) → ℕ) (ω : ℕ → ℤ) (t : ℕ) :=
  -l (rhs 0) + ∑ j ∈ range t, charge l (state d ω j) (state d ω (j+1))

theorem accrued_final (hd : IsGrid N x d) (hw : IsPricePath N x ω) :
    accrued l d ω (settleTime N ω) =
    -l (rhs 0) + ∑ i, price l i * (moveCount N (d i) ω : ℝ) := by
  unfold accrued charge
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [moveCount,← sum_boole,mul_sum]
  apply sum_congr rfl
  intro j hj
  have ht := hw.before hd.start_pos hd.start_lt
  have he : state d ω j i ≠ state d ω (j+1) i ↔ reference (d i) ω (j+1) ≠ reference (d i) ω j := by
    have hu := mem_range.mp hj
    rw [ne_comm,Ne,Ne,← mul_right_inj' (Int.natCast_pos.mpr hd.scale_pos).ne',
      hd.mul_state (ht.take (Nat.succ_le_of_lt hu)),hd.mul_state (ht.take hu.le)]
  simp [he,mul_ite]

/-- After paying for the trade, the continuation test covers any next edge. -/
def Pending (N x : ℕ) (d : Fin (L+1) → ℕ) (c : ℝ) (l : Data L →ₗ[ℝ] ℝ)
    (H : Rule) (s : ℝ) (ω : ℕ → ℤ) (t : ℕ) : Prop :=
  ∀ w ∈ vertices (N/d 0) (x/d 0) (scales d), IsMove (N/d 0) (scales d) (state d ω t) w →
    d 0 * (accrued l d ω t + charge l (state d ω t) w) ≤
    cash c H s ω (t+1) + d 0 * reserve (N/d 0) (c/d 0) l w (holding H s ω t)

/-- The bound carried at the instant of a reference update. -/
def Covered (N : ℕ) (d : Fin (L+1) → ℕ) (c : ℝ) (l : Data L →ₗ[ℝ] ℝ)
    (H : Rule) (s : ℝ) (ω : ℕ → ℤ) (t : ℕ) : Prop :=
  d 0 * accrued l d ω t ≤ cash c H s ω t +
    d 0 * reserve (N/d 0) (c/d 0) l (state d ω t) (prevHolding H s ω t)

theorem advance (hd : IsGrid N x d) (hc : 0 ≤ c) (ht : Prefix N x ω t)
    (he : ω t = reference (d 0) ω t)
    (hb : Covered N d c l H s ω t)
    (hp : Pays (N/d 0) (x/d 0) (scales d) (c/d 0) l (state d ω t)
      (prevHolding H s ω t) (holding H s ω t)) :
    Pending N x d c l H s ω t := by
  intro w hw hm
  have hh : (0 : ℝ) < d 0 := by exact_mod_cast hd.scale_pos
  have h₁ : (ω t : ℝ) = (d 0 : ℝ) * state d ω t 0 := by
    exact_mod_cast (he.trans (hd.mul_state ht _).symm)
  let a := prevHolding H s ω t
  let b := holding H s ω t
  have h₂ : reserve (N/d 0) (c/d 0) l (state d ω t) a + charge l (state d ω t) w +
      ((state d ω t 0 : ℝ)*(b-a) + c/d 0*|b-a|) ≤ reserve (N/d 0) (c/d 0) l w b := by
    conv_rhs => unfold reserve
    rw [dite_eq_left (labels_nonempty (div_nonneg hc hh.le) w)]
    exact le_inf' _ _ (hp w hw hm)
  have h₃ := mul_le_mul_of_nonneg_left h₂ hh.le
  rw [mul_add,mul_add (d 0 : ℝ) (_ * (b-a)),← mul_assoc (d 0 : ℝ) (c / d 0),
    mul_div_cancel₀ _ hh.ne'] at h₃
  unfold Covered at hb
  rw [cash_step,h₁]
  unfold a b at h₃
  linarith only [hb,h₃]

theorem Support.accounts (hd : IsGrid N x d) (hc : 0 ≤ c)
    (h : Support (N/d 0) (x/d 0) (scales d) (c/d 0) l)
    (ht : Prefix N x ω t) (hH : FollowsReferences d g H)
    (hp : ∀ i, Prefix N x ω i →
      (i = 0 ∨ reference (d 0) ω i ≠ reference (d 0) ω (i-1)) →
      Pays (N/d 0) (x/d 0) (scales d) (c/d 0) l (state d ω i)
        (prevHolding H s ω i) (holding H s ω i)) :
    Pending N x d c l H s ω t ∧
    ((t = 0 ∨ reference (d 0) ω t ≠ reference (d 0) ω (t-1)) → Covered N d c l H s ω t) := by
  induction t with
  | zero =>
    have hb : Covered N d c l H s ω 0 := by
      have he := h.opening (div_nonneg hc (Nat.cast_nonneg _)) (hd.vertex ht)
        (initial_state ht.start)
      simpa [Covered,cash,prevHolding,accrued] using
        mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (d 0))
    exact ⟨advance hd hc ht rfl hb (hp _ ht (.inl rfl)),fun _ => hb⟩
  | succ t ih =>
    have hi := (ih (ht.take (Nat.le_succ _))).1
    have ha : accrued l d ω (t+1) = accrued l d ω t +
        charge l (state d ω t) (state d ω (t+1)) := by
      rw [accrued,accrued,sum_range_succ,add_assoc]
    by_cases hs : reference (d 0) ω (t+1) = reference (d 0) ω t
    · have he : state d ω (t+1) = state d ω t := by
        funext i
        unfold state
        rw [hd.same_reference ht hs]
      refine ⟨?_,by simp [hs]⟩
      have hh := (hH s ω).2 t
      rw [ite_eq_left hs] at hh
      have h₁ : accrued l d ω (t+1) = accrued l d ω t := by simp [ha,he,charge]
      unfold Pending
      rw [h₁,he,cash_step (t := t+1),prevHolding,hh]
      simpa [Pending] using hi
    · obtain ⟨he,hm⟩ := hd.changed ht hs
      have hb : Covered N d c l H s ω (t+1) := by
        rw [Covered,ha,prevHolding]
        exact hi _ (hd.vertex ht) hm
      exact ⟨advance hd hc ht he hb (hp _ ht (.inr hs)),fun _ => hb⟩

end
end LP

end CoarseMoveCountTradeableVolatilitySynthesis

