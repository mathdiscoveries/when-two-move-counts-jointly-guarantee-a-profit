/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.ChainCounts
public import CoarseMoveCountTradeableVolatilitySynthesis.TickEstimate

/-!
# A simultaneous shadow-price cap

For each fixed seed, mark the current inventory at the shadow price. The cost
of a trade covers any favorable difference between shadow and observed prices.
The expected gain on holding the new inventory is bounded by the absolute
conditional drift. Integration over the independent seed preserves the cap.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


namespace Occupation.Walk
noncomputable section
variable {I : Type} [Fintype I] {N x : ℕ} {c : ℝ} {S : I → ℝ} {W : Walk N x I}

/-- A state-dependent shadow in the transaction band, equal to the settlement payoff. -/
structure Shadow (W : Walk N x I) (c : ℝ) (S : I → ℝ) : Prop where
  band : ∀ i, |S i - W.X i| ≤ c
  terminal : ∀ i, 0 < W.stop i → S i = W.X i

/-- Signed drift conditional on the current state. -/
def drift (W : Walk N x I) (S : I → ℝ) (i : I) : ℝ :=
  ∑ j, W.P i j * (S j - S i)

/-- Cash with the incoming holding marked at the state shadow. -/
def account (W : Walk N x I) (c : ℝ) (S : I → ℝ) (H : Rule) (s : ℝ) (n : ℕ) (i : I)
    (a : Fin n → I) : ℝ :=
  cash c H s (W.path n i a) n + S i * prevHolding H s (W.path n i a) n

theorem Shadow.next (h : W.Shadow c S) (H : Rule) (s : ℝ) (n i a j) :
    W.account c S H s (n+1) j (Fin.cons i a) ≤ W.account c S H s n i a +
      holding H s (W.path n i a) n * (S j - S i) := by
  have he := W.agree n i a j
  rw [account,account,cash_step,cash_agree he,prevHolding,holding_agree he,
    previous_agree he,he n le_rfl,path_end]
  let u := holding H s (W.path n i a) n - prevHolding H s (W.path n i a) n
  have hi : (S i - W.X i) * u ≤ c * |u| := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h.band i) (abs_nonneg _)
  unfold u at hi
  linarith only [hi]

theorem Shadow.pays (h : W.Shadow c S) (H : Rule) (s : ℝ) :
    W.Pays W.path (profit N c H s) (fun i => |W.drift S i|) (W.account c S H s) := by
  intro n i a hw
  let A := W.account c S H s n i a
  let b := holding H s (W.path n i a) n
  have he : W.stop i * profit N c H s (W.path n i a) = W.stop i * A := by
    rcases (W.stop_nonneg i).eq_or_lt with hz | hs
    · simp [← hz]
    · unfold A
      rw [profit,(W.at_stop n i a hw hs).2,account,cash,path_end,h.terminal i hs,sub_add_cancel]
  rw [he]
  have hi (j) : W.P i j * W.account c S H s (n+1) j (Fin.cons i a) ≤
      W.P i j * A + b * (W.P i j * (S j - S i)) := by
    apply (mul_le_mul_of_nonneg_left (h.next H s n i a j) (W.balance.transition i j)).trans
    unfold A b
    exact le_of_eq (by ring)
  apply (add_le_add le_rfl (sum_le_sum (s := univ) (fun j _ => hi j))).trans
  rw [sum_add_distrib,← sum_mul,← mul_sum,← add_assoc,← add_mul,W.row,one_mul]
  have hb : |b| ≤ 1 := H.abs_position_le _ _ _
  apply add_le_add le_rfl
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hb

theorem Shadow.lower (h : W.Shadow c S) (hc : 0 ≤ c) (H : Rule) (s : ℝ) (n i a)
    (hw : 0 < W.wt n i a) :
    -(1 + 3*c) * n ≤ W.account c S H s n i a := by
  cases n with
  | zero => simp [account,cash,prevHolding]
  | succ n =>
    have hm := (W.prefix_ok _ _ _ hw).marked hc H s
    rw [path_end,abs_le] at hm
    let u := prevHolding H s (W.path (n+1) i a) (n+1)
    have hu : |(S i - W.X i) * u| ≤ c := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (prev_bound _ _ _ _)).trans (h.band i)
    rw [abs_le] at hu
    unfold u at hu
    unfold account
    push_cast at *
    linarith only [hu.1,hm.1,mul_nonneg hc (Nat.cast_nonneg (α := ℝ) n)]

theorem Shadow.cap (h : W.Shadow c S) (hx : 0 < x) (hx' : x < N) (hc : 0 ≤ c) :
    CapsEveryRule N c W.Q (↑(∑ i, W.v i * |W.drift S i| : ℝ)) := by
  apply cap_of_seed_bound W.law_ok hx hx' W.finite_time hc
  intro H s
  have hi := W.integrable_of_time (f := profit N c H s) (fun _ hw => profit_bound hw hx hx' hc H s)
  have he := W.bound W.path (h.pays H s) hi (h.lower hc H s)
  have h₀ : W.avg 0 (W.account c S H s 0) = 0 := by
    simp [Chain.avg,account,cash,prevHolding]
  rwa [h₀,zero_add] at he

end
end Occupation.Walk

end CoarseMoveCountTradeableVolatilitySynthesis

