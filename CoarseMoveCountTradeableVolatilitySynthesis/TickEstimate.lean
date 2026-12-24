/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Cash
public import CoarseMoveCountTradeableVolatilitySynthesis.Expectation

/-!
# Uniform estimates on tick accounts

A one-tick price increment has absolute value one and turnover is at most two.
The resulting bound applies to all seeds and to every law of finite expected
duration.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


variable {N x t : ℕ} {c s : ℝ} {H : Rule} {ω η : ℕ → ℤ}

theorem holding_agree (he : ∀ i ≤ t, ω i = η i) : holding H s ω t = holding H s η t := by
  unfold holding
  congr 1
  funext i
  exact he i (Nat.le_of_lt_succ i.isLt)

theorem previous_agree (he : ∀ i ≤ t, ω i = η i) :
    prevHolding H s ω t = prevHolding H s η t := by
  cases t with
  | zero => rfl
  | succ t => exact holding_agree (fun i hi => he i (by omega))

theorem cash_agree (he : ∀ i ≤ t, ω i = η i) : cash c H s ω t = cash c H s η t := by
  rw [cash,cash,previous_agree he,he _ le_rfl]
  congr 1
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  have hu := fun j (hj : j ≤ i) => he j (by omega)
  rw [holding_agree hu,previous_agree hu,he i (by omega),he (i+1) (by omega)]

theorem prev_bound (H : Rule) (s ω t) : |prevHolding H s ω t| ≤ 1 := by
  cases t with
  | zero => simp [prevHolding]
  | succ t => exact H.abs_position_le _ _ _

theorem Prefix.marked (ht : Prefix N x ω t) (hc : 0 ≤ c) (H : Rule) (s : ℝ) :
    |cash c H s ω t + ω t * prevHolding H s ω t| ≤ (1 + 2*c)*t := by
  rw [cash,sub_add_cancel]
  apply le_trans (abs_sum_le_sum_abs _ _)
  conv_rhs => rw [mul_comm,← nsmul_eq_mul,← card_range t,← sum_const]
  apply sum_le_sum
  intro i hi
  have hh : |holding H s ω i| ≤ 1 := H.abs_position_le _ _ _
  have hp := prev_bound H s ω i
  have hs : |(ω (i+1) : ℝ) - ω i| = 1 := by
    rcases ht.step i (mem_range.mp hi) with he | he <;> rw [he] <;> push_cast <;> simp
  apply (abs_sub _ _).trans
  rw [abs_mul,hs,mul_one,abs_mul,abs_of_nonneg hc]
  apply add_le_add hh
  rw [mul_comm (2 : ℝ) c]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [abs_abs]
  apply (abs_sub _ _).trans
  linarith

theorem profit_bound (hw : IsPricePath N x ω) (hx : 0 < x) (hx' : x < N) (hc : 0 ≤ c)
    (H : Rule) (s : ℝ) : |profit N c H s ω| ≤ (1+2*c)*settleTime N ω := by
  have h := (hw.before hx hx').marked hc H s
  rwa [cash,sub_add_cancel] at h

theorem finite_profit {Q} (hq : IsPriceLaw N x Q) (hx : 0 < x) (hx' : x < N)
    (ht : Integrable (fun ω => (settleTime N ω : ℝ)) Q) (hc : 0 ≤ c) (H : Rule) :
    Integrable (fun a : ℝ × (ℕ → ℤ) => profit N c H a.1 a.2) (H.seedLaw.prod Q) := by
  have : IsProbabilityMeasure H.seedLaw := H.isProbability
  have : IsProbabilityMeasure Q := hq.1
  apply ((ht.const_mul (1+2*c)).comp_snd H.seedLaw).mono'
    (measurable_profit N c H).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hq.2] with a ha
  exact profit_bound ha hx hx' hc H _

theorem cap_of_seed_bound {Q} (hq : IsPriceLaw N x Q) (hx : 0 < x) (hx' : x < N)
    (ht : Integrable (fun ω => (settleTime N ω : ℝ)) Q) (hc : 0 ≤ c) {v : ℝ}
    (hb : ∀ H s, (∫ ω, profit N c H s ω ∂Q) ≤ v) : CapsEveryRule N c Q v := by
  intro H _
  have : IsProbabilityMeasure H.seedLaw := H.isProbability
  have : IsProbabilityMeasure Q := hq.1
  have hi := finite_profit hq hx hx' ht hc H
  rw [expectedProfit,extended_integral hi,EReal.coe_le_coe_iff,integral_prod _ hi]
  simpa using integral_mono hi.integral_prod_left (integrable_const v) (fun s => hb H s)

end CoarseMoveCountTradeableVolatilitySynthesis

