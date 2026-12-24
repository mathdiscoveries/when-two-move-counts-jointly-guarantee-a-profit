/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.TickEstimate

/-!
# The compact space of deterministic rules

Positions are chosen separately on each finite price history. Each stopped
profit is a continuous concave function of those choices. Finite expected
duration gives an integrable majorant independent of the choices.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


namespace Game
noncomputable section

abbrev Pure := (t : ℕ) → (Fin (t+1) → ℤ) → Set.Icc (-1 : ℝ) 1

instance : Nonempty Pure := ⟨fun _ _ => ⟨0,by norm_num⟩⟩

def pureRule (p : Pure) : Rule where
  seedLaw := Measure.dirac 0
  isProbability := inferInstance
  position := fun t _ η => p t η
  measurable_position := fun _ => measurable_from_prod_countable_left fun _ => by dsimp; exact measurable_const
  abs_position_le := fun t _ η => abs_le.mpr (p t η).property

def fixSeed (H : Rule) (s : ℝ) : Pure :=
  fun t η => ⟨_,abs_le.mp (H.abs_position_le t s η)⟩

def payoff (N : ℕ) (c : ℝ) (p : Pure) (ω : ℕ → ℤ) := profit N c (pureRule p) 0 ω

theorem profit_fixed (N : ℕ) (c : ℝ) (H : Rule) (s : ℝ) (ω : ℕ → ℤ) :
    payoff N c (fixSeed H s) ω = profit N c H s ω := by
  unfold payoff profit
  apply sum_congr rfl
  intro i _
  cases i <;> rfl

theorem pure_profit (N : ℕ) (c : ℝ) (p : Pure) (s : ℝ) (ω : ℕ → ℤ) :
    profit N c (pureRule p) s ω = payoff N c p ω := by
  unfold payoff profit
  apply sum_congr rfl
  intro i _
  cases i <;> rfl

variable {N x : ℕ} {c : ℝ} {Q : Measure (ℕ → ℤ)}

theorem measurable_payoff (p : Pure) : Measurable (payoff N c p) :=
  (measurable_profit N c (pureRule p)).comp (measurable_const.prodMk measurable_id)

theorem pure_integrable (hq : IsPriceLaw N x Q) (hx : 0 < x) (hx' : x < N)
    (ht : Integrable (fun ω => (settleTime N ω : ℝ)) Q) (hc : 0 ≤ c) (p : Pure) :
    Integrable (payoff N c p) Q := by
  apply (ht.const_mul (1+2*c)).mono' (measurable_payoff p).aestronglyMeasurable
  filter_upwards [hq.2] with ω hw
  exact profit_bound hw hx hx' hc _ _

theorem continuous_payoff (ω : ℕ → ℤ) : Continuous fun p => payoff N c p ω := by
  have hh (t : ℕ) : Continuous fun p => holding (pureRule p) 0 ω t :=
    continuous_subtype_val.comp ((continuous_apply _).comp (continuous_apply t))
  have hp (t : ℕ) : Continuous fun p => prevHolding (pureRule p) 0 ω t := by
    cases t
    · exact continuous_const
    · apply hh
  unfold payoff profit
  exact continuous_finsetSum _ fun i _ =>
    ((hh i).mul continuous_const).sub (continuous_const.mul ((hh i).sub (hp i)).abs)

theorem continuous_average (hq : IsPriceLaw N x Q) (hx : 0 < x) (hx' : x < N)
    (ht : Integrable (fun ω => (settleTime N ω : ℝ)) Q) (hc : 0 ≤ c) :
    Continuous fun p => ∫ ω, payoff N c p ω ∂Q := by
  apply continuous_of_dominated (F := payoff N c)
    (fun p => (measurable_payoff p).aestronglyMeasurable) _ (ht.const_mul (1+2*c))
    (Filter.Eventually.of_forall continuous_payoff)
  intro p
  filter_upwards [hq.2] with ω hw
  exact profit_bound hw hx hx' hc _ _

theorem mix_pure (p q : Pure) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b=1) (hc : 0 ≤ c) :
    ∃ r : Pure, ∀ ω, a*payoff N c p ω + b*payoff N c q ω ≤ payoff N c r ω := by
  let r : Pure := fun t η => ⟨a*(p t η).val + b*(q t η).val, by
    have hp := (p t η).property
    have hq := (q t η).property
    constructor
    · linarith [mul_le_mul_of_nonneg_left hp.1 ha,mul_le_mul_of_nonneg_left hq.1 hb]
    · linarith [mul_le_mul_of_nonneg_left hp.2 ha,mul_le_mul_of_nonneg_left hq.2 hb]⟩
  refine ⟨r,fun ω => ?_⟩
  unfold payoff profit
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro t _
  have hh : holding (pureRule r) 0 ω t =
      a*holding (pureRule p) 0 ω t + b*holding (pureRule q) 0 ω t := rfl
  have hp : prevHolding (pureRule r) 0 ω t =
      a*prevHolding (pureRule p) 0 ω t + b*prevHolding (pureRule q) 0 ω t := by
    cases t
    · simp [prevHolding]
    · rfl
  have h (u v w z : ℝ) : |a*u + b*v - (a*w+b*z)| ≤ a*|u-w| + b*|v-z| := by
    rw [show a*u+b*v-(a*w+b*z) = a*(u-w)+b*(v-z) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  rw [hh,hp]
  linarith only [mul_le_mul_of_nonneg_left (h (holding (pureRule p) 0 ω t)
    (holding (pureRule q) 0 ω t) (prevHolding (pureRule p) 0 ω t) (prevHolding (pureRule q) 0 ω t)) hc]

end
end Game

end CoarseMoveCountTradeableVolatilitySynthesis

