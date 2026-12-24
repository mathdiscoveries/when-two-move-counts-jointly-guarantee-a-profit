/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Visits

/-!
# Finite chains with killing

The stop probability and transition probabilities sum to one in each row.
A reachable occupation vector gives total terminal probability one and
summable masses over all generations.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


open Filter Topology

namespace Occupation
noncomputable section
variable {I : Type} [Fintype I]

/-- A chain with given expected visits. Stopping is tested before each next transition. -/
structure Chain (I : Type) [Fintype I] where
  P : I → I → ℝ
  α : I → ℝ
  v : I → ℝ
  stop : I → ℝ
  balance : Balance P α v
  reach : ∀ j, 0 < v j → ∃ i, 0 < α i ∧ Relation.ReflTransGen (fun a b => 0 < P a b) i j
  stop_nonneg : ∀ i, 0 ≤ stop i
  row : ∀ i, stop i + ∑ j, P i j = 1
  start : ∑ i, α i = 1

namespace Chain
variable (C : Chain I)

/-- Mass in generation n, including paths that stop in that generation. -/
def total (n : ℕ) := ∑ i, mass C.P C.α n i

/-- Expected contribution of a state reward in generation n. -/
def reward (r : I → ℝ) (n : ℕ) := ∑ i, mass C.P C.α n i * r i

theorem sum_reward (r : I → ℝ) : HasSum (C.reward r) (∑ i, C.v i * r i) :=
  hasSum_sum (f := fun i n => mass C.P C.α n i * r i)
    (fun i _ => (C.balance.hasSum C.reach i).mul_right _)

theorem total_sum : HasSum C.total (∑ i, C.v i) :=
  hasSum_sum (f := fun i n => mass C.P C.α n i) (fun i _ => C.balance.hasSum C.reach i)

theorem total_nonneg (n) : 0 ≤ C.total n := sum_nonneg fun i _ => C.balance.nonneg n i

theorem terminal_sum : HasSum (C.reward C.stop) 1 := by
  have he (i) : C.v i * C.stop i = C.v i - ∑ j, C.v i * C.P i j := by
    rw [← mul_sum]
    linear_combination C.v i * C.row i
  have h : (∑ i, C.v i * C.stop i) = 1 := by
    simp only [he,sum_sub_distrib]
    rw [sum_comm (f := fun i j => C.v i * C.P i j)]
    have h' := sum_congr (s₁ := univ) rfl (fun j _ => C.balance.eqn j)
    rw [sum_add_distrib,C.start] at h'
    linarith
  rw [← h]
  exact C.sum_reward _

theorem total_anti : Antitone C.total := by
  apply antitone_nat_of_succ_le
  intro n
  unfold total
  simp only [mass]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [← mul_sum]
  exact mul_le_of_le_one_right (C.balance.nonneg n i) (by linarith [C.row i,C.stop_nonneg i])

/-- Summability and monotonicity control any prefix payoff of linear growth. -/
theorem total_decay : Tendsto (fun n : ℕ => (n : ℝ) * C.total n) atTop (𝓝 0) := by
  let S := fun n => ∑ i ∈ range n, C.total i
  have ht : Tendsto S atTop (𝓝 (∑ i, C.v i)) := C.total_sum.tendsto_sum_nat
  have hu : Tendsto (fun n : ℕ => 2 * (S n - S (n/2))) atTop (𝓝 0) := by
    have hd : Tendsto (fun n : ℕ => n/2) atTop atTop := by
      refine tendsto_atTop.2 fun n => ?_
      filter_upwards [eventually_ge_atTop (2*n)] with m hm
      omega
    simpa [Function.comp_def] using (ht.sub (ht.comp hd)).const_mul 2
  refine squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg n) (C.total_nonneg n)) ?_ hu
  intro n
  have hn : n/2 ≤ n := Nat.div_le_self _ _
  have h : ((n-n/2 : ℕ) : ℝ) * C.total n ≤ S n - S (n/2) := by
    unfold S
    rw [← sum_Ico_eq_sub _ hn]
    simpa using sum_le_sum (s := Ico (n/2) n) (fun i hi =>
      C.total_anti (mem_Ico.mp hi).2.le)
  have he : (n : ℝ) ≤ 2 * (↑(n-n/2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n ≤ 2 * (n-n/2))
  linarith only [h,mul_le_mul_of_nonneg_right he (C.total_nonneg n)]

end Chain
end
end Occupation

end CoarseMoveCountTradeableVolatilitySynthesis

