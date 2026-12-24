/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Ladder
public import CoarseMoveCountTradeableVolatilitySynthesis.ExampleBounds
public import CoarseMoveCountTradeableVolatilitySynthesis.CaseThree
public import CoarseMoveCountTradeableVolatilitySynthesis.CaseHalfTick
public import CoarseMoveCountTradeableVolatilitySynthesis.CaseTail

/-!
# Single-count and joint values for the example

For each single mean we choose a 32-state chain with zero shadow drift.
The exit weights and middle-corridor traffic vary with the mean.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


namespace Ladder
open Occupation

set_option maxHeartbeats 1000000 in
theorem coarse_mean {A B R a b e : ℝ}
    (h : (diagram A B R).Market 24 8 4 X (shadow a b e)) :
    HasMeanCount 24 8 (A+2*B+2*R) h.walk.Q := by
  rw [← coarse_total]
  apply h.mean 8 coarse rfl
  · intro i
    fin_cases i <;> norm_num [diagram,lo,down,coarse,X,Fin.val_sub]
  · intro i
    fin_cases i <;> norm_num [diagram,hi,up,down,coarse,X,Fin.val_add]

theorem fine_mean {A B R a b e : ℝ}
    (h : (diagram A B R).Market 24 8 4 X (shadow a b e)) :
    HasMeanCount 24 1 (64*A+128*(B+R)) h.walk.Q := by
  rw [← fine_total]
  exact h.mean 1 X rfl (by simp) (by simp)

theorem zero_cap {A B R a b e : ℝ}
    (h : (diagram A B R).Market 24 8 4 X (shadow a b e))
    (h₁ : A*a = (B+R)*b) (h₂ : R*b = B*e) :
    CapsEveryRule 24 4 h.walk.Q 0 := by
  have he := h.cap (by decide) (by decide) (by norm_num)
  rwa [fair h₁ h₂,EReal.coe_zero] at he

theorem coarse_only :
    ∃ Q ∈ lawsWithMean 24 8 8 16, Integrable (fun ω => (settleTime 24 ω : ℝ)) Q ∧
      CapsEveryRule 24 4 Q 0 := by
  have h := market (A := 16/31) (B := 15/31) (R := 225/31)
    (a := 45/31) (b := 3/31) (e := 45/31)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.walk.Q,⟨h.walk.law_ok,by convert coarse_mean h using 1; norm_num⟩,
    h.walk.finite_time,zero_cap h (by norm_num) (by norm_num)⟩

theorem fine_only {ν : ℝ} (hν : ν = 128 ∨ ν = 129) :
    ∃ Q ∈ lawsWithMean 24 8 1 ν, Integrable (fun ω => (settleTime 24 ω : ℝ)) Q ∧
      CapsEveryRule 24 4 Q 0 := by
  let B := (ν-64)/192
  have h := market (A := 1-B) (B := B) (R := B)
    (a := 3*B) (b := 3*(1-B)/2) (e := 3*(1-B)/2)
    (by unfold B; rcases hν with rfl | rfl <;> norm_num)
    (by unfold B; rcases hν with rfl | rfl <;> norm_num)
    (by unfold B; rcases hν with rfl | rfl <;> norm_num)
    (by ring) (by ring)
    (by unfold B; rcases hν with rfl | rfl <;> norm_num)
    (by unfold B; rcases hν with rfl | rfl <;> norm_num)
  exact ⟨h.walk.Q,⟨h.walk.law_ok,by convert fine_mean h using 1; unfold B; ring⟩,
    h.walk.finite_time,zero_cap h (by ring) (by ring)⟩

end Ladder

/-- In the example each of the three means used gives the value zero on its own. -/
theorem example_single_counts :
    guaranteedValue 24 4 (lawsWithMean 24 8 8 16) = 0 ∧
    guaranteedValue 24 4 (lawsWithMean 24 8 1 128) = 0 ∧
    guaranteedValue 24 4 (lawsWithMean 24 8 1 129) = 0 := by
  obtain ⟨_,hc,_,hc'⟩ := Ladder.coarse_only
  obtain ⟨_,hf,_,hf'⟩ := Ladder.fine_only (ν := 128) (.inl rfl)
  obtain ⟨_,hg,_,hg'⟩ := Ladder.fine_only (ν := 129) (.inr rfl)
  exact ⟨le_antisymm (value_le_cap hc hc') (value_nonneg _ _ _),
    le_antisymm (value_le_cap hf hf') (value_nonneg _ _ _),
    le_antisymm (value_le_cap hg hg') (value_nonneg _ _ _)⟩


/-- The numerical part of Theorem 2, with upper bounds from three explicit diagrams. -/
theorem example_joint_values :
    jointValue 24 8 1 8 4 128 16 = 3 ∧ jointValue 24 8 1 8 4 129 16 = ((1 / 2 : ℝ) : EReal) ∧
      ∀ ν : ℝ, 388 / 3 ≤ ν → jointValue 24 8 1 8 4 ν 16 = 0 := by
  refine ⟨le_antisymm ?_ example_guarantees.1,le_antisymm ?_ example_guarantees.2,?_⟩
  · obtain ⟨Q,hQ,hf,_,hc⟩ := Three.law
    exact value_le_cap (Q := Q) ⟨hQ,hf⟩ hc
  · obtain ⟨Q,hQ,hf,_,hc⟩ := HalfTick.law
    exact value_le_cap (Q := Q) ⟨hQ,hf⟩ hc
  · intro ν hν
    obtain ⟨Q,hQ,hf,_,hc⟩ := Tail.law ((ν-388/3)/2) (by linarith)
    rw [show 388/3 + 2*((ν-388/3)/2) = ν by ring] at hf
    norm_num at hc
    exact le_antisymm (value_le_cap (Q := Q) ⟨hQ,hf⟩ hc) (value_nonneg _ _ _)

/-- Combines the zero tail of the example with the positivity of the ramp below the cutoff. -/
theorem example_positive_iff (ν : ℝ) (hν : 128 ≤ ν) :
    0 < jointValue 24 8 1 8 4 ν 16 ↔ ν < 388/3 := by
  constructor
  · intro h
    by_contra! h'
    exact (ne_of_gt h) (example_joint_values.2.2 ν h')
  · intro h
    apply positive_joint (n := 3) (k := 1) (p := 8) (h := 1)
      (by decide) (by decide) (by decide) (by decide) (by norm_num)
    · norm_num
      exact hν
    · have he : Ico 1 (8 : ℕ) = {1,2,3,4,5,6,7} := by decide
      rw [cutoff,he]
      norm_num [fold_insert,fold_singleton,max_def]
      linarith

end CoarseMoveCountTradeableVolatilitySynthesis
