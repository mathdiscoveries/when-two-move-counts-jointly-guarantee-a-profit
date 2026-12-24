/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Envelope
public import CoarseMoveCountTradeableVolatilitySynthesis.Feasibility
public import Mathlib.Tactic.FinCases

/-!
# Worked example for the lower bound

With mean sixteen coarse crossings the fine count means in the example are
feasible. The ramp gives three ticks at 128 and half a tick at 129.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


theorem joint_feasible {n p k h : ℕ} {ν μ : ℝ} (hn : 3 ≤ n) (hp : 2 ≤ p)
    (hk : 0 < k) (hkn : k < n) (hh : 1 ≤ h) (hμ : ((min k (n-k) : ℕ) : ℝ) ≤ μ)
    (hν : (p : ℝ) * μ ≤ ν) :
    ∃ Q ∈ lawsWithMean (n*(p*h)) (k*(p*h)) (p*h) μ,
      HasMeanCount (n*(p*h)) h ν Q ∧ Integrable (fun ω => (settleTime (n*(p*h)) ω : ℝ)) Q := by
  let d : Fin 2 → ℕ := fun i => if i = 0 then h else p*h
  let m : Fin 2 → ℝ := fun i => if i = 0 then ν else μ
  have hd : 0 < p*h := Nat.mul_pos (by omega) hh
  have hlt : h < p*h := by nlinarith
  have hgrid : IsGrid (n*(p*h)) (k*(p*h)) d := by
    refine ⟨Nat.mul_pos hk hd,Nat.mul_lt_mul_of_pos_right hkn hd,hh,?_,?_,dvd_mul_left _ _,
      dvd_mul_left _ _,?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact hlt | exact absurd hij (by decide)
    · intro i
      fin_cases i
      exact dvd_mul_left _ _
    · change 3 ≤ n*(p*h)/(p*h)
      rwa [Nat.mul_div_cancel _ hd]
  have hg : ∀ i, 0 ≤ gap (n*(p*h)) (k*(p*h)) d m i := by
    intro i
    fin_cases i
    · have h₀ : (h : ℝ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
      simpa [gap,d,m,mul_div_cancel_right₀ _ h₀] using sub_nonneg.mpr hν
    · simpa [gap,d,m,← Nat.sub_mul,Nat.mul_div_cancel _ hd] using sub_nonneg.mpr hμ
  obtain ⟨Q,hQ,hT⟩ := hgrid.realize hg
  exact ⟨Q,⟨hQ.1,hQ.2 1⟩,hQ.2 0,hT⟩

theorem example_guarantees :
    3 ≤ jointValue 24 8 1 8 4 128 16 ∧
      ((1/2 : ℝ) : EReal) ≤ jointValue 24 8 1 8 4 129 16 := by
  have h := ramp_le_joint (n := 3) (k := 1) (h := 1) (c := 4) (by decide) (by decide)
    (by decide) (by decide) (by norm_num) 8
  have he : Ico 1 (8 : ℕ) = {1,2,3,4,5,6,7} := by decide
  constructor
  · have hl := h 128 16
    rw [ramp,he] at hl
    norm_num [fold_insert,fold_singleton,max_def] at hl ⊢
    exact hl
  · have hl := h 129 16
    rw [ramp,he] at hl
    norm_num [fold_insert,fold_singleton,max_def] at hl ⊢
    exact hl

end CoarseMoveCountTradeableVolatilitySynthesis
