/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Binary
public import Mathlib.Tactic.FinCases

/-!
# Joint example with a cap of 3 ticks

Each row gives the price, coarse reference, shadow, two destination indices,
their expected transition counts and the terminal mass. States 33 to 48
form the initial round trips at constant shadow 12.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis.Three

open Occupation MeasureTheory
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Exact occupation table for the stopped price law. -/
def row (i : Fin 49) : ℤ × ℤ × ℝ × Fin 49 × Fin 49 × ℝ × ℝ × ℝ :=
  match i.val with
  | 0 => ⟨8, 8, 12, 1, 2, 1/10, 9/10, 0⟩
  | 1 => ⟨7, 8, 3, 3, 1, 1/2, 0, 0⟩
  | 2 => ⟨9, 8, 13, 4, 2, 5/2, 0, 0⟩
  | 3 => ⟨6, 8, 3, 5, 3, 1/2, 0, 0⟩
  | 4 => ⟨10, 8, 13, 6, 4, 5/2, 0, 0⟩
  | 5 => ⟨5, 8, 3, 7, 5, 1/2, 0, 0⟩
  | 6 => ⟨11, 8, 13, 8, 6, 5/2, 0, 0⟩
  | 7 => ⟨4, 8, 3, 9, 7, 1/2, 0, 0⟩
  | 8 => ⟨12, 8, 13, 10, 8, 5/2, 0, 0⟩
  | 9 => ⟨3, 8, 3, 11, 9, 1/2, 0, 0⟩
  | 10 => ⟨13, 8, 13, 12, 10, 5/2, 0, 0⟩
  | 11 => ⟨2, 8, 3, 13, 11, 1/2, 0, 0⟩
  | 12 => ⟨14, 8, 13, 14, 12, 5/2, 0, 0⟩
  | 13 => ⟨1, 8, 3, 15, 13, 1/2, 0, 0⟩
  | 14 => ⟨15, 8, 13, 16, 14, 5/2, 0, 0⟩
  | 15 => ⟨0, 0, 0, 15, 15, 0, 0, 1/2⟩
  | 16 => ⟨16, 16, 13, 17, 18, 2, 1/2, 0⟩
  | 17 => ⟨15, 16, 11, 19, 17, 2, 0, 0⟩
  | 18 => ⟨17, 16, 21, 20, 18, 1/2, 0, 0⟩
  | 19 => ⟨14, 16, 11, 21, 19, 2, 0, 0⟩
  | 20 => ⟨18, 16, 21, 22, 20, 1/2, 0, 0⟩
  | 21 => ⟨13, 16, 11, 23, 21, 2, 0, 0⟩
  | 22 => ⟨19, 16, 21, 24, 22, 1/2, 0, 0⟩
  | 23 => ⟨12, 16, 11, 25, 23, 2, 0, 0⟩
  | 24 => ⟨20, 16, 21, 26, 24, 1/2, 0, 0⟩
  | 25 => ⟨11, 16, 11, 27, 25, 2, 0, 0⟩
  | 26 => ⟨21, 16, 21, 28, 26, 1/2, 0, 0⟩
  | 27 => ⟨10, 16, 11, 29, 27, 2, 0, 0⟩
  | 28 => ⟨22, 16, 21, 30, 28, 1/2, 0, 0⟩
  | 29 => ⟨9, 16, 11, 31, 29, 2, 0, 0⟩
  | 30 => ⟨23, 16, 21, 32, 30, 1/2, 0, 0⟩
  | 31 => ⟨8, 8, 11, 1, 2, 2/5, 8/5, 0⟩
  | 32 => ⟨24, 24, 24, 32, 32, 0, 0, 1/2⟩
  | 33 => ⟨8, 8, 12, 34, 33, 21/4, 0, 0⟩
  | 34 => ⟨9, 8, 12, 35, 34, 21/4, 0, 0⟩
  | 35 => ⟨10, 8, 12, 36, 35, 21/4, 0, 0⟩
  | 36 => ⟨11, 8, 12, 37, 36, 21/4, 0, 0⟩
  | 37 => ⟨12, 8, 12, 38, 37, 21/4, 0, 0⟩
  | 38 => ⟨13, 8, 12, 39, 38, 21/4, 0, 0⟩
  | 39 => ⟨14, 8, 12, 40, 39, 21/4, 0, 0⟩
  | 40 => ⟨15, 8, 12, 41, 40, 21/4, 0, 0⟩
  | 41 => ⟨16, 16, 12, 42, 41, 21/4, 0, 0⟩
  | 42 => ⟨15, 16, 12, 43, 42, 21/4, 0, 0⟩
  | 43 => ⟨14, 16, 12, 44, 43, 21/4, 0, 0⟩
  | 44 => ⟨13, 16, 12, 45, 44, 21/4, 0, 0⟩
  | 45 => ⟨12, 16, 12, 46, 45, 21/4, 0, 0⟩
  | 46 => ⟨11, 16, 12, 47, 46, 21/4, 0, 0⟩
  | 47 => ⟨10, 16, 12, 48, 47, 21/4, 0, 0⟩
  | _ => ⟨9, 16, 12, 33, 0, 17/4, 1, 0⟩

@[local simp] theorem get0 : row 0 = ⟨8, 8, 12, 1, 2, 1/10, 9/10, 0⟩ := rfl
@[local simp] theorem get1 : row 1 = ⟨7, 8, 3, 3, 1, 1/2, 0, 0⟩ := rfl
@[local simp] theorem get2 : row 2 = ⟨9, 8, 13, 4, 2, 5/2, 0, 0⟩ := rfl
@[local simp] theorem get3 : row 3 = ⟨6, 8, 3, 5, 3, 1/2, 0, 0⟩ := rfl
@[local simp] theorem get4 : row 4 = ⟨10, 8, 13, 6, 4, 5/2, 0, 0⟩ := rfl
@[local simp] theorem get5 : row 5 = ⟨5, 8, 3, 7, 5, 1/2, 0, 0⟩ := rfl
@[local simp] theorem get6 : row 6 = ⟨11, 8, 13, 8, 6, 5/2, 0, 0⟩ := rfl
@[local simp] theorem get7 : row 7 = ⟨4, 8, 3, 9, 7, 1/2, 0, 0⟩ := rfl
@[local simp] theorem get8 : row 8 = ⟨12, 8, 13, 10, 8, 5/2, 0, 0⟩ := rfl
@[local simp] theorem get9 : row 9 = ⟨3, 8, 3, 11, 9, 1/2, 0, 0⟩ := rfl
@[local simp] theorem get10 : row 10 = ⟨13, 8, 13, 12, 10, 5/2, 0, 0⟩ := rfl
@[local simp] theorem get11 : row 11 = ⟨2, 8, 3, 13, 11, 1/2, 0, 0⟩ := rfl
@[local simp] theorem get12 : row 12 = ⟨14, 8, 13, 14, 12, 5/2, 0, 0⟩ := rfl
@[local simp] theorem get13 : row 13 = ⟨1, 8, 3, 15, 13, 1/2, 0, 0⟩ := rfl
@[local simp] theorem get14 : row 14 = ⟨15, 8, 13, 16, 14, 5/2, 0, 0⟩ := rfl
@[local simp] theorem get15 : row 15 = ⟨0, 0, 0, 15, 15, 0, 0, 1/2⟩ := rfl
@[local simp] theorem get16 : row 16 = ⟨16, 16, 13, 17, 18, 2, 1/2, 0⟩ := rfl
@[local simp] theorem get17 : row 17 = ⟨15, 16, 11, 19, 17, 2, 0, 0⟩ := rfl
@[local simp] theorem get18 : row 18 = ⟨17, 16, 21, 20, 18, 1/2, 0, 0⟩ := rfl
@[local simp] theorem get19 : row 19 = ⟨14, 16, 11, 21, 19, 2, 0, 0⟩ := rfl
@[local simp] theorem get20 : row 20 = ⟨18, 16, 21, 22, 20, 1/2, 0, 0⟩ := rfl
@[local simp] theorem get21 : row 21 = ⟨13, 16, 11, 23, 21, 2, 0, 0⟩ := rfl
@[local simp] theorem get22 : row 22 = ⟨19, 16, 21, 24, 22, 1/2, 0, 0⟩ := rfl
@[local simp] theorem get23 : row 23 = ⟨12, 16, 11, 25, 23, 2, 0, 0⟩ := rfl
@[local simp] theorem get24 : row 24 = ⟨20, 16, 21, 26, 24, 1/2, 0, 0⟩ := rfl
@[local simp] theorem get25 : row 25 = ⟨11, 16, 11, 27, 25, 2, 0, 0⟩ := rfl
@[local simp] theorem get26 : row 26 = ⟨21, 16, 21, 28, 26, 1/2, 0, 0⟩ := rfl
@[local simp] theorem get27 : row 27 = ⟨10, 16, 11, 29, 27, 2, 0, 0⟩ := rfl
@[local simp] theorem get28 : row 28 = ⟨22, 16, 21, 30, 28, 1/2, 0, 0⟩ := rfl
@[local simp] theorem get29 : row 29 = ⟨9, 16, 11, 31, 29, 2, 0, 0⟩ := rfl
@[local simp] theorem get30 : row 30 = ⟨23, 16, 21, 32, 30, 1/2, 0, 0⟩ := rfl
@[local simp] theorem get31 : row 31 = ⟨8, 8, 11, 1, 2, 2/5, 8/5, 0⟩ := rfl
@[local simp] theorem get32 : row 32 = ⟨24, 24, 24, 32, 32, 0, 0, 1/2⟩ := rfl
@[local simp] theorem get33 : row 33 = ⟨8, 8, 12, 34, 33, 21/4, 0, 0⟩ := rfl
@[local simp] theorem get34 : row 34 = ⟨9, 8, 12, 35, 34, 21/4, 0, 0⟩ := rfl
@[local simp] theorem get35 : row 35 = ⟨10, 8, 12, 36, 35, 21/4, 0, 0⟩ := rfl
@[local simp] theorem get36 : row 36 = ⟨11, 8, 12, 37, 36, 21/4, 0, 0⟩ := rfl
@[local simp] theorem get37 : row 37 = ⟨12, 8, 12, 38, 37, 21/4, 0, 0⟩ := rfl
@[local simp] theorem get38 : row 38 = ⟨13, 8, 12, 39, 38, 21/4, 0, 0⟩ := rfl
@[local simp] theorem get39 : row 39 = ⟨14, 8, 12, 40, 39, 21/4, 0, 0⟩ := rfl
@[local simp] theorem get40 : row 40 = ⟨15, 8, 12, 41, 40, 21/4, 0, 0⟩ := rfl
@[local simp] theorem get41 : row 41 = ⟨16, 16, 12, 42, 41, 21/4, 0, 0⟩ := rfl
@[local simp] theorem get42 : row 42 = ⟨15, 16, 12, 43, 42, 21/4, 0, 0⟩ := rfl
@[local simp] theorem get43 : row 43 = ⟨14, 16, 12, 44, 43, 21/4, 0, 0⟩ := rfl
@[local simp] theorem get44 : row 44 = ⟨13, 16, 12, 45, 44, 21/4, 0, 0⟩ := rfl
@[local simp] theorem get45 : row 45 = ⟨12, 16, 12, 46, 45, 21/4, 0, 0⟩ := rfl
@[local simp] theorem get46 : row 46 = ⟨11, 16, 12, 47, 46, 21/4, 0, 0⟩ := rfl
@[local simp] theorem get47 : row 47 = ⟨10, 16, 12, 48, 47, 21/4, 0, 0⟩ := rfl
@[local simp] theorem get48 : row 48 = ⟨9, 16, 12, 33, 0, 17/4, 1, 0⟩ := rfl

/-- Binary transition diagram read from the table. -/
def D : Diagram (Fin 49) :=
  ⟨33, fun i => (row i).2.2.2.1, fun i => (row i).2.2.2.2.1,
    fun i => (row i).2.2.2.2.2.1, fun i => (row i).2.2.2.2.2.2.1,
    fun i => (row i).2.2.2.2.2.2.2⟩

/-- Observed tick price. -/
def X (i : Fin 49) := (row i).1

/-- Coarse reference. -/
def R (i : Fin 49) := (row i).2.1

/-- Shadow used for the simultaneous cap. -/
def S (i : Fin 49) := (row i).2.2.1

theorem expand (f : Fin 49 → ℝ) : (∑ i, f i) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc]
  rfl

theorem balance (f : Fin 49 → ℝ) : (∑ i, (D).visits i * f i) =
    f (D).start + ∑ i, ((D).down i * f ((D).lo i) + (D).up i * f ((D).hi i)) := by
  rw [expand,expand]
  norm_num [Diagram.visits,D]
  ring

theorem reach : (D).Reach := by
  intro p h33 hlo hhi
  have h34 : p 34 := hlo 33 h33 (by norm_num [D])
  have h35 : p 35 := hlo 34 h34 (by norm_num [D])
  have h36 : p 36 := hlo 35 h35 (by norm_num [D])
  have h37 : p 37 := hlo 36 h36 (by norm_num [D])
  have h38 : p 38 := hlo 37 h37 (by norm_num [D])
  have h39 : p 39 := hlo 38 h38 (by norm_num [D])
  have h40 : p 40 := hlo 39 h39 (by norm_num [D])
  have h41 : p 41 := hlo 40 h40 (by norm_num [D])
  have h42 : p 42 := hlo 41 h41 (by norm_num [D])
  have h43 : p 43 := hlo 42 h42 (by norm_num [D])
  have h44 : p 44 := hlo 43 h43 (by norm_num [D])
  have h45 : p 45 := hlo 44 h44 (by norm_num [D])
  have h46 : p 46 := hlo 45 h45 (by norm_num [D])
  have h47 : p 47 := hlo 46 h46 (by norm_num [D])
  have h48 : p 48 := hlo 47 h47 (by norm_num [D])
  have h0 : p 0 := hhi 48 h48 (by norm_num [D])
  have h1 : p 1 := hlo 0 h0 (by norm_num [D])
  have h2 : p 2 := hhi 0 h0 (by norm_num [D])
  have h3 : p 3 := hlo 1 h1 (by norm_num [D])
  have h4 : p 4 := hlo 2 h2 (by norm_num [D])
  have h5 : p 5 := hlo 3 h3 (by norm_num [D])
  have h6 : p 6 := hlo 4 h4 (by norm_num [D])
  have h7 : p 7 := hlo 5 h5 (by norm_num [D])
  have h8 : p 8 := hlo 6 h6 (by norm_num [D])
  have h9 : p 9 := hlo 7 h7 (by norm_num [D])
  have h10 : p 10 := hlo 8 h8 (by norm_num [D])
  have h11 : p 11 := hlo 9 h9 (by norm_num [D])
  have h12 : p 12 := hlo 10 h10 (by norm_num [D])
  have h13 : p 13 := hlo 11 h11 (by norm_num [D])
  have h14 : p 14 := hlo 12 h12 (by norm_num [D])
  have h15 : p 15 := hlo 13 h13 (by norm_num [D])
  have h16 : p 16 := hlo 14 h14 (by norm_num [D])
  have h17 : p 17 := hlo 16 h16 (by norm_num [D])
  have h18 : p 18 := hhi 16 h16 (by norm_num [D])
  have h19 : p 19 := hlo 17 h17 (by norm_num [D])
  have h20 : p 20 := hlo 18 h18 (by norm_num [D])
  have h21 : p 21 := hlo 19 h19 (by norm_num [D])
  have h22 : p 22 := hlo 20 h20 (by norm_num [D])
  have h23 : p 23 := hlo 21 h21 (by norm_num [D])
  have h24 : p 24 := hlo 22 h22 (by norm_num [D])
  have h25 : p 25 := hlo 23 h23 (by norm_num [D])
  have h26 : p 26 := hlo 24 h24 (by norm_num [D])
  have h27 : p 27 := hlo 25 h25 (by norm_num [D])
  have h28 : p 28 := hlo 26 h26 (by norm_num [D])
  have h29 : p 29 := hlo 27 h27 (by norm_num [D])
  have h30 : p 30 := hlo 28 h28 (by norm_num [D])
  have h31 : p 31 := hlo 29 h29 (by norm_num [D])
  have h32 : p 32 := hlo 30 h30 (by norm_num [D])
  intro i
  fin_cases i <;> assumption

theorem market : (D).Market 24 8 4 (X) (S) := by
  refine ⟨⟨?_,balance,reach⟩,rfl,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [Diagram.visits,D]
  · intro i
    fin_cases i <;> norm_num [S,X]
  · intro i
    fin_cases i <;> norm_num [D,S,X]
  · intro i
    fin_cases i <;> norm_num [D,X]
  · intro i
    fin_cases i <;> norm_num [D,X]

theorem cost : (D).cost (S) = 3 := by
  rw [Diagram.cost,expand]
  norm_num [D,S]

theorem fine : (D).count (X) = 128 := by
  rw [Diagram.count,expand]
  norm_num [D,X]


theorem coarse : (D).count (R) = 16 := by
  rw [Diagram.count,expand]
  norm_num [D,R]

theorem law :
    ∃ Q ∈ lawsWithMean 24 8 8 16, HasMeanCount 24 1 (128) Q ∧
      Integrable (fun ω => (settleTime 24 ω : ℝ)) Q ∧ CapsEveryRule 24 4 Q ((3 : ℝ) : EReal) := by
  have H := market
  refine ⟨H.walk.Q,⟨H.walk.law_ok,?_⟩,?_,H.walk.finite_time,?_⟩
  · rw [← coarse]
    apply H.mean 8 (R) rfl
    · intro i
      fin_cases i <;> norm_num [D,R,X]
    · intro i
      fin_cases i <;> norm_num [D,R,X]
  · rw [← fine]
    exact H.mean 1 (X) rfl (by simp) (by simp)
  · rw [← cost]
    exact H.cap (by decide) (by decide) (by norm_num)

end
end CoarseMoveCountTradeableVolatilitySynthesis.Three
