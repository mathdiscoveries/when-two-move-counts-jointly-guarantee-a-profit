/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Binary
public import Mathlib.Tactic.FinCases

/-!
# Joint example with a cap of 0 ticks

Each row gives the price, coarse reference, shadow, two destination indices,
their expected transition counts and the terminal mass. States 38 to 53
form the initial round trips at constant shadow 12.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis.Tail

open Occupation MeasureTheory
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Exact occupation table for the stopped price law. -/
def row (w : ℝ) (i : Fin 54) : ℤ × ℤ × ℝ × Fin 54 × Fin 54 × ℝ × ℝ × ℝ :=
  match i.val with
  | 0 => ⟨8, 8, 12, 1, 2, 7/60, 21/20, 0⟩
  | 1 => ⟨7, 8, 3, 3, 0, 3/5, 1/15, 0⟩
  | 2 => ⟨9, 8, 13, 4, 2, 13/4, 0, 0⟩
  | 3 => ⟨6, 8, 2, 5, 6, 11/20, 11/180, 0⟩
  | 4 => ⟨10, 8, 13, 7, 4, 13/4, 0, 0⟩
  | 5 => ⟨5, 8, 1, 8, 9, 1/2, 1/18, 0⟩
  | 6 => ⟨7, 8, 11, 3, 0, 1/90, 1/10, 0⟩
  | 7 => ⟨11, 8, 13, 10, 7, 13/4, 0, 0⟩
  | 8 => ⟨4, 8, 0, 11, 8, 1/2, 0, 0⟩
  | 9 => ⟨6, 8, 10, 5, 6, 1/180, 1/20, 0⟩
  | 10 => ⟨12, 8, 13, 12, 10, 13/4, 0, 0⟩
  | 11 => ⟨3, 8, 0, 13, 11, 1/2, 0, 0⟩
  | 12 => ⟨13, 8, 13, 14, 12, 13/4, 0, 0⟩
  | 13 => ⟨2, 8, 0, 15, 13, 1/2, 0, 0⟩
  | 14 => ⟨14, 8, 13, 16, 14, 13/4, 0, 0⟩
  | 15 => ⟨1, 8, 0, 17, 15, 1/2, 0, 0⟩
  | 16 => ⟨15, 8, 13, 18, 16, 13/4, 0, 0⟩
  | 17 => ⟨0, 0, 0, 17, 17, 0, 0, 1/2⟩
  | 18 => ⟨16, 16, 13, 19, 20, 13/5, 13/20, 0⟩
  | 19 => ⟨15, 16, 11, 21, 19, 11/4, 0, 0⟩
  | 20 => ⟨17, 16, 21, 22, 23, 3/5, 1/15, 0⟩
  | 21 => ⟨14, 16, 11, 24, 21, 11/4, 0, 0⟩
  | 22 => ⟨18, 16, 22, 25, 26, 11/20, 11/180, 0⟩
  | 23 => ⟨16, 16, 12, 19, 20, 3/20, 1/60, 0⟩
  | 24 => ⟨13, 16, 11, 27, 24, 11/4, 0, 0⟩
  | 25 => ⟨19, 16, 23, 28, 29, 1/2, 1/18, 0⟩
  | 26 => ⟨17, 16, 13, 22, 23, 1/90, 1/10, 0⟩
  | 27 => ⟨12, 16, 11, 30, 27, 11/4, 0, 0⟩
  | 28 => ⟨20, 16, 24, 31, 28, 1/2, 0, 0⟩
  | 29 => ⟨18, 16, 14, 25, 26, 1/180, 1/20, 0⟩
  | 30 => ⟨11, 16, 11, 32, 30, 11/4, 0, 0⟩
  | 31 => ⟨21, 16, 24, 33, 31, 1/2, 0, 0⟩
  | 32 => ⟨10, 16, 11, 34, 32, 11/4, 0, 0⟩
  | 33 => ⟨22, 16, 24, 35, 33, 1/2, 0, 0⟩
  | 34 => ⟨9, 16, 11, 36, 34, 11/4, 0, 0⟩
  | 35 => ⟨23, 16, 24, 37, 35, 1/2, 0, 0⟩
  | 36 => ⟨8, 8, 11, 1, 2, 11/20, 11/5, 0⟩
  | 37 => ⟨24, 24, 24, 37, 37, 0, 0, 1/2⟩
  | 38 => ⟨8, 8, 12, 39, 38, 9/2 + w, 0, 0⟩
  | 39 => ⟨9, 8, 12, 40, 38, 9/2, w, 0⟩
  | 40 => ⟨10, 8, 12, 41, 40, 9/2, 0, 0⟩
  | 41 => ⟨11, 8, 12, 42, 41, 9/2, 0, 0⟩
  | 42 => ⟨12, 8, 12, 43, 42, 9/2, 0, 0⟩
  | 43 => ⟨13, 8, 12, 44, 43, 9/2, 0, 0⟩
  | 44 => ⟨14, 8, 12, 45, 44, 9/2, 0, 0⟩
  | 45 => ⟨15, 8, 12, 46, 45, 9/2, 0, 0⟩
  | 46 => ⟨16, 16, 12, 47, 46, 9/2, 0, 0⟩
  | 47 => ⟨15, 16, 12, 48, 47, 9/2, 0, 0⟩
  | 48 => ⟨14, 16, 12, 49, 48, 9/2, 0, 0⟩
  | 49 => ⟨13, 16, 12, 50, 49, 9/2, 0, 0⟩
  | 50 => ⟨12, 16, 12, 51, 50, 9/2, 0, 0⟩
  | 51 => ⟨11, 16, 12, 52, 51, 9/2, 0, 0⟩
  | 52 => ⟨10, 16, 12, 53, 52, 9/2, 0, 0⟩
  | _ => ⟨9, 16, 12, 38, 0, 7/2, 1, 0⟩

@[local simp] theorem get0 (w : ℝ) : row w 0 = ⟨8, 8, 12, 1, 2, 7/60, 21/20, 0⟩ := rfl
@[local simp] theorem get1 (w : ℝ) : row w 1 = ⟨7, 8, 3, 3, 0, 3/5, 1/15, 0⟩ := rfl
@[local simp] theorem get2 (w : ℝ) : row w 2 = ⟨9, 8, 13, 4, 2, 13/4, 0, 0⟩ := rfl
@[local simp] theorem get3 (w : ℝ) : row w 3 = ⟨6, 8, 2, 5, 6, 11/20, 11/180, 0⟩ := rfl
@[local simp] theorem get4 (w : ℝ) : row w 4 = ⟨10, 8, 13, 7, 4, 13/4, 0, 0⟩ := rfl
@[local simp] theorem get5 (w : ℝ) : row w 5 = ⟨5, 8, 1, 8, 9, 1/2, 1/18, 0⟩ := rfl
@[local simp] theorem get6 (w : ℝ) : row w 6 = ⟨7, 8, 11, 3, 0, 1/90, 1/10, 0⟩ := rfl
@[local simp] theorem get7 (w : ℝ) : row w 7 = ⟨11, 8, 13, 10, 7, 13/4, 0, 0⟩ := rfl
@[local simp] theorem get8 (w : ℝ) : row w 8 = ⟨4, 8, 0, 11, 8, 1/2, 0, 0⟩ := rfl
@[local simp] theorem get9 (w : ℝ) : row w 9 = ⟨6, 8, 10, 5, 6, 1/180, 1/20, 0⟩ := rfl
@[local simp] theorem get10 (w : ℝ) : row w 10 = ⟨12, 8, 13, 12, 10, 13/4, 0, 0⟩ := rfl
@[local simp] theorem get11 (w : ℝ) : row w 11 = ⟨3, 8, 0, 13, 11, 1/2, 0, 0⟩ := rfl
@[local simp] theorem get12 (w : ℝ) : row w 12 = ⟨13, 8, 13, 14, 12, 13/4, 0, 0⟩ := rfl
@[local simp] theorem get13 (w : ℝ) : row w 13 = ⟨2, 8, 0, 15, 13, 1/2, 0, 0⟩ := rfl
@[local simp] theorem get14 (w : ℝ) : row w 14 = ⟨14, 8, 13, 16, 14, 13/4, 0, 0⟩ := rfl
@[local simp] theorem get15 (w : ℝ) : row w 15 = ⟨1, 8, 0, 17, 15, 1/2, 0, 0⟩ := rfl
@[local simp] theorem get16 (w : ℝ) : row w 16 = ⟨15, 8, 13, 18, 16, 13/4, 0, 0⟩ := rfl
@[local simp] theorem get17 (w : ℝ) : row w 17 = ⟨0, 0, 0, 17, 17, 0, 0, 1/2⟩ := rfl
@[local simp] theorem get18 (w : ℝ) : row w 18 = ⟨16, 16, 13, 19, 20, 13/5, 13/20, 0⟩ := rfl
@[local simp] theorem get19 (w : ℝ) : row w 19 = ⟨15, 16, 11, 21, 19, 11/4, 0, 0⟩ := rfl
@[local simp] theorem get20 (w : ℝ) : row w 20 = ⟨17, 16, 21, 22, 23, 3/5, 1/15, 0⟩ := rfl
@[local simp] theorem get21 (w : ℝ) : row w 21 = ⟨14, 16, 11, 24, 21, 11/4, 0, 0⟩ := rfl
@[local simp] theorem get22 (w : ℝ) : row w 22 = ⟨18, 16, 22, 25, 26, 11/20, 11/180, 0⟩ := rfl
@[local simp] theorem get23 (w : ℝ) : row w 23 = ⟨16, 16, 12, 19, 20, 3/20, 1/60, 0⟩ := rfl
@[local simp] theorem get24 (w : ℝ) : row w 24 = ⟨13, 16, 11, 27, 24, 11/4, 0, 0⟩ := rfl
@[local simp] theorem get25 (w : ℝ) : row w 25 = ⟨19, 16, 23, 28, 29, 1/2, 1/18, 0⟩ := rfl
@[local simp] theorem get26 (w : ℝ) : row w 26 = ⟨17, 16, 13, 22, 23, 1/90, 1/10, 0⟩ := rfl
@[local simp] theorem get27 (w : ℝ) : row w 27 = ⟨12, 16, 11, 30, 27, 11/4, 0, 0⟩ := rfl
@[local simp] theorem get28 (w : ℝ) : row w 28 = ⟨20, 16, 24, 31, 28, 1/2, 0, 0⟩ := rfl
@[local simp] theorem get29 (w : ℝ) : row w 29 = ⟨18, 16, 14, 25, 26, 1/180, 1/20, 0⟩ := rfl
@[local simp] theorem get30 (w : ℝ) : row w 30 = ⟨11, 16, 11, 32, 30, 11/4, 0, 0⟩ := rfl
@[local simp] theorem get31 (w : ℝ) : row w 31 = ⟨21, 16, 24, 33, 31, 1/2, 0, 0⟩ := rfl
@[local simp] theorem get32 (w : ℝ) : row w 32 = ⟨10, 16, 11, 34, 32, 11/4, 0, 0⟩ := rfl
@[local simp] theorem get33 (w : ℝ) : row w 33 = ⟨22, 16, 24, 35, 33, 1/2, 0, 0⟩ := rfl
@[local simp] theorem get34 (w : ℝ) : row w 34 = ⟨9, 16, 11, 36, 34, 11/4, 0, 0⟩ := rfl
@[local simp] theorem get35 (w : ℝ) : row w 35 = ⟨23, 16, 24, 37, 35, 1/2, 0, 0⟩ := rfl
@[local simp] theorem get36 (w : ℝ) : row w 36 = ⟨8, 8, 11, 1, 2, 11/20, 11/5, 0⟩ := rfl
@[local simp] theorem get37 (w : ℝ) : row w 37 = ⟨24, 24, 24, 37, 37, 0, 0, 1/2⟩ := rfl
@[local simp] theorem get38 (w : ℝ) : row w 38 = ⟨8, 8, 12, 39, 38, 9/2 + w, 0, 0⟩ := rfl
@[local simp] theorem get39 (w : ℝ) : row w 39 = ⟨9, 8, 12, 40, 38, 9/2, w, 0⟩ := rfl
@[local simp] theorem get40 (w : ℝ) : row w 40 = ⟨10, 8, 12, 41, 40, 9/2, 0, 0⟩ := rfl
@[local simp] theorem get41 (w : ℝ) : row w 41 = ⟨11, 8, 12, 42, 41, 9/2, 0, 0⟩ := rfl
@[local simp] theorem get42 (w : ℝ) : row w 42 = ⟨12, 8, 12, 43, 42, 9/2, 0, 0⟩ := rfl
@[local simp] theorem get43 (w : ℝ) : row w 43 = ⟨13, 8, 12, 44, 43, 9/2, 0, 0⟩ := rfl
@[local simp] theorem get44 (w : ℝ) : row w 44 = ⟨14, 8, 12, 45, 44, 9/2, 0, 0⟩ := rfl
@[local simp] theorem get45 (w : ℝ) : row w 45 = ⟨15, 8, 12, 46, 45, 9/2, 0, 0⟩ := rfl
@[local simp] theorem get46 (w : ℝ) : row w 46 = ⟨16, 16, 12, 47, 46, 9/2, 0, 0⟩ := rfl
@[local simp] theorem get47 (w : ℝ) : row w 47 = ⟨15, 16, 12, 48, 47, 9/2, 0, 0⟩ := rfl
@[local simp] theorem get48 (w : ℝ) : row w 48 = ⟨14, 16, 12, 49, 48, 9/2, 0, 0⟩ := rfl
@[local simp] theorem get49 (w : ℝ) : row w 49 = ⟨13, 16, 12, 50, 49, 9/2, 0, 0⟩ := rfl
@[local simp] theorem get50 (w : ℝ) : row w 50 = ⟨12, 16, 12, 51, 50, 9/2, 0, 0⟩ := rfl
@[local simp] theorem get51 (w : ℝ) : row w 51 = ⟨11, 16, 12, 52, 51, 9/2, 0, 0⟩ := rfl
@[local simp] theorem get52 (w : ℝ) : row w 52 = ⟨10, 16, 12, 53, 52, 9/2, 0, 0⟩ := rfl
@[local simp] theorem get53 (w : ℝ) : row w 53 = ⟨9, 16, 12, 38, 0, 7/2, 1, 0⟩ := rfl

/-- Binary transition diagram read from the table. -/
def D (w : ℝ) : Diagram (Fin 54) :=
  ⟨38, fun i => (row w i).2.2.2.1, fun i => (row w i).2.2.2.2.1,
    fun i => (row w i).2.2.2.2.2.1, fun i => (row w i).2.2.2.2.2.2.1,
    fun i => (row w i).2.2.2.2.2.2.2⟩

/-- Observed tick price. -/
def X (w : ℝ) (i : Fin 54) := (row w i).1

/-- Coarse reference. -/
def R (w : ℝ) (i : Fin 54) := (row w i).2.1

/-- Shadow used for the simultaneous cap. -/
def S (w : ℝ) (i : Fin 54) := (row w i).2.2.1

theorem expand (f : Fin 54 → ℝ) : (∑ i, f i) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc]
  rfl

theorem balance (w : ℝ) (f : Fin 54 → ℝ) : (∑ i, (D w).visits i * f i) =
    f (D w).start + ∑ i, ((D w).down i * f ((D w).lo i) + (D w).up i * f ((D w).hi i)) := by
  rw [expand,expand]
  norm_num [Diagram.visits,D]
  ring

theorem reach (w : ℝ) (hw : 0 ≤ w) : (D w).Reach := by
  intro p h38 hlo hhi
  have h39 : p 39 := hlo 38 h38 (by norm_num [D]; positivity)
  have h40 : p 40 := hlo 39 h39 (by norm_num [D])
  have h41 : p 41 := hlo 40 h40 (by norm_num [D])
  have h42 : p 42 := hlo 41 h41 (by norm_num [D])
  have h43 : p 43 := hlo 42 h42 (by norm_num [D])
  have h44 : p 44 := hlo 43 h43 (by norm_num [D])
  have h45 : p 45 := hlo 44 h44 (by norm_num [D])
  have h46 : p 46 := hlo 45 h45 (by norm_num [D])
  have h47 : p 47 := hlo 46 h46 (by norm_num [D])
  have h48 : p 48 := hlo 47 h47 (by norm_num [D])
  have h49 : p 49 := hlo 48 h48 (by norm_num [D])
  have h50 : p 50 := hlo 49 h49 (by norm_num [D])
  have h51 : p 51 := hlo 50 h50 (by norm_num [D])
  have h52 : p 52 := hlo 51 h51 (by norm_num [D])
  have h53 : p 53 := hlo 52 h52 (by norm_num [D])
  have h0 : p 0 := hhi 53 h53 (by norm_num [D])
  have h1 : p 1 := hlo 0 h0 (by norm_num [D])
  have h2 : p 2 := hhi 0 h0 (by norm_num [D])
  have h3 : p 3 := hlo 1 h1 (by norm_num [D])
  have h4 : p 4 := hlo 2 h2 (by norm_num [D])
  have h5 : p 5 := hlo 3 h3 (by norm_num [D])
  have h6 : p 6 := hhi 3 h3 (by norm_num [D])
  have h7 : p 7 := hlo 4 h4 (by norm_num [D])
  have h8 : p 8 := hlo 5 h5 (by norm_num [D])
  have h9 : p 9 := hhi 5 h5 (by norm_num [D])
  have h10 : p 10 := hlo 7 h7 (by norm_num [D])
  have h11 : p 11 := hlo 8 h8 (by norm_num [D])
  have h12 : p 12 := hlo 10 h10 (by norm_num [D])
  have h13 : p 13 := hlo 11 h11 (by norm_num [D])
  have h14 : p 14 := hlo 12 h12 (by norm_num [D])
  have h15 : p 15 := hlo 13 h13 (by norm_num [D])
  have h16 : p 16 := hlo 14 h14 (by norm_num [D])
  have h17 : p 17 := hlo 15 h15 (by norm_num [D])
  have h18 : p 18 := hlo 16 h16 (by norm_num [D])
  have h19 : p 19 := hlo 18 h18 (by norm_num [D])
  have h20 : p 20 := hhi 18 h18 (by norm_num [D])
  have h21 : p 21 := hlo 19 h19 (by norm_num [D])
  have h22 : p 22 := hlo 20 h20 (by norm_num [D])
  have h23 : p 23 := hhi 20 h20 (by norm_num [D])
  have h24 : p 24 := hlo 21 h21 (by norm_num [D])
  have h25 : p 25 := hlo 22 h22 (by norm_num [D])
  have h26 : p 26 := hhi 22 h22 (by norm_num [D])
  have h27 : p 27 := hlo 24 h24 (by norm_num [D])
  have h28 : p 28 := hlo 25 h25 (by norm_num [D])
  have h29 : p 29 := hhi 25 h25 (by norm_num [D])
  have h30 : p 30 := hlo 27 h27 (by norm_num [D])
  have h31 : p 31 := hlo 28 h28 (by norm_num [D])
  have h32 : p 32 := hlo 30 h30 (by norm_num [D])
  have h33 : p 33 := hlo 31 h31 (by norm_num [D])
  have h34 : p 34 := hlo 32 h32 (by norm_num [D])
  have h35 : p 35 := hlo 33 h33 (by norm_num [D])
  have h36 : p 36 := hlo 34 h34 (by norm_num [D])
  have h37 : p 37 := hlo 35 h35 (by norm_num [D])
  intro i
  fin_cases i <;> assumption

theorem market (w : ℝ) (hw : 0 ≤ w) : (D w).Market 24 8 4 (X w) (S w) := by
  refine ⟨⟨?_,balance w,reach w hw⟩,rfl,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [Diagram.visits,D] <;> (repeat' first | constructor | positivity)
  · intro i
    fin_cases i <;> norm_num [S,X]
  · intro i
    fin_cases i <;> norm_num [D,S,X]
  · intro i
    fin_cases i <;> norm_num [D,X]
  · intro i
    fin_cases i <;> norm_num [D,X]

theorem cost (w : ℝ) : (D w).cost (S w) = 0 := by
  rw [Diagram.cost,expand]
  norm_num [D,S]

theorem fine (w : ℝ) : (D w).count (X w) = 388/3 + 2*w := by
  rw [Diagram.count,expand]
  norm_num [D,X]
  ring

theorem coarse (w : ℝ) : (D w).count (R w) = 16 := by
  rw [Diagram.count,expand]
  norm_num [D,R]

theorem law (w : ℝ) (hw : 0 ≤ w) :
    ∃ Q ∈ lawsWithMean 24 8 8 16, HasMeanCount 24 1 (388/3 + 2*w) Q ∧
      Integrable (fun ω => (settleTime 24 ω : ℝ)) Q ∧ CapsEveryRule 24 4 Q ((0 : ℝ) : EReal) := by
  have H := market w hw
  refine ⟨H.walk.Q,⟨H.walk.law_ok,?_⟩,?_,H.walk.finite_time,?_⟩
  · rw [← coarse w]
    apply H.mean 8 (R w) rfl
    · intro i
      fin_cases i <;> norm_num [D,R,X]
    · intro i
      fin_cases i <;> norm_num [D,R,X]
  · rw [← fine w]
    exact H.mean 1 (X w) rfl (by simp) (by simp)
  · rw [← cost w]
    exact H.cap (by decide) (by decide) (by norm_num)

end
end CoarseMoveCountTradeableVolatilitySynthesis.Tail
