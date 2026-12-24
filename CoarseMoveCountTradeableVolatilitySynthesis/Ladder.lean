/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Binary
public import Mathlib.Tactic.FinCases

/-!
# A 32-state family for the worked example

States 0 through 24 record the tick price. States 25 through 31 duplicate
prices 9 through 15 with the last coarse reference at 16 instead of 8. The
parameters A and B are the exit masses and R is the expected number of
coarse crossings from 16 back to 8.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


namespace Ladder
open Occupation
noncomputable section

/-- Display the price, forgetting the direction of the middle excursion. -/
def X (i : Fin 32) : ℤ := if i.val ≤ 24 then i.val else (i.val : ℤ) - 16

/-- Coarse reference in the two copies of the middle interval. -/
def coarse (i : Fin 32) : ℤ :=
  if i.val = 0 then 0 else if i.val = 24 then 24 else if i.val < 16 then 8 else 16

/-- A down step from 16 enters the second copy of the middle corridor. -/
def lo (i : Fin 32) : Fin 32 :=
  if i = 16 then 31 else if i = 25 then 8 else i-1

/-- Both copies exit to the common state at 16. -/
def hi (i : Fin 32) : Fin 32 := if i = 31 then 16 else i+1

/-- Expected down steps from a state. -/
def down (A B R : ℝ) (i : Fin 32) : ℝ :=
  if i.val ≤ 8 then i.val * A
  else if i.val < 16 then (16 - (i.val : ℝ)) * (B+R)
  else if i.val = 16 then 8*R
  else if i.val ≤ 24 then (24 - (i.val : ℝ)) * B
  else ((i.val : ℝ)-24)*R

/-- Expected up steps from a state. -/
def up (A B R : ℝ) (i : Fin 32) : ℝ :=
  if i.val = 8 then 8*(B+R) else if i.val = 16 then 8*B else down A B R i

/-- Diagram of the three corridors with separate interior states for each middle direction. -/
def diagram (A B R : ℝ) : Diagram (Fin 32) :=
  ⟨8,lo,hi,down A B R,up A B R,fun i => if i = 0 then A else if i = 24 then B else 0⟩

/-- Piecewise linear shadow, with slopes a, b and e from left to right. -/
def shadow (a b e : ℝ) (i : Fin 32) : ℝ :=
  if X i ≤ 8 then a * X i else if X i ≤ 16 then 8*a + b * ((X i : ℝ)-8)
  else 8*a + 8*b + e * ((X i : ℝ)-16)

variable {A B R : ℝ}

set_option maxRecDepth 4096 in
theorem sum32 (f : Fin 32 → ℝ) : (∑ i, f i) =
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc]
  rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem balance (hab : A+B = 1) (R : ℝ) (f : Fin 32 → ℝ) :
    (∑ i, (diagram A B R).visits i * f i) =
      f (diagram A B R).start + ∑ i, ((diagram A B R).down i * f (lo i) +
        (diagram A B R).up i * f (hi i)) := by
  rw [sum32,sum32]
  norm_num [Diagram.visits,diagram,down,up,lo,hi,Fin.val_add,Fin.val_sub]
  linear_combination f 8 * hab

set_option maxHeartbeats 1500000 in
theorem valid (ha : 0 < A) (hb : 0 < B) (hr : 0 < R) (hab : A+B = 1) :
    (diagram A B R).Valid := by
  refine ⟨?_,balance hab R,?_⟩
  · intro i
    fin_cases i <;> norm_num [Diagram.visits,diagram,up,down] <;>
      repeat' first | constructor | positivity
  intro p h8 hd hu
  have h7 : p 7 := hd 8 h8 (by norm_num [diagram,down]; positivity)
  have h6 : p 6 := hd 7 h7 (by norm_num [diagram,down]; positivity)
  have h5 : p 5 := hd 6 h6 (by norm_num [diagram,down]; positivity)
  have h4 : p 4 := hd 5 h5 (by norm_num [diagram,down]; positivity)
  have h3 : p 3 := hd 4 h4 (by norm_num [diagram,down]; positivity)
  have h2 : p 2 := hd 3 h3 (by norm_num [diagram,down]; positivity)
  have h1 : p 1 := hd 2 h2 (by norm_num [diagram,down]; positivity)
  have h0 : p 0 := hd 1 h1 (by norm_num [diagram,down]; positivity)
  have h9 : p 9 := hu 8 h8 (by norm_num [diagram,up,down]; positivity)
  have h10 : p 10 := hu 9 h9 (by norm_num [diagram,up,down]; positivity)
  have h11 : p 11 := hu 10 h10 (by norm_num [diagram,up,down]; positivity)
  have h12 : p 12 := hu 11 h11 (by norm_num [diagram,up,down]; positivity)
  have h13 : p 13 := hu 12 h12 (by norm_num [diagram,up,down]; positivity)
  have h14 : p 14 := hu 13 h13 (by norm_num [diagram,up,down]; positivity)
  have h15 : p 15 := hu 14 h14 (by norm_num [diagram,up,down]; positivity)
  have h16 : p 16 := hu 15 h15 (by norm_num [diagram,up,down]; positivity)
  have h17 : p 17 := hu 16 h16 (by norm_num [diagram,up,down]; positivity)
  have h18 : p 18 := hu 17 h17 (by norm_num [diagram,up,down]; positivity)
  have h19 : p 19 := hu 18 h18 (by norm_num [diagram,up,down]; positivity)
  have h20 : p 20 := hu 19 h19 (by norm_num [diagram,up,down]; positivity)
  have h21 : p 21 := hu 20 h20 (by norm_num [diagram,up,down]; positivity)
  have h22 : p 22 := hu 21 h21 (by norm_num [diagram,up,down]; positivity)
  have h23 : p 23 := hu 22 h22 (by norm_num [diagram,up,down]; positivity)
  have h24 : p 24 := hu 23 h23 (by norm_num [diagram,up,down]; positivity)
  have h31 : p 31 := hd 16 h16 (by norm_num [diagram,down]; positivity)
  have h30 : p 30 := hd 31 h31 (by norm_num [diagram,down]; positivity)
  have h29 : p 29 := hd 30 h30 (by norm_num [diagram,down]; positivity)
  have h28 : p 28 := hd 29 h29 (by norm_num [diagram,down]; positivity)
  have h27 : p 27 := hd 28 h28 (by norm_num [diagram,down]; positivity)
  have h26 : p 26 := hd 27 h27 (by norm_num [diagram,down]; positivity)
  have h25 : p 25 := hd 26 h26 (by norm_num [diagram,down]; positivity)
  intro i
  fin_cases i <;> assumption

set_option maxHeartbeats 2000000 in
theorem market {a b e : ℝ} (ha : 0 < A) (hb : 0 < B) (hr : 0 < R) (hab : A+B = 1)
    (he : a+b+e = 3) (h₁ : |a-1| ≤ 1/2) (h₂ : |e-1| ≤ 1/2) :
    (diagram A B R).Market 24 8 4 X (shadow a b e) := by
  obtain ⟨h₃,h₄⟩ := abs_le.mp h₁
  obtain ⟨h₅,h₆⟩ := abs_le.mp h₂
  refine ⟨valid ha hb hr hab,rfl,?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [shadow,X,abs_le] <;> constructor <;> linarith
  · intro i
    fin_cases i <;> norm_num [diagram,shadow,X]; intro _; linarith
  · intro i
    fin_cases i <;> norm_num [diagram,down,lo,X,Fin.val_sub]
  · intro i
    fin_cases i <;> norm_num [diagram,up,down,hi,X,Fin.val_add]

set_option maxHeartbeats 2000000 in
theorem fair {a b e : ℝ} (h₁ : A*a = (B+R)*b) (h₂ : R*b = B*e) :
    (diagram A B R).cost (shadow a b e) = 0 := by
  apply sum_eq_zero
  intro i _
  rw [abs_eq_zero]
  fin_cases i <;> norm_num [diagram,lo,hi,up,down,shadow,X,Fin.val_add,Fin.val_sub] <;>
    first | ring1 | nlinarith only [h₁,h₂]

set_option maxHeartbeats 1000000 in
theorem fine_total (A B R : ℝ) :
    (diagram A B R).count X = 64*A + 128*(B+R) := by
  rw [Diagram.count,sum32]
  norm_num [diagram,down,up,lo,hi,X,Fin.val_add,Fin.val_sub]
  ring

set_option maxHeartbeats 1000000 in
theorem coarse_total (A B R : ℝ) :
    (diagram A B R).count coarse = A + 2*B + 2*R := by
  rw [Diagram.count,sum32]
  norm_num [diagram,down,up,lo,hi,coarse,Fin.val_add,Fin.val_sub]
  ring

end
end Ladder

end CoarseMoveCountTradeableVolatilitySynthesis

