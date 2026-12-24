/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Grid
public import Mathlib.Tactic.FieldSimp

/-!
# Eliminating nonnegative variables

A system of homogeneous inequalities stays finite when a nonnegative multiple
of a fixed column is added to its solution cone. Each lower bound is compared
with each upper bound. Iteration handles a whole family of columns.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


namespace LP
open scoped Classical

variable {X : Type} [AddCommGroup X] [Module ℝ X]

/-- A finite homogeneous half-space description, using the nonnegative sign. -/
def Described (P : X → Prop) : Prop :=
  ∃ S : Finset (X →ₗ[ℝ] ℝ), ∀ y, P y ↔ ∀ l ∈ S, 0 ≤ l y

/-- The Fourier–Motzkin step that removes one flow variable of the program. -/
theorem interval_test {I : Type} (S : Finset I) (a b : I → ℝ) :
    (∃ t : ℝ, 0 ≤ t ∧ ∀ i ∈ S, t * a i ≤ b i) ↔
    (∀ i ∈ S, 0 ≤ a i → 0 ≤ b i) ∧
    ∀ i ∈ S, a i < 0 → ∀ j ∈ S, 0 < a j → 0 ≤ a j * b i - a i * b j := by
  constructor
  · rintro ⟨t,ht,h⟩
    refine ⟨fun i hi ha => (mul_nonneg ht ha).trans (h i hi), ?_⟩
    intro i hi hai j hj haj
    linarith only [mul_le_mul_of_nonneg_left (h i hi) haj.le,
      mul_le_mul_of_nonpos_left (h j hj) hai.le]
  · rintro ⟨h₁,h₂⟩
    let T := S.filter fun i => a i < 0
    by_cases hT : T.Nonempty
    · obtain ⟨i,hi,hmax⟩ := T.exists_max_image (fun i => b i / a i) hT
      obtain ⟨hi,hai⟩ := mem_filter.mp hi
      refine ⟨max 0 (b i / a i), le_max_left _ _, ?_⟩
      intro j hj
      rcases lt_trichotomy (a j) 0 with ha | ha | ha
      · apply (div_le_iff_of_neg ha).mp
        exact (hmax j (mem_filter.mpr ⟨hj,ha⟩)).trans (le_max_right _ _)
      · rw [ha,mul_zero]
        exact h₁ _ hj ha.ge
      · apply (le_div_iff₀ ha).mp
        refine max_le (div_nonneg (h₁ j hj ha.le) ha.le) ?_
        rw [div_le_iff_of_neg hai, div_mul_eq_mul_div, div_le_iff₀ ha]
        linarith only [h₂ i hi hai j hj ha]
    · refine ⟨0,le_rfl,fun i hi => ?_⟩
      rw [zero_mul]
      exact h₁ i hi (not_lt.mp fun hn => hT ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩)

theorem Described.column {P : X → Prop} (hp : Described P) (v : X) :
    Described fun y => ∃ t : ℝ, 0 ≤ t ∧ P (y - t • v) := by
  obtain ⟨S,hS⟩ := hp
  let A := S.filter fun l => 0 ≤ l v
  let B := S.filter fun l => l v < 0
  let C := S.filter fun l => 0 < l v
  let F := fun p : (X →ₗ[ℝ] ℝ) × (X →ₗ[ℝ] ℝ) => p.2 v • p.1 - p.1 v • p.2
  refine ⟨A ∪ (B ×ˢ C).image F,fun y => ?_⟩
  simp only [hS, map_sub, map_smul, smul_eq_mul, sub_nonneg]
  rw [interval_test S (fun l => l v) (fun l => l y)]
  simp only [A,B,C,F,mem_union,mem_image,mem_product,mem_filter,Prod.exists]
  constructor
  · rintro ⟨h₁,h₂⟩ l (⟨hl,hv⟩ | ⟨i,j,⟨⟨hi,hiv⟩,⟨hj,hjv⟩⟩,rfl⟩)
    · exact h₁ l hl hv
    · exact h₂ i hi hiv j hj hjv
  · intro h
    exact ⟨fun l hl hv => h l (.inl ⟨hl,hv⟩),
      fun i hi hiv j hj hjv => h _ (.inr ⟨i,j,⟨⟨hi,hiv⟩,⟨hj,hjv⟩⟩,rfl⟩)⟩

theorem Described.columns {P : X → Prop} (hp : Described P) {I : Type}
    (S : Finset I) (v : I → X) :
    Described fun y => ∃ f : I → ℝ, (∀ i ∈ S, 0 ≤ f i) ∧ P (y - ∑ i ∈ S, f i • v i) := by
  induction S using Finset.induction_on with
  | empty => simpa using hp
  | @insert i S hi ih =>
    have h := ih.column (v i)
    convert h using 1
    funext y
    apply propext
    constructor
    · rintro ⟨f,hf,hP⟩
      rw [sum_insert hi, ← sub_sub] at hP
      exact ⟨f i,hf i (mem_insert_self _ _), f, fun j hj => hf j (mem_insert_of_mem hj),hP⟩
    · rintro ⟨t,ht,f,hf,hP⟩
      refine ⟨Function.update f i t, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · simpa using ht
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
          exact hf j hj
      · rw [sum_insert hi,Function.update_self, ← sub_sub]
        have he : (∑ j ∈ S, Function.update f i t j • v j) = ∑ j ∈ S, f j • v j :=
          sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
        rwa [he]

end LP

end CoarseMoveCountTradeableVolatilitySynthesis

