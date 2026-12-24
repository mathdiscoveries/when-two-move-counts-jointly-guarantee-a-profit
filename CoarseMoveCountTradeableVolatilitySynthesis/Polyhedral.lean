/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Elimination

/-!
# Finite descriptions of optimal costs

The epigraph of a sum of absolute values is obtained by taking both signs
at each summand. After projection the inequalities with positive cost
coefficient give the lower envelope constraints.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


namespace LP
open scoped Classical
variable {X : Type} [AddCommGroup X] [Module ℝ X]

theorem Described.and {P Q : X → Prop} (hp : Described P) (hq : Described Q) :
    Described (fun y => P y ∧ Q y) := by
  obtain ⟨A,hA⟩ := hp
  obtain ⟨B,hB⟩ := hq
  refine ⟨A ∪ B,fun y => ?_⟩
  simp only [hA,hB,forall_mem_union]

theorem Described.all {I : Type} (s : Finset I) {P : I → X → Prop}
    (hp : ∀ i, Described (P i)) : Described (fun y => ∀ i ∈ s, P i y) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert i s _ ih => simpa only [forall_mem_insert] using (hp i).and ih

theorem Described.zero (l : X →ₗ[ℝ] ℝ) : Described fun y => l y = 0 := by
  refine ⟨{l,-l}, fun y => ?_⟩
  simp [le_antisymm_iff, and_comm]

theorem Described.absolute {I : Type} (s : Finset I) (a : I → X →ₗ[ℝ] ℝ) (b : X →ₗ[ℝ] ℝ) :
    Described (fun y => (∑ i ∈ s, |a i y|) ≤ b y) := by
  induction s using Finset.induction_on generalizing b with
  | empty => exact ⟨{b},by simp⟩
  | @insert i s hi ih =>
    convert (ih (b - a i)).and (ih (b + a i)) using 1
    funext y
    apply propext
    rw [sum_insert hi,LinearMap.sub_apply, LinearMap.add_apply,abs_eq_max_neg,← max_add_add_right]
    rw [max_le_iff]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

/-- Extracts the affine lower bounds in a specified direction. Including the zero function covers
the case in which no other form bounds the cost. -/
theorem minimum_forms {P : X → Prop} (hp : Described P) (v : X)
    (hn : ∀ y, P y → ∀ t : ℝ, 0 ≤ t → P (y + t • v)) :
    ∃ (S : Finset (X →ₗ[ℝ] ℝ)) (hs : S.Nonempty), ∀ y,
      (∃ t : ℝ, P (y + t • v)) → (∀ t : ℝ, P (y + t • v) → 0 ≤ t) →
      IsLeast {t : ℝ | P (y + t • v)} (S.sup' hs fun l => l y) := by
  obtain ⟨A,hA⟩ := hp
  let F := fun l : X →ₗ[ℝ] ℝ => (-(l v)⁻¹) • l
  let S := insert (0 : X →ₗ[ℝ] ℝ) ((A.filter fun l => 0 < l v).image F)
  have hs : S.Nonempty := ⟨0,mem_insert_self _ _⟩
  refine ⟨S,hs,?_⟩
  intro y he hz
  obtain ⟨a,ha⟩ := he
  have heq (t : ℝ) : P (y + t • v) ↔ ∀ l ∈ A, 0 ≤ l y + t * l v := by
    simp only [hA,map_add,map_smul,smul_eq_mul]
  have hF (l : X →ₗ[ℝ] ℝ) (t : ℝ) (hl : 0 < l v) :
      F l y ≤ t ↔ 0 ≤ l y + t * l v := by
    change -(l v)⁻¹ * l y ≤ t ↔ _
    rw [neg_mul, ← div_eq_inv_mul, ← neg_div,div_le_iff₀ hl]
    constructor <;> intro h <;> linarith
  constructor
  · apply (heq _).mpr
    intro l hl
    rcases lt_trichotomy (l v) 0 with hv | hv | hv
    · have h := hn _ ha (1 + |l (y + a • v)| / (-l v))
        (add_nonneg zero_le_one (div_nonneg (abs_nonneg _) (by linarith)))
      have h' := (hA _).mp h l hl
      rw [map_add,map_smul,smul_eq_mul,add_mul, div_neg,neg_mul,div_mul_cancel₀ _ hv.ne] at h'
      linarith [le_abs_self (l (y + a • v))]
    · have := (heq a).mp ha l hl
      simpa [hv] using this
    · apply (hF l _ hv).mp
      have hm : F l ∈ S := mem_insert_of_mem (mem_image.mpr ⟨l,mem_filter.mpr ⟨hl,hv⟩,rfl⟩)
      exact le_sup' (fun k : X →ₗ[ℝ] ℝ => k y) hm
  · intro t ht
    apply sup'_le
    intro k hk
    rcases mem_insert.mp hk with rfl | h
    · exact hz t ht
    obtain ⟨l,hl,rfl⟩ := mem_image.mp h
    obtain ⟨hl,hv⟩ := mem_filter.mp hl
    exact (hF l t hv).mpr ((heq t).mp ht l hl)

end LP

end CoarseMoveCountTradeableVolatilitySynthesis

