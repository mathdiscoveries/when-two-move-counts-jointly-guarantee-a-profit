/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Compact strategies against a convex family of laws

For a finite list of laws we separate the open set of strictly achievable
payoffs from the origin. The separating functional gives nonnegative
weights, hence a single mixed law. Compactness then treats all laws.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open Finset


namespace Game

variable {X Y I : Type} [Nonempty X] (p : X → Y → ℝ)

/-- A trader can dominate a mixture, while a mixture of laws acts linearly. -/
structure Mixtures : Prop where
  trader : ∀ x z : X, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
    ∃ u, ∀ y, a*p x y + b*p z y ≤ p u y
  law : ∀ y z : Y, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
    ∃ v, ∀ x, p x v = a*p x y + b*p x z

variable {p}

omit [Nonempty X] in
theorem Mixtures.combine (h : Mixtures p) (g : I → Y) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (s : Finset I) (hs : 0 < ∑ i ∈ s, w i) :
    ∃ y, ∀ x, (∑ i ∈ s, w i) * p x y = ∑ i ∈ s, w i * p x (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    rw [sum_insert hi] at hs
    simp only [sum_insert hi]
    rcases (sum_nonneg (s := s) fun j _ => hw j).eq_or_lt with he | he
    · refine ⟨g i,fun x => ?_⟩
      have hz := (sum_eq_zero_iff_of_nonneg (fun j _ => hw j)).mp he.symm
      rw [← he, add_zero,sum_eq_zero (s := s) (fun j hj => by rw [hz j hj,zero_mul]), add_zero]
    obtain ⟨y,hy⟩ := ih he
    let t := w i + ∑ j ∈ s, w j
    obtain ⟨v,hv⟩ := h.law (g i) y (w i/t) ((∑ j ∈ s, w j)/t)
      (div_nonneg (hw _) hs.le) (div_nonneg he.le hs.le) (by rw [← add_div,div_self hs.ne'])
    refine ⟨v,fun x => ?_⟩
    rw [hv,← hy x,mul_add,← mul_assoc,← mul_assoc t, mul_div_cancel₀ _ hs.ne',
      mul_div_cancel₀ _ hs.ne']

theorem finite [Fintype I] (h : Mixtures p) (win : ∀ y, ∃ x, 0 < p x y) (g : I → Y) :
    ∃ x, ∀ i, 0 < p x (g i) := by
  classical
  let A : Set (I → ℝ) := {v | ∃ x, ∀ i, v i < p x (g i)}
  have ha : Convex ℝ A := by
    rintro v ⟨x,hx⟩ u ⟨z,hz⟩ a b ha hb hab
    obtain ⟨k,hk⟩ := h.trader x z a b ha hb hab
    refine ⟨k,fun i => lt_of_lt_of_le ?_ (hk (g i))⟩
    change a*v i + b*u i < _
    rcases ha.eq_or_lt with rfl | ha
    · simpa [show b = 1 by linarith] using hz i
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx i) ha)
      (mul_le_mul_of_nonneg_left (hz i).le hb)
  have ho : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    rintro v ⟨x,hx⟩
    refine ⟨⋂ i, {u : I → ℝ | u i < p x (g i)},fun u hu => ⟨x,Set.mem_iInter.mp hu⟩,
      isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const,
      Set.mem_iInter.mpr hx⟩
  by_contra hn
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point ha ho (x := 0) hn
  let y := Classical.arbitrary X
  let z := fun i => p y (g i) - 1
  have hz : f z < 0 := by simpa using hf z ⟨y,fun i => sub_lt_self _ one_pos⟩


  have hle (x : X) (u : I → ℝ) (hu : ∀ i, u i ≤ p x (g i)) : f u ≤ 0 := by
    by_contra! hh
    let ε := f u / (|f 1|+1)
    have hε : 0 < ε := by unfold ε; positivity
    have he := hf (u - ε • 1) ⟨x,fun i => by
      simpa using (sub_lt_self (u i) hε).trans_le (hu i)⟩
    rw [map_sub,map_smul,smul_eq_mul,map_zero] at he
    have heq : ε * (|f 1|+1) = f u := div_mul_cancel₀ _ (by positivity)
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (f 1)) hε.le]
  let e := fun i => (Pi.single i 1 : I → ℝ)
  let w := fun i => f (e i)
  have hw (i) : 0 ≤ w i := by
    by_contra! hneg
    let a := f z / w i
    have hp := div_pos_of_neg_of_neg hz hneg
    have he : f (z - a • e i) < f 0 := by
      apply hf
      refine ⟨y,fun j => ?_⟩
      have he' : 0 ≤ e i j := by simp [e,Pi.single_apply]; split <;> norm_num
      exact lt_of_le_of_lt (sub_le_self _ (mul_nonneg hp.le he')) (sub_lt_self _ one_pos)
    rw [map_sub,map_smul,smul_eq_mul,map_zero] at he
    change f z - (f z / w i) * w i < 0 at he
    rw [div_mul_cancel₀ _ hneg.ne,sub_self] at he
    exact lt_irrefl _ he
  have form (v : I → ℝ) : f v = ∑ i, w i * v i := by
    have hv : (∑ i, v i • e i) = v := by
      ext j
      simp [Finset.sum_apply,e,Pi.single_apply]
    conv_lhs => rw [← hv,map_sum]
    simp [w,mul_comm]
  have hs : 0 < ∑ i, w i := by
    rcases (sum_nonneg (s := univ) fun j _ => hw j).eq_or_lt with he | he
    · have hw' := (sum_eq_zero_iff_of_nonneg (fun j _ => hw j)).mp he.symm
      rw [form] at hz
      simp [fun i => hw' i (mem_univ _)] at hz
    exact he
  obtain ⟨v,hv⟩ := h.combine g w hw univ hs
  obtain ⟨x,hx⟩ := win v
  have hb := hle x (fun i => p x (g i)) (fun _ => le_rfl)
  rw [form,← hv] at hb
  exact (not_lt.mpr hb) (mul_pos hs hx)

theorem simultaneous [TopologicalSpace X] [CompactSpace X] (h : Mixtures p)
    (hp : ∀ y, Continuous fun x => p x y) (win : ∀ y, ∃ x, 0 < p x y) :
    ∃ x, ∀ y, 0 ≤ p x y := by
  let S := fun y => {x | 0 ≤ p x y}
  have hS (y) : IsClosed (S y) := isClosed_le continuous_const (hp y)
  have hu (s : Finset Y) : (Set.univ ∩ ⋂ y ∈ s, S y).Nonempty := by
    obtain ⟨x,hx⟩ := finite h win (fun i : s => i.val)
    exact ⟨x,Set.mem_univ _, Set.mem_iInter₂.mpr fun y hy => (hx ⟨y,hy⟩).le⟩
  obtain ⟨x,_,hx⟩ := isCompact_univ.inter_iInter_nonempty S hS hu
  exact ⟨x,Set.mem_iInter.mp hx⟩

end Game

end CoarseMoveCountTradeableVolatilitySynthesis

