/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Defs
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Profit as a random variable

The first-hit convention also defines a measurable time off the set of stopped paths.
For integrable profits the extended expectation agrees with the real integral.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


theorem measurable_settlement (N : ℕ) : Measurable (settleTime N) := by
  classical
  let hit := fun i (ω : ℕ → ℤ) => ω i = 0 ∨ ω i = N
  have hm (i) : MeasurableSet {ω | hit i ω} :=
    (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).union
      (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
  let p := fun i ω => hit i ω ∨ ¬ ∃ k, hit k ω
  have hp (i) : MeasurableSet {ω | p i ω} := by
    have hn : MeasurableSet {ω | ∃ k, hit k ω} := by
      rw [Set.ofPred_exists]
      exact MeasurableSet.iUnion hm
    exact (hm i).union hn.compl
  have hex (ω) : ∃ i, p i ω := by
    by_cases h : ∃ i, hit i ω
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,.inl hi⟩
    · exact ⟨0,.inr h⟩
  have he : settleTime N = fun ω => Nat.find (hex ω) := by
    funext ω
    by_cases h : ∃ i, hit i ω
    · have ha : {i | hit i ω} = {i | p i ω} := by ext; simp [p,h]
      change sInf {i | hit i ω} = _
      rw [ha]
      exact le_antisymm (Nat.sInf_le (s := {i | p i ω}) (Nat.find_spec (hex ω)))
        (Nat.find_min' (hex ω) (Nat.sInf_mem (s := {i | p i ω}) (hex ω)))
    · have ha : {i | hit i ω} = ∅ := Set.eq_empty_of_forall_notMem (fun i hi => h ⟨i,hi⟩)
      change sInf {i | hit i ω} = _
      rw [ha, Nat.sInf_eq_zero.mpr (Or.inr rfl)]
      exact (Nat.eq_zero_of_le_zero (Nat.find_min' (hex ω) (show p 0 ω from .inr h))).symm
  rw [he]
  exact Measurable.find (f := fun i _ => i) (fun i => measurable_const) hp hex

theorem measurable_profit (N : ℕ) (c : ℝ) (H : Rule) :
    Measurable fun a : ℝ × (ℕ → ℤ) => profit N c H a.1 a.2 := by
  have hh (t) : Measurable fun a : ℝ × (ℕ → ℤ) => holding H a.1 a.2 t :=
    (H.measurable_position t).comp (measurable_fst.prodMk
      (Measurable.of_eval fun i => (measurable_pi_apply i.val).comp measurable_snd))
  have hp (t) : Measurable fun a : ℝ × (ℕ → ℤ) => prevHolding H a.1 a.2 t := by
    cases t with
    | zero => exact measurable_const
    | succ t => exact hh t
  let f := fun (p : ℕ × (ℝ × (ℕ → ℤ))) =>
    ∑ t ∈ range p.1, (holding H p.2.1 p.2.2 t * ((p.2.2 (t+1) : ℝ) - p.2.2 t) -
      c * |holding H p.2.1 p.2.2 t - prevHolding H p.2.1 p.2.2 t|)
  have hf : Measurable f := by
    apply measurable_from_prod_countable_right
    intro i
    dsimp only [f]
    apply Finset.measurable_fun_sum
    intro t _
    have price (i : ℕ) : Measurable fun a : ℝ × (ℕ → ℤ) => (a.2 i : ℝ) :=
      (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
        ((measurable_pi_apply i).comp measurable_snd)
    exact ((hh t).mul ((price (t+1)).sub (price t))).sub
      (measurable_const.mul (continuous_abs.measurable.comp ((hh t).sub (hp t))))
  exact hf.comp (((measurable_settlement N).comp measurable_snd).prodMk measurable_id)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}

theorem finite_pos (hf : Integrable f P) : ∫⁻ a, ENNReal.ofReal (f a) ∂P ≠ ⊤ :=
  (lt_of_le_of_lt (lintegral_ofReal_le_lintegral_enorm _) hf.hasFiniteIntegral).ne

theorem extended_defined (hf : Integrable f P) : HasExtendedMean P f := .inl (finite_pos hf)

theorem extended_integral (hf : Integrable f P) :
    extendedMean P f = ((∫ a, f a ∂P : ℝ) : EReal) := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, EReal.coe_sub,
    EReal.coe_ennreal_toReal (finite_pos hf), EReal.coe_ennreal_toReal (finite_pos (f := fun a => -f a) hf.neg)]
  rfl

end CoarseMoveCountTradeableVolatilitySynthesis

