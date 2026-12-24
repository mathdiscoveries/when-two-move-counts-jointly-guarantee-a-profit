/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Moves
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Sums over the tree of move lists

The expected sum of a bounded function over the observed moves is a series over all lists of
moves, weighted by the probabilities that the record starts with them.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

open IsGrid
open scoped Classical

variable {L N x : ℕ} {d : Fin (L+1) → ℕ} {Q : Measure (ℕ → ℤ)}

/-- Needed because the settlement time, at which the record is read, is random. -/
theorem measurable_record (N a : ℕ) (p : List Bool → Prop) :
    MeasurableSet {ω | p (record N a ω)} := by
  have he : {ω | p (record N a ω)} =
      ⋃ t : ℕ, {ω | settleTime N ω = t} ∩ {ω : ℕ → ℤ | p (trace a ω t)} := by
    ext ω
    simp [record]
  rw [he]
  refine MeasurableSet.iUnion fun t => ?_
  refine (measurable_settlement N (measurableSet_singleton t)).inter ?_
  let r : (ℕ → ℤ) → (Fin (t+1) → ℤ) := fun ω i => ω i
  have hr : Measurable r := Measurable.of_eval fun i => measurable_pi_apply i.val
  have hs : {ω : ℕ → ℤ | p (trace a ω t)} =
      r ⁻¹' {η | p (trace a (fun i => if hi : i < t+1 then η ⟨i,hi⟩ else 0) t)} := by
    ext ω
    change p _ ↔ p _
    rw [trace_congr (η := ω) (ω := fun i => if hi : i < t+1 then r ω ⟨i,hi⟩ else 0)]
    intro i hi
    simp [r,Nat.lt_succ_of_le hi]
  rw [hs]
  exact hr (Set.to_countable _).measurableSet

/-- The probability that the record starts with a given list of moves. -/
noncomputable def chance (N a : ℕ) (Q : Measure (ℕ → ℤ)) (σ : List Bool) : ℝ :=
  Q.real {ω | σ <:+ record N a ω}

theorem chance_nonneg (N a : ℕ) (Q : Measure (ℕ → ℤ)) (σ) : 0 ≤ chance N a Q σ :=
  measureReal_nonneg

theorem event_eq (p : (ℕ → ℤ) → Prop) [DecidablePred p] (r : ℝ) :
    (fun ω => if p ω then r else 0) = {ω | p ω}.indicator fun _ => r := by
  funext ω
  simp [Set.indicator_apply]

theorem along_hasSum (h : Bool × List Bool → ℝ) (τ : List Bool) :
    HasSum (fun p : Bool × List Bool => if p.1 :: p.2 <:+ τ then h p else 0) (along h τ) := by
  induction τ with
  | nil => simp [along]
  | cons b σ ih =>
    refine (ih.add (hasSum_ite_eq (b,σ) (h (b,σ)))).congr_fun ?_
    intro p
    by_cases hp : p = (b,σ)
    · subst p
      have : ¬ b :: σ <:+ σ := fun h => by simpa using h.length_le
      simp [this]
    · have : p.1 :: p.2 <:+ b :: σ ↔ p.1 :: p.2 <:+ σ := by
        rw [List.suffix_cons_iff,or_iff_right]
        intro he
        rw [List.cons.injEq] at he
        exact hp (Prod.ext he.1 he.2)
      simp [this,hp]

theorem along_abs {h : Bool × List Bool → ℝ} {C : ℝ} (hh : ∀ p, |h p| ≤ C) (τ : List Bool) :
    |along h τ| ≤ C * τ.length := by
  induction τ with
  | nil => simp [along]
  | cons b σ ih =>
    rw [along,List.length_cons,Nat.cast_succ,mul_add,mul_one]
    exact (abs_add_le _ _).trans (add_le_add ih (hh _))

theorem along_one (τ : List Bool) : along (fun _ => 1) τ = τ.length := by
  induction τ with
  | nil => simp [along]
  | cons b σ ih => simp [along,ih]

theorem integral_event [IsFiniteMeasure Q] (a : ℕ) (σ : List Bool) (r : ℝ) :
    ∫ ω, (if σ <:+ record N a ω then r else 0) ∂Q = chance N a Q σ * r := by
  have := integral_indicator_const (μ := Q) r (measurable_record N a fun τ => σ <:+ τ)
  rw [smul_eq_mul] at this
  rw [chance,← this,← event_eq fun ω => σ <:+ record N a ω]

theorem chance_summable [IsFiniteMeasure Q] {a : ℕ}
    (hi : Integrable (fun ω => ((record N a ω).length : ℝ)) Q) :
    Summable fun p : Bool × List Bool => chance N a Q (p.1 :: p.2) := by
  apply summable_of_sum_le (c := ∫ ω, ((record N a ω).length : ℝ) ∂Q)
    (fun p => chance_nonneg _ _ _ _)
  intro s
  have he (p : Bool × List Bool) : chance N a Q (p.1 :: p.2) =
      ∫ ω, (if p.1 :: p.2 <:+ record N a ω then (1 : ℝ) else 0) ∂Q := by
    rw [integral_event,mul_one]
  have hint (p : Bool × List Bool) (_ : p ∈ s) :
      Integrable (fun ω => if p.1 :: p.2 <:+ record N a ω then (1 : ℝ) else 0) Q := by
    rw [event_eq fun ω => p.1 :: p.2 <:+ record N a ω]
    exact (integrable_const (1 : ℝ)).indicator (measurable_record N a fun τ => p.1 :: p.2 <:+ τ)
  simp only [he]
  rw [← integral_finsetSum s hint]
  refine integral_mono (integrable_finsetSum s hint) hi fun ω => ?_
  dsimp only
  rw [← along_one]
  exact sum_le_hasSum s (fun p _ => by split <;> norm_num) (along_hasSum (fun _ => 1) _)

/-- Turns expected profits and expected counts into series over the tree of move lists. -/
theorem integral_along [IsFiniteMeasure Q] {a : ℕ}
    (hi : Integrable (fun ω => ((record N a ω).length : ℝ)) Q) {h : Bool × List Bool → ℝ} {C : ℝ}
    (hh : ∀ p, |h p| ≤ C) :
    ∫ ω, along h (record N a ω) ∂Q = ∑' p : Bool × List Bool, chance N a Q (p.1 :: p.2) * h p := by
  have hint (p : Bool × List Bool) :
      Integrable (fun ω => if p.1 :: p.2 <:+ record N a ω then h p else 0) Q := by
    rw [event_eq fun ω => p.1 :: p.2 <:+ record N a ω]
    exact (integrable_const (h p)).indicator (measurable_record N a fun τ => p.1 :: p.2 <:+ τ)
  have hn (p : Bool × List Bool) : ∫ ω, ‖if p.1 :: p.2 <:+ record N a ω then h p else 0‖ ∂Q =
      chance N a Q (p.1 :: p.2) * |h p| := by
    rw [← integral_event]
    apply integral_congr_ae
    filter_upwards with ω
    split <;> simp
  have hs : Summable fun p : Bool × List Bool =>
      ∫ ω, ‖if p.1 :: p.2 <:+ record N a ω then h p else 0‖ ∂Q := by
    simp only [hn]
    refine Summable.of_nonneg_of_le (fun p => mul_nonneg (chance_nonneg _ _ _ _) (abs_nonneg _))
      (fun p => mul_le_mul_of_nonneg_left (hh p) (chance_nonneg _ _ _ _))
      ((chance_summable hi).mul_right C)
  have := integral_tsum_of_summable_integral_norm hint hs
  simp only [integral_event] at this
  rw [this]
  exact integral_congr_ae (.of_forall fun ω => (along_hasSum h _).tsum_eq.symm)

/-- Gives the flow balance on the tree of move lists. -/
theorem chance_balance (hd : IsGrid N x d) (hQ : IsPriceLaw N x Q) (σ : List Bool) :
    (0 < after (scales d) (x / d 0) σ 0 ∧ after (scales d) (x / d 0) σ 0 < (N / d 0 : ℕ) →
      chance N (d 0) Q σ = chance N (d 0) Q (true :: σ) + chance N (d 0) Q (false :: σ)) ∧
    (¬ (0 < after (scales d) (x / d 0) σ 0 ∧ after (scales d) (x / d 0) σ 0 < (N / d 0 : ℕ)) →
      ∀ b, chance N (d 0) Q (b :: σ) = 0) := by
  have : IsProbabilityMeasure Q := hQ.1
  constructor
  · intro hσ
    unfold chance
    rw [← measureReal_union₀ (measurable_record N (d 0) fun τ => false :: σ <:+ τ).nullMeasurableSet]
    · apply measureReal_congr
      filter_upwards [hQ.2] with ω hw
      apply propext
      change σ <:+ _ ↔ (true :: σ <:+ _ ∨ false :: σ <:+ _)
      constructor
      · rintro ⟨ρ,hρ⟩
        rcases List.eq_nil_or_concat ρ with rfl | ⟨ρ,b,rfl⟩
        · exact absurd (by rwa [← hρ]) (record_end hd hw)
        · cases b
          · exact .inr ⟨ρ,by simpa using hρ⟩
          · exact .inl ⟨ρ,by simpa using hρ⟩
      · rintro (h | h) <;> exact (List.suffix_cons _ _).trans h
    · apply Disjoint.aedisjoint
      rw [Set.disjoint_left]
      intro ω h₁ h₂
      have := List.suffix_of_suffix_length_le h₁ h₂ (by simp)
      have := this.eq_of_length (by simp)
      simp at this
  · intro hσ b
    unfold chance
    rw [measureReal_eq_zero_iff,← nonpos_iff_eq_zero]
    refine (measure_mono_ae ?_).trans (measure_empty (μ := Q)).le
    filter_upwards [hQ.2] with ω hw h
    exact hσ (record_inside hd hw h)

theorem chance_nil [IsProbabilityMeasure Q] (N a : ℕ) : chance N a Q [] = 1 := by
  simp [chance]

theorem record_length (hd : IsGrid N x d) {ω} (hw : IsPricePath N x ω) :
    ((record N (d 0) ω).length : ℝ) = moveCount N (d 0) ω := by
  rw [record_count hd hw 0,← along_one]
  congr 1
  funext p
  rw [ite_eq_left]
  have hn : after (scales d) (x / d 0) (p.1 :: p.2) 0 =
      after (scales d) (x / d 0) p.2 0 + jump p.1 := by
    simp [after,nextReferences,hd.scales_zero]
  rw [hn]
  unfold jump
  split <;> simp

end CoarseMoveCountTradeableVolatilitySynthesis
