/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.PathBounds
public import CoarseMoveCountTradeableVolatilitySynthesis.Expectation
public import CoarseMoveCountTradeableVolatilitySynthesis.Attain

/-!
# Lists of observed moves

A price path is recorded by the up and down moves of its finest reference, the most recent move
first. References, counts and the profit of a rule that trades only when the finest reference
changes are functions of this list.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

open IsGrid

variable {L N x t : ℕ} {d : Fin (L+1) → ℕ} {ω : ℕ → ℤ} {s c : ℝ}

/-- One unit up or down. -/
def jump (b : Bool) : ℤ := if b then 1 else -1

/-- The reference vector after a list of moves, the most recent move first. -/
def after (q : Fin (L+1) → ℕ) (y : ℕ) : List Bool → (Fin (L+1) → ℤ)
  | [] => fun _ => y
  | b :: σ => nextReferences q (after q y σ) (after q y σ 0 + jump b)

/-- The moves of the reference at scale `a` up to time `t`. -/
def trace (a : ℕ) (ω : ℕ → ℤ) : ℕ → List Bool
  | 0 => []
  | t+1 => if reference a ω (t+1) = reference a ω t then trace a ω t
      else decide (reference a ω t < reference a ω (t+1)) :: trace a ω t

/-- The moves up to settlement. -/
noncomputable def record (N a : ℕ) (ω : ℕ → ℤ) : List Bool := trace a ω (settleTime N ω)

/-- The sum of a function over the moves of a list, each taken with the moves before it. -/
def along (h : Bool × List Bool → ℝ) : List Bool → ℝ
  | [] => 0
  | b :: σ => along h σ + h (b,σ)

/-- The position before the last move, for positions `G` indexed by lists of moves. -/
def prior (G : List Bool → ℝ) : List Bool → ℝ
  | [] => 0
  | _ :: σ => G σ

theorem move_jump {M : ℕ} {q : Fin (L+1) → ℕ} {v : Fin (L+1) → ℤ} (hv : 0 < v 0 ∧ v 0 < M)
    (b : Bool) : IsMove M q v (nextReferences q v (v 0 + jump b)) := by
  refine ⟨hv,?_⟩
  cases b
  · exact .inr (by rw [sub_eq_add_neg]; rfl)
  · exact .inl rfl

theorem state_trace (hd : IsGrid N x d) (h : Prefix N x ω t) :
    state d ω t = after (scales d) (x / d 0) (trace (d 0) ω t) := by
  induction t with
  | zero => exact initial_state h.start
  | succ t ih =>
    have hi := ih (h.take (Nat.le_succ _))
    rw [trace]
    by_cases he : reference (d 0) ω (t+1) = reference (d 0) ω t
    · rw [ite_eq_left he,← hi]
      funext i
      unfold state
      rw [hd.same_reference h he]
    rw [ite_eq_right he,after,← hi]
    have hn (r : ℤ) (v : Fin (L+1) → ℤ) : nextReferences (scales d) v r 0 = r := by
      simp [nextReferences,hd.scales_zero]
    have hp := Int.natCast_pos.mpr hd.scale_pos
    have hr := hd.mul_state h 0
    have hr' := hd.mul_state (h.take (Nat.le_succ _)) 0
    rcases (hd.changed h he).2.2 with h' | h'
    · have h₀ := congrFun h' 0
      rw [hn] at h₀
      have : reference (d 0) ω t < reference (d 0) ω (t+1) := by
        rw [← hr,← hr',h₀]
        exact mul_lt_mul_of_pos_left (lt_add_one _) hp
      rw [h',decide_eq_true this]
      rfl
    · have h₀ := congrFun h' 0
      rw [hn] at h₀
      have : ¬ reference (d 0) ω t < reference (d 0) ω (t+1) := by
        rw [← hr,← hr',h₀,not_lt]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hp.le
      rw [h',decide_eq_false this,sub_eq_add_neg]
      rfl

/-- Used to show that no move is recorded after settlement. -/
theorem trace_inside (hd : IsGrid N x d) (h : Prefix N x ω t) {b : Bool} {σ : List Bool}
    (hs : b :: σ <:+ trace (d 0) ω t) :
    0 < after (scales d) (x / d 0) σ 0 ∧ after (scales d) (x / d 0) σ 0 < (N / d 0 : ℕ) := by
  induction t with
  | zero => simp [trace] at hs
  | succ t ih =>
    rw [trace] at hs
    split at hs
    · exact ih (h.take (Nat.le_succ _)) hs
    rcases List.suffix_cons_iff.mp hs with he | he
    · rw [List.cons.injEq] at he
      rw [he.2,← state_trace hd (h.take (Nat.le_succ _))]
      exact hd.state_interior h
    · exact ih (h.take (Nat.le_succ _)) he

theorem record_inside (hd : IsGrid N x d) (hw : IsPricePath N x ω) {b : Bool} {σ : List Bool}
    (hs : b :: σ <:+ record N (d 0) ω) :
    0 < after (scales d) (x / d 0) σ 0 ∧ after (scales d) (x / d 0) σ 0 < (N / d 0 : ℕ) :=
  trace_inside hd (hw.before hd.start_pos hd.start_lt) hs

theorem record_end (hd : IsGrid N x d) (hw : IsPricePath N x ω) :
    ¬ (0 < after (scales d) (x / d 0) (record N (d 0) ω) 0 ∧
      after (scales d) (x / d 0) (record N (d 0) ω) 0 < (N / d 0 : ℕ)) := by
  rw [record,← state_trace hd (hw.before hd.start_pos hd.start_lt)]
  exact (hd.at_end hw).2

theorem trace_sum (h : Bool × List Bool → ℝ) (a : ℕ) (ω : ℕ → ℤ) (t : ℕ) :
    along h (trace a ω t) = ∑ j ∈ range t, if reference a ω (j+1) = reference a ω j then 0
      else h (decide (reference a ω j < reference a ω (j+1)),trace a ω j) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sum_range_succ,← ih,trace]
    split
    · rw [add_zero]
    · rfl

theorem record_count (hd : IsGrid N x d) (hw : IsPricePath N x ω) (i) :
    (moveCount N (d i) ω : ℝ) = along (fun p =>
      if after (scales d) (x / d 0) p.2 i ≠ after (scales d) (x / d 0) (p.1 :: p.2) i then 1 else 0)
      (record N (d 0) ω) := by
  have ht := hw.before hd.start_pos hd.start_lt
  rw [record,trace_sum,moveCount,← sum_boole]
  apply sum_congr rfl
  intro j hj
  have hu := mem_range.mp hj
  have hp := ht.take (Nat.succ_le_of_lt hu)
  have he : state d ω j i ≠ state d ω (j+1) i ↔ reference (d i) ω (j+1) ≠ reference (d i) ω j := by
    rw [ne_comm,Ne,Ne,← mul_right_inj' (Int.natCast_pos.mpr hd.scale_pos).ne',
      hd.mul_state hp,hd.mul_state (ht.take hu.le)]
  by_cases h' : reference (d 0) ω (j+1) = reference (d 0) ω j
  · rw [ite_eq_left h',ite_eq_right]
    exact not_not.mpr (hd.same_reference hp h' i)
  · rw [ite_eq_right h']
    dsimp only
    have h₁ := state_trace hd hp
    rw [Nat.succ_eq_add_one,trace,ite_eq_right h'] at h₁
    rw [← state_trace hd (ht.take hu.le),← h₁]
    simp only [he]

/-- The rule that holds the position prescribed for the list of moves seen so far. -/
noncomputable def listRule (a : ℕ) (G : List Bool → ℝ) (hG : ∀ σ, |G σ| ≤ 1) : Rule where
  seedLaw := Measure.dirac 0
  isProbability := inferInstance
  position t _ η := G (trace a (fun i => if hi : i < t+1 then η ⟨i,hi⟩ else 0) t)
  measurable_position _ :=
    measurable_from_prod_countable_left fun _ => by dsimp only; exact measurable_const
  abs_position_le _ _ _ := hG _

theorem trace_congr {a t : ℕ} {ω η : ℕ → ℤ} (he : ∀ i ≤ t, ω i = η i) :
    trace a ω t = trace a η t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h' := fun i (hi : i ≤ t) => he i (by omega)
    rw [trace,trace,ih h',reference_congr (a := a) h',reference_congr (a := a) he]

theorem list_holding (a : ℕ) {G : List Bool → ℝ} (hG : ∀ σ, |G σ| ≤ 1) (s ω t) :
    holding (listRule a G hG) s ω t = G (trace a ω t) := by
  unfold holding listRule
  dsimp only
  rw [trace_congr (η := ω)]
  intro i hi
  simp [Nat.lt_succ_of_le hi]

/-- Turns the tick profit into a sum over the recorded moves. Between two recorded moves the
position is constant. -/
theorem list_profit (hd : IsGrid N x d) (hw : IsPricePath N x ω) {G : List Bool → ℝ}
    (hG : ∀ σ, |G σ| ≤ 1) :
    profit N c (listRule (d 0) G hG) s ω = d 0 * along (fun p =>
      G p.2 * ((after (scales d) (x / d 0) (p.1 :: p.2) 0 : ℝ) - after (scales d) (x / d 0) p.2 0) -
        c / d 0 * |G p.2 - prior G p.2|) (record N (d 0) ω) := by
  set h : Bool × List Bool → ℝ := fun p =>
      G p.2 * ((after (scales d) (x / d 0) (p.1 :: p.2) 0 : ℝ) - after (scales d) (x / d 0) p.2 0) -
        c / d 0 * |G p.2 - prior G p.2| with hh
  have h₀ : (d 0 : ℝ) ≠ 0 := by exact_mod_cast hd.scale_pos.ne'
  let S := fun t => ∑ i ∈ range t, (holding (listRule (d 0) G hG) s ω i * ((ω (i+1) : ℝ) - ω i) -
    c * |holding (listRule (d 0) G hG) s ω i - prevHolding (listRule (d 0) G hG) s ω i|)
  have hv (t) (ht : Prefix N x ω t) :
      (d 0 : ℝ) * after (scales d) (x / d 0) (trace (d 0) ω t) 0 = reference (d 0) ω t := by
    rw [← state_trace hd ht]
    exact_mod_cast hd.mul_state ht 0
  have hn (b : Bool) (σ : List Bool) (z z' : ℝ) (hz : (d 0 : ℝ) * after (scales d) (x / d 0) σ 0 = z)
      (hz' : (d 0 : ℝ) * after (scales d) (x / d 0) (b :: σ) 0 = z') :
      d 0 * along h (b :: σ) = d 0 * along h σ + (G σ * (z'-z) - c * |G σ - prior G σ|) := by
    rw [along,hh,← hz,← hz']
    dsimp only
    field_simp
  -- account just before the next possible trade
  have key (t) (ht : Prefix N x ω t) :
      S (t+1) - G (trace (d 0) ω t) * ω (t+1) = d 0 * along h (trace (d 0) ω t) -
        G (trace (d 0) ω t) * reference (d 0) ω t -
        c * |G (trace (d 0) ω t) - prior G (trace (d 0) ω t)| ∧
      ((t = 0 ∨ reference (d 0) ω t ≠ reference (d 0) ω (t-1)) →
        S t = d 0 * along h (trace (d 0) ω t)) := by
    induction t with
    | zero =>
      simp [S,list_holding,prevHolding,trace,along,prior,reference]
      ring
    | succ t ih =>
      obtain ⟨ih,_⟩ := ih (ht.take (Nat.le_succ _))
      have hs : S (t+1+1) = S (t+1) + (G (trace (d 0) ω (t+1)) * ((ω (t+1+1) : ℝ) - ω (t+1)) -
          c * |G (trace (d 0) ω (t+1)) - G (trace (d 0) ω t)|) := by
        simp only [S]
        rw [sum_range_succ,prevHolding,list_holding,list_holding]
      by_cases he : reference (d 0) ω (t+1) = reference (d 0) ω t
      · have ht' : trace (d 0) ω (t+1) = trace (d 0) ω t := by rw [trace,ite_eq_left he]
        refine ⟨?_,by simp [he]⟩
        rw [hs,ht',he,sub_self,abs_zero]
        linarith only [ih]
      · obtain ⟨b,hb⟩ : ∃ b, trace (d 0) ω (t+1) = b :: trace (d 0) ω t :=
          ⟨_,by rw [trace,ite_eq_right he]⟩
        have hr : (ω (t+1) : ℝ) = reference (d 0) ω (t+1) := by exact_mod_cast (hd.changed ht he).1
        have h₂ := hn b _ _ _ (hv t (ht.take (Nat.le_succ _))) (hb ▸ hv (t+1) ht)
        have h₃ : S (t+1) = d 0 * along h (trace (d 0) ω (t+1)) := by
          rw [hb,h₂]
          rw [hr] at ih
          linarith only [ih]
        refine ⟨?_,fun _ => h₃⟩
        rw [hs,h₃,hb,prior,hr]
        ring
  exact (key _ (hw.before hd.start_pos hd.start_lt)).2 (hd.last_update hw)

end CoarseMoveCountTradeableVolatilitySynthesis
