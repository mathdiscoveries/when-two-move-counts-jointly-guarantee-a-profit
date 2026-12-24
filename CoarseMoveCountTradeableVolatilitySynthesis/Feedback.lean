/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Policy
public import CoarseMoveCountTradeableVolatilitySynthesis.Projection
public import CoarseMoveCountTradeableVolatilitySynthesis.Segments

/-!
# Implementation of reference feedback

The selector is defined arbitrarily away from reachable states and admissible
inventories. At each time the resulting deterministic position is measurable
because its input history is a finite tuple of integers.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


open IsGrid
variable {L N x : ℕ} {d : Fin (L+1) → ℕ}

/-- Holdings from applying a fixed reference feedback, including on arbitrary sequences. -/
def feedback (d : Fin (L+1) → ℕ) (g : (Fin (L+1) → ℤ) → ℝ → ℝ)
    (ω : ℕ → ℤ) : ℕ → ℝ
  | 0 => g (fun i => reference (d i) ω 0) 0
  | t+1 => if reference (d 0) ω (t+1) = reference (d 0) ω t then feedback d g ω t
      else g (fun i => reference (d i) ω (t+1)) (feedback d g ω t)

theorem feedback_congr {ω η : ℕ → ℤ} {t : ℕ} (he : ∀ i ≤ t, ω i = η i)
    (g : (Fin (L+1) → ℤ) → ℝ → ℝ) : feedback d g ω t = feedback d g η t := by
  induction t with
  | zero => simp [feedback,reference,he]
  | succ t ih =>
    have h' := fun i (hi : i ≤ t) => he i (by omega)
    have hr (a) := reference_congr (a := a) he
    simp only [feedback,hr,reference_congr (a := d 0) h',ih h']

theorem feedback_rule (d : Fin (L+1) → ℕ) (g : (Fin (L+1) → ℤ) → ℝ → ℝ)
    {r : ℝ} (hr : r ≤ 1) (hg : ∀ v a, |g v a| ≤ r) :
    ∃ H : Rule, FollowsReferences d g H ∧ ∀ s ω t, |holding H s ω t| ≤ r := by
  have hb (ω t) : |feedback d g ω t| ≤ r := by
    induction t with
    | zero => exact hg _ _
    | succ t ih =>
      rw [feedback]
      split
      · exact ih
      · exact hg _ _
  let H : Rule :=
    { seedLaw := Measure.dirac 0
      isProbability := inferInstance
      position := fun t _ η =>
        feedback d g (fun i => if hi : i < t+1 then η ⟨i,hi⟩ else 0) t
      measurable_position := fun _ =>
        measurable_from_prod_countable_left fun _ => by dsimp only; exact measurable_const
      abs_position_le := fun _ _ _ => (hb _ _).trans hr }
  have he (s ω t) : holding H s ω t = feedback d g ω t := by
    unfold holding H
    dsimp only
    apply feedback_congr
    intro i hi
    simp [hi]
  refine ⟨H, fun s ω => ?_,fun s ω t => by rw [he]; exact hb _ _⟩
  simp only [he,feedback,and_self,implies_true]

namespace LP
open scoped Classical

variable {l : Data L →ₗ[ℝ] ℝ} {c : ℝ}

/-- The selection step of Section 3, made at each vertex and each incoming position. -/
theorem Support.select {M y : ℕ} {q : Fin (L+1) → ℕ} {g : ℝ}
    (h : Support M y q g l) (hg : 0 ≤ g) :
    ∃ G : (Fin (L+1) → ℤ) → ℝ → ℝ, (∀ v a, |G v a| ≤ l (costDir L)) ∧
      ∀ v ∈ vertices M y q, ∀ a, |a| ≤ l (costDir L) →
        Pays M y q g l v a (G v a) := by
  have he (v a) : ∃ b, |b| ≤ l (costDir L) ∧
      (v ∈ vertices M y q → |a| ≤ l (costDir L) → Pays M y q g l v a b) := by
    by_cases hv : v ∈ vertices M y q ∧ |a| ≤ l (costDir L)
    · obtain ⟨b,hb,hp⟩ := h.action hg hv.1 hv.2
      exact ⟨b,hb,fun _ _ => hp⟩
    · exact ⟨0,by simpa using h.cost,fun h₁ h₂ => False.elim (hv ⟨h₁,h₂⟩)⟩
  choose G hG hP using he
  exact ⟨G,hG,fun v hv a ha => hP v a hv ha⟩

/-- Carries the selected position from the vertices of the graph to actual price paths. -/
theorem Support.trader (hd : IsGrid N x d) (hc : 0 ≤ c)
    (h : Support (N/d 0) (x/d 0) (scales d) (c/d 0) l) (hl : l (costDir L) ≤ 1) :
    ∃ (g : (Fin (L+1) → ℤ) → ℝ → ℝ) (H : Rule), FollowsReferences d g H ∧
      (∀ s ω t, |holding H s ω t| ≤ l (costDir L)) ∧
      ∀ s ω t, Prefix N x ω t →
      (t = 0 ∨ reference (d 0) ω t ≠ reference (d 0) ω (t-1)) →
      Pays (N/d 0) (x/d 0) (scales d) (c/d 0) l (state d ω t)
        (prevHolding H s ω t) (holding H s ω t) := by
  obtain ⟨G,hG,hP⟩ := h.select (div_nonneg hc (Nat.cast_nonneg _))
  let g := fun v : Fin (L+1) → ℤ => G (fun i => v i / (d 0 : ℤ))
  obtain ⟨H,hH,hb⟩ := feedback_rule d g hl (fun v a => hG _ a)
  refine ⟨g,H,hH,hb,?_⟩
  intro s ω t ht hs
  cases t with
  | zero =>
    rw [(hH s ω).1,prevHolding]
    exact hP _ (hd.vertex ht) 0 (by simpa using h.cost)
  | succ t =>
    rw [Nat.add_sub_cancel] at hs
    rw [(hH s ω).2,ite_eq_right (hs.resolve_left (Nat.succ_ne_zero t)),prevHolding]
    exact hP _ (hd.vertex ht) _ (hb _ _ _)

end LP

end CoarseMoveCountTradeableVolatilitySynthesis

