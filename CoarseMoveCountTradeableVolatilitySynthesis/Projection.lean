/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Paths

/-!
# Projection to the normalized graph

The walk may stand still for a tick in normalized coordinates. Every other tick
is an edge of the finite graph, with exactly the observed changes of references.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


namespace IsGrid
open scoped Classical
variable {L N x t : ℕ} {d : Fin (L+1) → ℕ} {ω : ℕ → ℤ}

/-- The observed references in units of the smallest spacing. -/
def state (d : Fin (L+1) → ℕ) (ω : ℕ → ℤ) (t : ℕ) : Fin (L+1) → ℤ :=
  fun i => reference (d i) ω t / d 0

/-- The graph spacings after normalization. -/
def scales (d : Fin (L+1) → ℕ) (i : Fin (L+1)) := d i / d 0

theorem initial_state (h : ω 0 = x) :
    state d ω 0 = fun _ => ((x / d 0 : ℕ) : ℤ) := by
  ext
  simp [state,reference,h,Int.natCast_ediv]

theorem mul_state (hd : IsGrid N x d) (h : Prefix N x ω t) (i) :
    (d 0 : ℤ) * state d ω t i = reference (d i) ω t :=
  Int.mul_ediv_cancel' (dvd_trans (Int.ofNat_dvd.mpr (hd.divides (Fin.zero_le i)))
    (h.near (hd.pos i) (hd.divides_start i)).1)

theorem mul_end (hd : IsGrid N x d) :
    (d 0 : ℤ) * (N / d 0 : ℕ) = N := by exact_mod_cast Nat.mul_div_cancel' (hd.divides_end 0)

theorem state_interior (hd : IsGrid N x d) (h : Prefix N x ω (t+1)) :
    0 < state d ω t 0 ∧ state d ω t 0 < (N / d 0 : ℕ) := by
  have he : 0 < reference (d 0) ω t ∧ reference (d 0) ω t < N := by
    induction t with
    | zero =>
      rw [reference,h.start]
      exact_mod_cast And.intro hd.start_pos hd.start_lt
    | succ t ih =>
      rw [reference]
      split
      · exact h.interior _ (Nat.lt_succ_self _)
      · exact ih (h.take (Nat.le_succ _))
  have hp := Int.natCast_pos.mpr hd.scale_pos
  rw [← hd.mul_state (h.take (Nat.le_succ _)) 0] at he
  exact ⟨pos_of_mul_pos_right he.1 hp.le,
    (mul_lt_mul_iff_right₀ hp).mp (by rw [hd.mul_end]; exact he.2)⟩

theorem same_reference (hd : IsGrid N x d) (h : Prefix N x ω (t+1))
    (hs : reference (d 0) ω (t+1) = reference (d 0) ω t) (i) :
    reference (d i) ω (t+1) = reference (d i) ω t := by
  by_cases hi : (d i : ℤ) ∣ ω (t+1)
  · have hw := reference_hit (dvd_trans (Int.ofNat_dvd.mpr (hd.divides (Fin.zero_le i))) hi)
    rw [hs] at hw
    have hnear := (h.take (Nat.le_succ _)).near (hd.pos i) (hd.divides_start i)
    rw [reference_hit hi]
    have haux : ∀ u, u ≤ t → reference (d 0) ω u = ω (t+1) →
        reference (d i) ω u = ω (t+1) := by
      intro u _
      induction u with
      | zero =>
        intro hu
        exact hu
      | succ u ih =>
        rw [reference,reference]
        split
        · intro hu
          rw [hu,ite_eq_left hi]
        · intro hu
          split
          · rename_i he
            exact False.elim (by
              have := dvd_trans (Int.ofNat_dvd.mpr (hd.divides (Fin.zero_le i))) he
              contradiction)
          · exact ih (by omega) hu
    exact (haux _ le_rfl hw).symm
  · rw [reference,ite_eq_right hi]

theorem changed (hd : IsGrid N x d) (h : Prefix N x ω (t+1))
    (hs : reference (d 0) ω (t+1) ≠ reference (d 0) ω t) :
    (ω (t+1) = reference (d 0) ω (t+1)) ∧
    IsMove (N / d 0) (scales d) (state d ω t) (state d ω (t+1)) := by
  have hh : (d 0 : ℤ) ∣ ω (t+1) := by
    by_contra hn
    exact hs (by rw [reference,ite_eq_right hn])
  have hp := Int.natCast_pos.mpr hd.scale_pos
  have hm := h.travel_step hd.scale_pos (hd.divides_start 0)
  rw [travel,travel,sum_range_succ,mul_add,ite_eq_left hs,mul_one] at hm
  have he := (add_left_cancel hm).symm
  rw [← hd.mul_state h, ← hd.mul_state (h.take (Nat.le_succ _)), ← mul_sub,
    abs_mul, abs_of_pos hp] at he
  have h₁ := mul_left_cancel₀ hp.ne' (he.trans (mul_one _).symm)
  have hv : state d ω (t+1) = nextReferences (scales d) (state d ω t) (state d ω (t+1) 0) := by
    funext i
    have hdv : (scales d i : ℤ) ∣ state d ω (t+1) 0 ↔ (d i : ℤ) ∣ ω (t+1) := by
      rw [← mul_dvd_mul_iff_left hp.ne', hd.mul_state h,reference_hit hh,
        show (d 0 : ℤ) * scales d i = d i by
          exact_mod_cast Nat.mul_div_cancel' (hd.divides (Fin.zero_le i))]
    unfold nextReferences
    simp only [hdv]
    split
    · rename_i hi
      unfold state
      rw [reference_hit hi,reference_hit hh]
    · rename_i hi
      unfold state
      rw [reference,ite_eq_right hi]
  refine ⟨(reference_hit hh).symm,hd.state_interior h,?_⟩
  rw [abs_eq_max_neg] at h₁
  rcases (show state d ω (t+1) 0 = state d ω t 0 + 1 ∨
      state d ω (t+1) 0 = state d ω t 0 - 1 by omega) with h' | h'
  · left; rwa [h'] at hv
  · right; rwa [h'] at hv

theorem vertex (hd : IsGrid N x d) (h : Prefix N x ω t) :
    state d ω t ∈ vertices (N / d 0) (x / d 0) (scales d) := by
  induction t with
  | zero =>
    rw [initial_state h.start]
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      mem_Icc.mpr ⟨Int.natCast_nonneg _,by exact_mod_cast Nat.div_le_div_right hd.start_lt.le⟩,.refl⟩
  | succ t ih =>
    have hu := ih (h.take (Nat.le_succ _))
    by_cases hs : reference (d 0) ω (t+1) = reference (d 0) ω t
    · have he : state d ω (t+1) = state d ω t := by
        funext i
        unfold state
        rw [hd.same_reference h hs]
      rwa [he]
    have hm := (hd.changed h hs).2
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, (mem_filter.mp hu).2.tail hm⟩
    intro i
    have hb := mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hu).1 i)
    have hp := hm.1
    apply mem_Icc.mpr
    rcases hm.2 with he | he <;> rw [he,nextReferences] <;> split <;> omega

end IsGrid

end CoarseMoveCountTradeableVolatilitySynthesis

