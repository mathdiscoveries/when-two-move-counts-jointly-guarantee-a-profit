/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Pieces

/-!
# Forks, runs and outer corridors

An outer corridor leaves the multiple `i p` in direction `δ`. Its labels are given by their offsets
from `i p`, measured in direction `δ`. On arrival at depth `l < p` from a shallower step the offset is
`l + g`, capped at `p - v`. The offset `l + g` is the bid for `δ = -1` and the ask for `δ = 1`. On
arrival from a deeper step the offset is `l - g`, the opposite edge of the band. At depth `p` the
offset is `p`. The masses below make every fork fair and leave the drift `δ v` on the last step only.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

namespace Net
open scoped Classical
noncomputable section

variable {n p : ℕ} {g v : ℝ} {i δ : ℤ}

/-- Mass `m` at `u` splits into the fractions `θ` and `1 - θ`. -/
def fork (m θ : ℝ) (u a b : Node 1) : Arcs 1 :=
  Finsupp.single (u,a) (m*θ) + Finsupp.single (u,b) (m*(1-θ))

theorem pair_fork (φ : Node 1 × Node 1 → ℝ) (m θ : ℝ) (u a b) :
    pair φ (fork m θ u a b) = m*θ*φ (u,a) + m*(1-θ)*φ (u,b) := by
  rw [fork,map_add,pair_single,pair_single]

/-- A straight run with constant label from depth one to completion. -/
def run (p : ℕ) (i δ : ℤ) (t m : ℝ) : Arcs 1 :=
  ∑ l ∈ range (p-1), Finsupp.single (pt p i δ (l+1) t,pt p i δ (l+2) t) m

theorem pair_run (φ : Node 1 × Node 1 → ℝ) (t m : ℝ) :
    pair φ (run p i δ t m) = m * ∑ l ∈ range (p-1), φ (pt p i δ (l+1) t,pt p i δ (l+2) t) := by
  rw [run,map_sum,mul_sum]
  exact sum_congr rfl fun l _ => pair_single _ _ _

theorem run_bal (hp : 2 ≤ p) (ψ : Node 1 → ℝ) (t m : ℝ) :
    pair (fun e => ψ e.2 - ψ e.1) (run p i δ t m) = m * (ψ (pt p i δ p t) - ψ (pt p i δ 1 t)) := by
  rw [pair_run,sum_range_sub (fun l => ψ (pt p i δ (l+1) t)),Nat.sub_add_cancel (by omega)]

theorem run_piece (hp : 2 ≤ p) (hδ : δ = 1 ∨ δ = -1) (hi : 0 < i ∧ i < n) (hi' : 0 < i+δ ∧ i+δ < n)
    {t m : ℝ} (hm : 0 ≤ m) (h₁ : |t - 1| ≤ g) (h₂ : |t - p| ≤ g) : Piece n p g (run p i δ t m) := by
  have hg (l : ℕ) (h : 1 ≤ l) (hl : l ≤ p) : |t - l| ≤ g := by
    have h₃ : (1 : ℝ) ≤ l := by exact_mod_cast h
    have h₄ : (l : ℝ) ≤ p := by exact_mod_cast hl
    rw [abs_le] at *
    constructor <;> linarith
  apply Piece.sum
  intro l hl
  have hl := mem_range.mp hl
  refine .single hm (pt_out hp hδ hi (by omega) _ _) (pt_good hp hδ hi (by omega) (hg _ (by omega) (by omega)))
    ?_ (pt_flat hδ (by omega) (by omega) _ _)
  by_cases h : l+2 < p
  · exact pt_good hp hδ hi h (hg _ (by omega) (by omega))
  · have h : l+2 = p := by omega
    rw [h,pt_end]
    have := pt_good (g := g) (l := 0) (t := δ*(δ*(t-p))) hp hδ hi' (by omega) (by
      rw [← mul_assoc]
      rcases hδ with h | h <;> rw [h] <;> simpa using h₂)
    rw [pt_zero (by omega)] at this
    rcases hδ with h | h <;> rw [h] at this ⊢ <;> simpa using this

/-- Expected number of returns from depth `l` to depth `l - 1` in one outer corridor. -/
def back (p : ℕ) (g v : ℝ) (l : ℕ) : ℝ := max (p-v-g-l) 0 / (1+2*g)

/-- Label offset, measured outward, on arrival from the shallower side. -/
def deep (p : ℕ) (g v : ℝ) (l : ℕ) : ℝ := min (l+g) (p-v)

/-- The outer corridor of one unit. -/
def outer (p : ℕ) (g v : ℝ) (i δ : ℤ) : Arcs 1 :=
  ∑ l ∈ range (p-2), (fork (1 + back p g v (l+1))
      ((deep p g v (l+1) - (l-g)) / (deep p g v (l+2) - (l-g)))
      (pt p i δ (l+1) (deep p g v (l+1))) (pt p i δ (l+2) (deep p g v (l+2))) (pt p i δ l (l-g)) +
    fork (back p g v (l+2)) (1 / (deep p g v (l+2) - (l-g)))
      (pt p i δ (l+1) ((l+1 : ℕ)-g)) (pt p i δ (l+2) (deep p g v (l+2))) (pt p i δ l (l-g))) +
  Finsupp.single (pt p i δ (p-1) (deep p g v (p-1)),pt p i δ p p) 1

section Outer
variable (hg : 1 ≤ g) (hv : 0 ≤ v) (hvb : v ≤ p-1-g)
include hg hv hvb

omit hv hvb in
theorem back_nonneg (l : ℕ) : 0 ≤ back p g v l := div_nonneg (le_max_right _ _) (by linarith)

omit hv hvb in
theorem deep_eq (l : ℕ) : deep p g v l = p - v - (1+2*g) * back p g v l := by
  rw [back,mul_div_cancel₀ _ (by linarith),deep]
  rcases le_total (l+g) (p-v) with h | h
  · rw [min_eq_left h,max_eq_left (by linarith)]; ring
  · rw [min_eq_right h,max_eq_right (by linarith)]; ring

omit hvb in
theorem back_last (hp : 2 ≤ p) : back p g v (p-1) = 0 := by
  rw [back,max_eq_right,zero_div]
  rw [Nat.cast_sub (by omega)]
  push_cast
  linarith

omit hg hv in
theorem deep_one : deep p g v 1 = 1+g := by
  rw [deep,min_eq_left] <;> push_cast <;> linarith

omit hg hv hvb in
theorem deep_mono (l : ℕ) : deep p g v l ≤ deep p g v (l+1) :=
  min_le_min_right _ (by push_cast; linarith)

variable (hgp : (p : ℝ) ≤ 2*g)
include hgp

omit hg hv in
/-- Needed for the two weights of every fork to be defined and nonnegative. -/
theorem deep_gap {l : ℕ} (hl : l+2 < p + 1) : 1 < deep p g v (l+1) - (l-g) := by
  have : (l : ℝ) + 2 ≤ p := by exact_mod_cast (by omega : l+2 ≤ p)
  rw [deep,lt_sub_iff_add_lt]
  apply lt_min
  · push_cast; linarith
  · linarith

omit hv in
/-- This identity makes the masses of the corridor balance at every depth. -/
theorem masses {l : ℕ} (hl : l+2 < p) :
    (1 + back p g v (l+1)) * ((deep p g v (l+1) - (l-g)) / (deep p g v (l+2) - (l-g))) +
      back p g v (l+2) * (1 / (deep p g v (l+2) - (l-g))) = 1 + back p g v (l+2) := by
  have h₁ := deep_gap hvb hgp (l := l) (by omega)
  have h₂ := deep_mono (p := p) (g := g) (v := v) (l+1)
  have h₃ : deep p g v (l+2) - (l-g) ≠ 0 := by
    have : deep p g v (l+1) ≤ deep p g v (l+2) := h₂
    linarith
  rw [mul_one_div,mul_div_assoc',← add_div,div_eq_iff h₃]
  have h₄ := deep_eq (p := p) (v := v) hg (l+1)
  have h₅ := deep_eq (p := p) (v := v) hg (l+2)
  have hC : (1+2*g) ≠ 0 := by linarith
  -- either the return mass vanishes or the deep label offset is the outward edge of the band
  have h₆ : back p g v (l+1) * (deep p g v (l+1) - ((l+1 : ℕ)+g)) = 0 := by
    rcases le_total ((l+1 : ℕ)+g) (p-v) with h | h
    · rw [deep,min_eq_left h,sub_self,mul_zero]
    · rw [back,max_eq_right (by linarith),zero_div,zero_mul]
  have h₇ : back p g v (l+2) * (deep p g v (l+2) - ((l+2 : ℕ)+g)) = 0 := by
    rcases le_total ((l+2 : ℕ)+g) (p-v) with h | h
    · rw [deep,min_eq_left h,sub_self,mul_zero]
    · rw [back,max_eq_right (by linarith),zero_div,zero_mul]
  push_cast at h₆ h₇
  linear_combination h₆ - h₇ + h₄ - h₅

theorem outer_bal (hp : 2 ≤ p) (ψ : Node 1 → ℝ) :
    pair (fun e => ψ e.2 - ψ e.1) (outer p g v i δ) = ψ (pt p i δ p p) -
      (1 + back p g v 1) * ψ (pt p i δ 1 (1+g)) + back p g v 1 * ψ (pt p i δ 0 (-g)) := by
  let H : ℕ → ℝ := fun l => (1 + back p g v (l+1)) * ψ (pt p i δ (l+1) (deep p g v (l+1))) -
    back p g v (l+1) * ψ (pt p i δ l (l-g))
  have hs : ∀ l ∈ range (p-2), pair (fun e => ψ e.2 - ψ e.1)
      (fork (1 + back p g v (l+1)) ((deep p g v (l+1) - (l-g)) / (deep p g v (l+2) - (l-g)))
        (pt p i δ (l+1) (deep p g v (l+1))) (pt p i δ (l+2) (deep p g v (l+2))) (pt p i δ l (l-g)) +
      fork (back p g v (l+2)) (1 / (deep p g v (l+2) - (l-g)))
        (pt p i δ (l+1) ((l+1 : ℕ)-g)) (pt p i δ (l+2) (deep p g v (l+2))) (pt p i δ l (l-g))) =
      H (l+1) - H l := by
    intro l hl
    have h := masses hg hvb hgp (l := l) (by have := mem_range.mp hl; omega)
    rw [map_add,pair_fork,pair_fork]
    unfold H
    generalize (deep p g v (l+1) - (l-g)) / (deep p g v (l+2) - (l-g)) = x at *
    generalize 1 / (deep p g v (l+2) - (l-g)) = y at *
    dsimp only
    linear_combination (ψ (pt p i δ (l+2) (deep p g v (l+2))) - ψ (pt p i δ l (l-g))) * h
  rw [outer,map_add,map_sum,sum_congr rfl hs,sum_range_sub,pair_single]
  obtain ⟨r,rfl⟩ : ∃ r, p = r+2 := ⟨p-2,by omega⟩
  have h₀ := back_last hg hv hp
  have h₁ := deep_one hvb
  unfold H
  simp only [Nat.add_sub_cancel,show r+2-1 = r+1 by omega] at *
  rw [h₀,zero_add,h₁]
  simp
  ring

theorem outer_drift (hp : 2 ≤ p) (σ : Node 1 → ℝ) :
    pair (fun e => σ e.1 * (e.2.2 - e.1.2)) (outer p g v i δ) =
      σ (pt p i δ (p-1) (deep p g v (p-1))) * (δ * v) := by
  rw [outer,map_add,map_sum,sum_eq_zero,pair_single,zero_add]
  · have h := deep_eq (p := p) (v := v) hg (p-1)
    rw [back_last hg hv hp] at h
    simp only [pt,h]
    ring
  · intro l hl
    have h₁ := deep_gap hvb hgp (l := l) (by have := mem_range.mp hl; omega)
    have h₂ : deep p g v (l+1) ≤ deep p g v (l+2) := deep_mono (l+1)
    have h₃ : deep p g v (l+2) - (l-g) ≠ 0 := by linarith
    rw [map_add,pair_fork,pair_fork]
    simp only [pt]
    push_cast
    field_simp
    ring

omit hvb hgp in
/-- Used twice, for the count of the fine steps and for the count of the coarse moves. -/
theorem outer_count (hp : 2 ≤ p) (φ : Node 1 × Node 1 → ℝ) (r : ℝ)
    (h₁ : ∀ l s t, l+1 < p → φ (pt p i δ l s,pt p i δ (l+1) t) = r)
    (h₂ : ∀ l s t, l+1 < p → φ (pt p i δ (l+1) s,pt p i δ l t) = r)
    (h₃ : ∀ s t, φ (pt p i δ (p-1) s,pt p i δ p t) = 1) :
    pair φ (outer p g v i δ) = r * (p - 2 + 2 * ∑ l ∈ Ico 1 p, back p g v l - back p g v 1) + 1 := by
  obtain ⟨m,rfl⟩ : ∃ m, p = m+2 := ⟨p-2,by omega⟩
  have hb := back_last hg hv hp
  rw [outer,map_add,map_sum,pair_single,h₃,one_mul]
  congr 1
  have hs : ∀ l ∈ range (m+2-2), pair φ
      (fork (1 + back (m+2) g v (l+1)) ((deep (m+2) g v (l+1) - (l-g)) / (deep (m+2) g v (l+2) - (l-g)))
        (pt (m+2) i δ (l+1) (deep (m+2) g v (l+1))) (pt (m+2) i δ (l+2) (deep (m+2) g v (l+2)))
          (pt (m+2) i δ l (l-g)) +
      fork (back (m+2) g v (l+2)) (1 / (deep (m+2) g v (l+2) - (l-g)))
        (pt (m+2) i δ (l+1) ((l+1 : ℕ)-g)) (pt (m+2) i δ (l+2) (deep (m+2) g v (l+2)))
          (pt (m+2) i δ l (l-g))) =
      r * (1 + back (m+2) g v (l+1) + back (m+2) g v (l+2)) := by
    intro l hl
    have hl : l < m := by simpa using mem_range.mp hl
    rw [map_add,pair_fork,pair_fork,h₁ (l+1) _ _ (by omega),h₁ (l+1) _ _ (by omega),
      h₂ l _ _ (by omega),h₂ l _ _ (by omega)]
    ring
  rw [sum_congr rfl hs,← mul_sum]
  congr 1
  simp only [Nat.add_sub_cancel,show m+2-1 = m+1 by omega] at hb ⊢
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,
    sum_Ico_eq_sum_range,show m+2-1 = m+1 by omega]
  have e₁ := sum_range_succ (fun l => back (m+2) g v (1+l)) m
  have e₂ := sum_range_succ' (fun l => back (m+2) g v (1+l)) m
  simp only [add_comm 1] at e₁ e₂ ⊢
  rw [hb] at e₁
  simp only [zero_add,add_assoc,one_add_one_eq_two] at e₁ e₂
  push_cast
  linarith

omit hv in
/-- Collects what `Piece.reach` needs about a corridor. -/
theorem outer_piece (hp : 2 ≤ p) (hδ : δ = 1 ∨ δ = -1) (hi : 0 < i ∧ i < n) :
    Piece n p g (outer p g v i δ) ∧
      outer p g v i δ (pt p i δ (p-1) (deep p g v (p-1)),pt p i δ p p) ≠ 0 := by
  have hC : (0 : ℝ) < 1+2*g := by linarith
  -- all labels are in the band
  have hd (l : ℕ) (h₁ : 1 ≤ l) (hl : l < p) : |deep p g v l - l| ≤ g := by
    have h₂ : (1 : ℝ) ≤ l := by exact_mod_cast h₁
    have h₃ : (l : ℝ) ≤ p := by exact_mod_cast hl.le
    rw [abs_le]
    constructor
    · have : (l : ℝ)-g ≤ deep p g v l := le_min (by linarith) (by linarith)
      linarith
    · have : deep p g v l ≤ l+g := min_le_left _ _
      linarith
  have ha (l : ℕ) : |((l : ℝ) - g) - l| ≤ g := by
    rw [sub_sub_cancel_left,abs_neg,abs_of_nonneg (by linarith)]
  suffices h : Piece n p g (outer p g v i δ -
      Finsupp.single (pt p i δ (p-1) (deep p g v (p-1)),pt p i δ p p) 1) ∧
      Piece n p g (Finsupp.single (pt p i δ (p-1) (deep p g v (p-1)),pt p i δ p p) 1) by
    rw [← sub_add_cancel (outer p g v i δ)
      (Finsupp.single (pt p i δ (p-1) (deep p g v (p-1)),pt p i δ p p) 1)]
    exact ⟨h.1.add h.2,right_ne h.1.pos h.2.pos (by simp)⟩
  constructor
  · unfold outer
    rw [add_sub_cancel_right]
    refine .sum fun l hl => ?_
    have hl : l+2 < p := by have := mem_range.mp hl; omega
    have h₁ := deep_gap hvb hgp (l := l) (by omega)
    have h₂ : deep p g v (l+1) ≤ deep p g v (l+2) := deep_mono (l+1)
    have h₃ : 0 < deep p g v (l+2) - (l-g) := by linarith
    have b₁ := back_nonneg (p := p) (v := v) hg (l+1)
    have b₂ := back_nonneg (p := p) (v := v) hg (l+2)
    have t₁ : (deep p g v (l+1) - (l-g)) / (deep p g v (l+2) - (l-g)) ≤ 1 := by
      rw [div_le_one h₃]; linarith
    have t₂ : 1 / (deep p g v (l+2) - (l-g)) ≤ 1 := by rw [div_le_one h₃]; linarith
    have t₃ : 0 ≤ (deep p g v (l+1) - (l-g)) / (deep p g v (l+2) - (l-g)) :=
      div_nonneg (by linarith) h₃.le
    have t₄ : 0 ≤ 1 / (deep p g v (l+2) - (l-g)) := by positivity
    have g₁ := pt_good hp hδ hi (by omega) (hd (l+1) (by omega) (by omega))
    have g₂ := pt_good hp hδ hi (by omega) (hd (l+2) (by omega) (by omega))
    have g₃ := pt_good hp hδ hi (by omega) (ha l)
    have g₄ := pt_good hp hδ hi (by omega) (ha (l+1))
    refine .add (.add (.single (mul_nonneg (by linarith) t₃) (pt_out hp hδ hi (by omega) _ _) g₁ g₂
        (pt_flat hδ (by omega) (by omega) _ _))
      (.single (mul_nonneg (by linarith) (by linarith)) (pt_back hp hδ hi (by omega) _ _) g₁ g₃
        (pt_label hδ (by linarith))))
      (.add (.single (mul_nonneg b₂ t₄) (pt_out hp hδ hi (by omega) _ _) g₄ g₂
        (pt_flat hδ (by omega) (by omega) _ _))
      (.single (mul_nonneg b₂ (by linarith)) (pt_back hp hδ hi (by omega) _ _) g₄ g₃
        (pt_label hδ (by push_cast; linarith))))
  · have h := pt_out hp hδ hi (l := p-1) (by omega) (deep p g v (p-1)) p
    rw [Nat.sub_add_cancel (by omega)] at h
    have hf := pt_flat (p := p) hδ (i := i) (l := p-1) (by omega) (by omega) (deep p g v (p-1)) p
    rw [Nat.sub_add_cancel (by omega)] at hf
    refine .single zero_le_one h (pt_good (l := p-1) hp hδ hi (by omega) (hd (p-1) (by omega) (by omega))) ?_ hf
    rw [pt_end,sub_self,mul_zero]
    constructor
    · simp only [hub,Matrix.cons_val_zero]
      push_cast
      simp
      linarith
    · intro _
      simp [hub]

end Outer

end
end Net

end CoarseMoveCountTradeableVolatilitySynthesis
