/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.LocalGap

/-!
# Translating a circulation

If only the references up to index `j` change, a circulation can be moved by a common multiple of
their scales, with all coarser references set to the starting price. Counts, costs and
accessibility are preserved.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

namespace Net
open scoped Classical
noncomputable section

variable {L M : ℕ} {q : Fin (L+1) → ℕ} {g b : ℝ} {G : Arcs L} {j : Fin (L+1)} {τ y : ℤ}

/-- Translation of one node. -/
def slide (j : Fin (L+1)) (τ y : ℤ) (u : Node L) : Node L :=
  (fun i => if i ≤ j then u.1 i + τ else y,u.2 + τ)

theorem slide_zero (u : Node L) : (slide j τ y u).1 0 = u.1 0 + τ := by simp [slide]

/-- Translation of all arcs. -/
def shift (j : Fin (L+1)) (τ y : ℤ) (G : Arcs L) : Arcs L :=
  G.mapDomain (Prod.map (slide j τ y) (slide j τ y))

theorem pair_shift (φ : Node L × Node L → ℝ) :
    pair φ (shift j τ y G) = pair (fun e => φ (slide j τ y e.1,slide j τ y e.2)) G := by
  rw [pair,shift,Finsupp.linearCombination_mapDomain]
  rfl

theorem shift_ne {a} (h : shift j τ y G a ≠ 0) :
    ∃ e, G e ≠ 0 ∧ a = (slide j τ y e.1,slide j τ y e.2) := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr h))
  exact ⟨e,Finsupp.mem_support_iff.mp he,rfl⟩

theorem shift_apply (a) : shift j τ y G a =
    pair (fun e => if (slide j τ y e.1,slide j τ y e.2) = a then 1 else 0) G := by
  rw [shift,Finsupp.mapDomain,Finsupp.sum_apply]
  simp only [Finsupp.single_apply]
  rw [pair_eq]
  exact sum_congr rfl fun e _ => by rw [mul_ite,mul_one,mul_zero]; rfl

theorem ne_shift (hG : ∀ e, 0 ≤ G e) {e} (he : G e ≠ 0) :
    shift j τ y G (slide j τ y e.1,slide j τ y e.2) ≠ 0 := by
  rw [shift_apply]
  exact (pair_pos hG (fun _ _ => by split <;> norm_num) he (by simp)).ne'

theorem IsNet.shift (h : IsNet M q g G 0) (hq : q 0 = 1) (hτ : ∀ i ≤ j, (q i : ℤ) ∣ τ)
    (hin : ∀ e, G e ≠ 0 → Inside M (slide j τ y e.1) ∧ Inside M (slide j τ y e.2))
    (hup : ∀ e, G e ≠ 0 → ∀ i, j < i → (q i : ℤ) ∣ e.2.1 0 + τ → e.2.1 0 + τ = y) :
    IsNet M q g (Net.shift j τ y G) 0 := by
  have h₀ (u : Node L) : (slide j τ y u).1 0 = u.1 0 + τ := slide_zero u
  have hg (u : Node L) (hu : Good M g u) (hi : Inside M (slide j τ y u)) :
      Good M g (slide j τ y u) := by
    refine ⟨?_,fun hn => absurd hi hn⟩
    rw [h₀]
    simp only [slide]
    push_cast
    rw [add_sub_add_right_eq_sub]
    exact hu.1
  refine ⟨fun a => ?_,fun _ => le_rfl,fun a ha => ?_,fun a ha => ?_,fun _ hu => absurd rfl hu,
    fun ψ hψ => ?_⟩
  · rw [shift_apply]
    exact pair_nonneg h.pos fun _ _ => by split <;> norm_num
  · obtain ⟨e,he,rfl⟩ := shift_ne ha
    obtain ⟨hm,hr⟩ := move_price hq (h.move e he)
    have hv : (slide j τ y e.2).1 =
        nextReferences q (slide j τ y e.1).1 ((slide j τ y e.2).1 0) := by
      funext i
      rw [nextReferences,h₀]
      by_cases hi : i ≤ j
      · simp only [slide,ite_eq_left hi]
        rw [hr i]
        simp only [dvd_add_left (hτ i hi)]
        split <;> rfl
      · simp only [slide,ite_eq_right hi]
        split
        next hd => exact (hup e he i (lt_of_not_ge hi) hd).symm
        next => rfl
    refine ⟨(hin e he).1,?_⟩
    dsimp only
    rcases hm with hm | hm
    · left
      rwa [h₀ e.2,hm,show e.1.1 0 + 1 + τ = (slide j τ y e.1).1 0 + 1 by rw [h₀]; ring] at hv
    · right
      rwa [h₀ e.2,hm,show e.1.1 0 - 1 + τ = (slide j τ y e.1).1 0 - 1 by rw [h₀]; ring] at hv
  · obtain ⟨e,he,rfl⟩ := shift_ne ha
    exact ⟨hg _ (h.good e he).1 (hin e he).1,hg _ (h.good e he).2 (hin e he).2⟩
  · rw [pair_shift,map_zero,add_zero]
    exact h.bal_zero fun u => ψ (slide j τ y u)

theorem CostLe.shift (h : CostLe G b) : CostLe (Net.shift j τ y G) b := by
  intro σ hσ
  rw [pair_shift]
  refine le_trans (le_of_eq ?_) (h (fun u => σ (slide j τ y u)) fun u => hσ _)
  apply pair_congr
  intro e _
  simp only [slide]
  ring

theorem count_shift (hj : ∀ i, j < i → count i G = 0) (i) :
    count i (Net.shift j τ y G) = count i G := by
  rw [show count i (Net.shift j τ y G) = _ from pair_shift _]
  by_cases hi : i ≤ j
  · simp only [slide,ite_eq_left hi,ne_eq,add_left_inj]
    rfl
  · rw [hj i (lt_of_not_ge hi)]
    exact pair_eq_zero fun e _ => by simp [slide,hi]

theorem From.shift (hG : ∀ e, 0 ≤ G e) {o : Node L} (h : From G o) :
    From (Net.shift j τ y G) (slide j τ y o) := by
  intro p hp hs a ha
  obtain ⟨e,he,rfl⟩ := shift_ne ha
  exact h (fun u => p (slide j τ y u)) hp (fun e he => hs _ (ne_shift hG he)) e he

end
end Net

end CoarseMoveCountTradeableVolatilitySynthesis
