/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Refine

/-!
# Splitting a net along a closed set of nodes

A set of nodes that contains the initial masses and is closed under positive arcs is also closed
backwards, by balance. The arcs inside and outside such a set form two nets, and the cost splits.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

namespace Net
open scoped Classical
noncomputable section

variable {L M : ℕ} {q : Fin (L+1) → ℕ} {g b : ℝ} {F G : Arcs L} {α : Node L →₀ ℝ}

/-- The balance argument of Section 4 for the part that carries the initial masses. -/
theorem IsNet.closed (h : IsNet M q g F α) {C : Node L → Prop} (hα : ∀ u, α u ≠ 0 → C u)
    (hC : ∀ e, F e ≠ 0 → C e.1 → C e.2) : ∀ e, F e ≠ 0 → ¬ C e.1 → ¬ C e.2 ∧ Inside M e.2 := by
  let ψ : Node L → ℝ := fun u => if ¬ C u ∧ Inside M u then 1 else 0
  have hb := h.bal ψ fun u hu => ite_eq_right fun h => hu h.2
  rw [show pair ψ α = 0 from pair_eq_zero fun u hu => ite_eq_right fun h => h.1 (hα u hu),
    add_zero] at hb
  intro e he hn
  by_contra hn'
  have hneg : ∀ e, F e ≠ 0 → 0 ≤ ψ e.1 - ψ e.2 := by
    intro e he
    have hi := (h.move e he).1
    by_cases h₁ : C e.1
    · simp [ψ,h₁,hC e he h₁]
    · have : ψ e.1 = 1 := ite_eq_left ⟨h₁,hi⟩
      rw [this]
      unfold ψ
      split <;> norm_num
  have hp := pair_pos h.pos hneg he (by
    rw [show ψ e.1 = 1 from ite_eq_left ⟨hn,(h.move e he).1⟩,show ψ e.2 = 0 from ite_eq_right hn']
    norm_num)
  have : pair (fun e => ψ e.1 - ψ e.2) F = -pair (fun e => ψ e.2 - ψ e.1) F := by
    rw [pair_sub,pair_sub]; ring
  rw [this,hb,neg_zero] at hp
  exact lt_irrefl _ hp

theorem pair_filter {A : Type} (C : A → Prop) [DecidablePred C] (φ : A → ℝ) (F : A →₀ ℝ) :
    pair φ (F.filter C) = pair (fun a => if C a then φ a else 0) F := by
  rw [pair_on φ _ (s := F.support) (by rw [Finsupp.support_filter]; exact filter_subset _ _),pair_eq]
  apply sum_congr rfl
  intro a _
  rw [Finsupp.filter_apply]
  split <;> simp

theorem filter_ne {A : Type} {C : A → Prop} [DecidablePred C] {F : A →₀ ℝ} {a} (h : F.filter C a ≠ 0) :
    C a ∧ F a ≠ 0 := by
  rw [Finsupp.filter_apply] at h
  by_cases hC : C a
  · exact ⟨hC,by simpa [hC] using h⟩
  · simp [hC] at h

theorem ne_filter {A : Type} {C : A → Prop} [DecidablePred C] {F : A →₀ ℝ} {a} (hC : C a) (h : F a ≠ 0) :
    F.filter C a ≠ 0 := by rwa [Finsupp.filter_apply,ite_eq_left hC]

/-- Used to treat the reachable part and each circulation as nets of their own. -/
theorem IsNet.filter (h : IsNet M q g F α) (C : Node L → Prop) [DecidablePred C]
    (hC : ∀ e, F e ≠ 0 → (C e.1 ↔ C e.2)) :
    IsNet M q g (F.filter fun e => C e.1) (α.filter C) where
  pos e := by rw [Finsupp.filter_apply]; split; exacts [h.pos e,le_rfl]
  src e := by rw [Finsupp.filter_apply]; split; exacts [h.src e,le_rfl]
  move e he := h.move e (filter_ne he).2
  good e he := h.good e (filter_ne he).2
  init e he := h.init e (filter_ne he).2
  bal ψ hψ := by
    have he := h.bal (fun u => if C u then ψ u else 0) (fun u hu => by rw [hψ u hu,ite_self])
    rw [pair_filter,pair_filter]
    refine Eq.trans ?_ he
    congr 1
    apply pair_congr
    intro e he
    simp only [← hC e he]
    split <;> simp

theorem filter_split {A : Type} (C : A → Prop) [DecidablePred C] (F : A →₀ ℝ) :
    F.filter C + F.filter (fun a => ¬ C a) = F := Finsupp.filter_add_filter_not F C

/-- Used to replace an arbitrary cost bound by the exact cost. -/
theorem best_sign (F : Arcs L) : ∃ σ : Node L → ℝ, (∀ u, |σ u| ≤ 1) ∧
    CostLe F (pair (fun e => σ e.1 * (e.2.2 - e.1.2)) F) := by
  let D := fun u => ∑ e ∈ F.support with e.1 = u, F e * (e.2.2 - e.1.2)
  let σ : Node L → ℝ := fun u => SignType.sign (D u)
  have hσ (u) : |σ u| ≤ 1 := by
    unfold σ
    rcases lt_trichotomy (D u) 0 with h | h | h <;> simp [h]
  have he (τ : Node L → ℝ) : pair (fun e => τ e.1 * (e.2.2 - e.1.2)) F =
      ∑ u ∈ F.support.image Prod.fst, τ u * D u := by
    rw [pair_eq,← sum_fiberwise_of_maps_to (g := Prod.fst) (fun e he => mem_image_of_mem _ he)]
    apply sum_congr rfl
    intro u _
    rw [mul_sum]
    apply sum_congr rfl
    intro e he
    rw [← (mem_filter.mp he).2]
    ring
  refine ⟨σ,hσ,fun τ hτ => ?_⟩
  rw [he,he]
  apply sum_le_sum
  intro u _
  have : σ u * D u = |D u| := sign_mul_self _
  rw [this]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hτ u)

/-- Used when a net is divided into two parts along a set of starting nodes. -/
theorem CostLe.split (h : CostLe F b) (C : Node L → Prop) [DecidablePred C] :
    ∃ b₁ b₂, CostLe (F.filter fun e => C e.1) b₁ ∧ CostLe (F.filter fun e => ¬ C e.1) b₂ ∧
      b₁ + b₂ ≤ b := by
  obtain ⟨σ,hσ,h₁⟩ := best_sign (F.filter fun e => C e.1)
  obtain ⟨τ,hτ,h₂⟩ := best_sign (F.filter fun e => ¬ C e.1)
  refine ⟨_,_,h₁,h₂,?_⟩
  refine le_trans (le_of_eq ?_) (h (fun u => if C u then σ u else τ u)
    (fun u => by split; exacts [hσ u,hτ u]))
  rw [pair_filter,pair_filter,← pair_add]
  apply pair_congr
  intro e _
  by_cases hC : C e.1 <;> simp [hC]

/-- One step along a positive arc. -/
def Arc (F : Arcs L) (u v : Node L) : Prop := F (u,v) ≠ 0

/-- The strong connectivity of the unreachable components in Section 4. -/
theorem IsNet.back (h : IsNet M q g F 0) {u v : Node L} (hr : Relation.ReflTransGen (Arc F) u v) :
    Relation.ReflTransGen (Arc F) v u := by
  have hs (a b : Node L) (hab : Arc F a b) : Relation.ReflTransGen (Arc F) b a := by
    by_contra hn
    have := h.closed (C := Relation.ReflTransGen (Arc F) b) (fun u hu => absurd rfl hu)
      (fun e he hp => hp.tail he) (a,b) hab hn
    exact this.1 .refl
  induction hr with
  | refl => exact .refl
  | tail _ hab ih => exact (hs _ _ hab).trans ih

/-- Used to keep a circulation away from settlement when it is translated. -/
theorem IsNet.inside (h : IsNet M q g F 0) {e} (he : F e ≠ 0) : Inside M e.2 :=
  (h.closed (C := fun _ => False) (fun _ hu => absurd rfl hu) (fun _ _ => id) e he id).2

theorem IsNet.bal_zero (h : IsNet M q g F 0) (ψ : Node L → ℝ) :
    pair (fun e => ψ e.2 - ψ e.1) F = 0 := by
  have := h.bal (fun u => if Inside M u then ψ u else 0) (fun u hu => ite_eq_right hu)
  rw [map_zero,add_zero] at this
  rw [← this]
  apply pair_congr
  intro e he
  rw [ite_eq_left (h.inside he),ite_eq_left (show Inside M e.1 from (h.move e he).1)]

end
end Net

end CoarseMoveCountTradeableVolatilitySynthesis
