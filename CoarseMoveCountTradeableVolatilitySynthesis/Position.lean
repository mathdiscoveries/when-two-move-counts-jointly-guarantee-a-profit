/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Net

/-!
# Cost bounds from one position

A position that depends only on the current references bounds the cost of every net from below. Each
arc contributes the cash received minus the band cost of the change of position, and settlement
contributes the position times the final price.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

namespace Net
open scoped Classical
noncomputable section

variable {L M y : ℕ} {q : Fin (L+1) → ℕ} {g b S : ℝ} {F : Arcs L} {α : Node L →₀ ℝ}

/-- The cash flow of the position `H` on one arc, with the worst label for a trade. -/
def cash (M : ℕ) (g : ℝ) (H : (Fin (L+1) → ℤ) → ℝ) (e : Node L × Node L) : ℝ :=
  if Inside M e.2 then -((H e.2.1 - H e.1.1) * e.2.1 0) - g * |H e.2.1 - H e.1.1|
  else H e.1.1 * e.2.1 0

theorem IsNet.position (h : IsNet M q g F α) (hs : ∀ u, α u ≠ 0 → u.1 = fun _ => (y : ℤ))
    (h₁ : pair (fun _ => 1) α = 1) (hb : CostLe F b) (hS : 0 < S) (H : (Fin (L+1) → ℤ) → ℝ)
    (hH : ∀ e, F e ≠ 0 → |H e.1.1| ≤ S) :
    pair (cash M g H) F - H (fun _ => y) * y - g * |H fun _ => y| ≤ S * b := by
  let σ : Node L → ℝ := fun u => if |H u.1| ≤ S then H u.1 / S else 0
  have hσ (u) : |σ u| ≤ 1 := by
    unfold σ
    split
    next hh => rwa [abs_div,abs_of_pos hS,div_le_one hS]
    next => simp
  let ψ : Node L → ℝ := fun u => if Inside M u then H u.1 * u.2 else 0
  have h₂ := h.bal ψ fun u hu => ite_eq_right hu
  have h₃ : pair ψ α ≤ H (fun _ => y) * y + g * |H fun _ => y| := by
    rw [← mul_one (H (fun _ => y) * y + g * |H fun _ => y|),← h₁,← pair_mul]
    apply pair_mono h.src
    intro u hu
    obtain ⟨hi,hg,_⟩ := h.init u hu
    have hu' := hs u hu
    rw [show ψ u = H u.1 * u.2 from ite_eq_left hi]
    rw [hu'] at hg ⊢
    have : H (fun _ => (y : ℤ)) * (u.2 - y) ≤ |H fun _ => (y : ℤ)| * g := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa using hg) (abs_nonneg _)
    linarith
  have h₄ : pair (fun e => cash M g H e + (ψ e.2 - ψ e.1)) F ≤
      S * pair (fun e => σ e.1 * (e.2.2 - e.1.2)) F := by
    rw [← pair_mul]
    apply pair_mono h.pos
    intro e he
    have hσe : S * (σ e.1 * (e.2.2 - e.1.2)) = H e.1.1 * (e.2.2 - e.1.2) := by
      rw [show σ e.1 = H e.1.1 / S from ite_eq_left (hH e he),← mul_assoc,mul_div_cancel₀ _ hS.ne']
    rw [hσe,show ψ e.1 = H e.1.1 * e.1.2 from ite_eq_left (h.move e he).1]
    obtain ⟨hg,ht⟩ := (h.good e he).2
    unfold cash ψ
    by_cases hi : Inside M e.2
    · rw [ite_eq_left hi,ite_eq_left hi]
      have : (H e.2.1 - H e.1.1) * (e.2.2 - e.2.1 0) ≤ |H e.2.1 - H e.1.1| * g := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hg (abs_nonneg _)
      linarith
    · rw [ite_eq_right hi,ite_eq_right hi,ht hi]
      linarith
  rw [pair_add] at h₄
  have := mul_le_mul_of_nonneg_left (hb σ hσ) hS.le
  linarith

/-- Reduces a bound for the whole net to an inequality on each arc. -/
theorem IsNet.potential (h : IsNet M q g F α) (hs : ∀ u, α u ≠ 0 → u.1 = fun _ => (y : ℤ))
    (h₁ : pair (fun _ => 1) α = 1) {κ : Node L × Node L → ℝ} (Φ : (Fin (L+1) → ℤ) → ℝ)
    (l : Fin (L+1) → ℝ)
    (hκ : ∀ e, F e ≠ 0 → (if Inside M e.2 then Φ e.2.1 else 0) - Φ e.1.1 +
      ∑ i, l i * (if e.1.1 i ≠ e.2.1 i then 1 else 0) ≤ κ e) :
    -Φ (fun _ => y) + ∑ i, l i * count i F ≤ pair κ F := by
  have h₂ := h.bal (fun u => if Inside M u then Φ u.1 else 0) fun u hu => ite_eq_right hu
  have h₃ : pair (fun u => if Inside M u then Φ u.1 else 0) α = Φ fun _ => y := by
    rw [← mul_one (Φ fun _ => y),← h₁,← pair_mul]
    apply pair_congr
    intro u hu
    rw [ite_eq_left (h.init u hu).1,hs u hu,mul_one]
  have h₄ : ∑ i, l i * count i F =
      pair (fun e => ∑ i, l i * (if e.1.1 i ≠ e.2.1 i then 1 else 0)) F := by
    simp only [pair_eq,count,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun e _ => by ring
  rw [h₄,show -Φ (fun _ => y) =
    pair (fun e : Node L × Node L => (if Inside M e.2 then Φ e.2.1 else 0) -
      if Inside M e.1 then Φ e.1.1 else 0) F by linarith,← pair_add]
  apply pair_mono h.pos
  intro e he
  rw [ite_eq_left (show Inside M e.1 from (h.move e he).1)]
  exact hκ e he

end
end Net

end CoarseMoveCountTradeableVolatilitySynthesis
