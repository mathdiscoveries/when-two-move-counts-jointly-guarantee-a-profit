/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.ProgramNet
public import CoarseMoveCountTradeableVolatilitySynthesis.LocalGap

/-!
# Lower bounds for the cost of a net

Holding a position linear in one reference turns the quadratic variation of that reference into
profit. In terms of nets, the label drift weighted by such a position is at least a fixed multiple of
the count, up to a constant that does not depend on the net. The multiple is positive when the
spacing exceeds twice the cost.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

namespace Net
open scoped Classical
noncomputable section

variable {L M y : ℕ} {q : Fin (L+1) → ℕ} {g b B : ℝ} {F : Arcs L} {α : Node L →₀ ℝ}

/-- Controls the boundary terms when a function of the nodes is summed over a net. -/
theorem IsNet.change (h : IsNet M q g F α) (h₁ : pair (fun _ => 1) α = 1) {ψ : Node L → ℝ}
    (hs : ∀ u, α u ≠ 0 → ψ u ≤ B) (ht : ∀ e, F e ≠ 0 → ¬ Inside M e.2 → -B ≤ ψ e.2) :
    -(2*B) ≤ pair (fun e => ψ e.2 - ψ e.1) F := by
  have hin := h.bal (fun u => if Inside M u then ψ u else 0) (fun u hu => ite_eq_right hu)
  have hm := h.bal (fun u => if Inside M u then 1 else 0) (fun u hu => ite_eq_right hu)
  have h₂ : pair (fun u => if Inside M u then ψ u else 0) α ≤ B := by
    rw [← mul_one B,← h₁,← pair_mul]
    apply pair_mono h.src
    intro u hu
    rw [ite_eq_left (h.init u hu).1,mul_one]
    exact hs u hu
  have h₃ : pair (fun u => if Inside M u then (1 : ℝ) else 0) α = 1 :=
    (pair_congr fun u hu => ite_eq_left (h.init u hu).1).trans h₁
  rw [h₃] at hm
  have h₄ : -B * pair (fun e => 1 - (if Inside M e.2 then (1 : ℝ) else 0)) F ≤
      pair (fun e => ψ e.2 - (if Inside M e.2 then ψ e.2 else 0)) F := by
    rw [← pair_mul]
    apply pair_mono h.pos
    intro e he
    by_cases hi : Inside M e.2
    · simp [hi]
    · simpa [hi] using ht e he hi
  have h₅ : pair (fun e => 1 - (if Inside M e.2 then (1 : ℝ) else 0)) F = 1 := by
    have : pair (fun e => 1 - (if Inside M e.2 then (1 : ℝ) else 0)) F =
        -pair (fun e => (if Inside M e.2 then (1 : ℝ) else 0) - if Inside M e.1 then 1 else 0) F := by
      rw [← neg_one_mul,← pair_mul]
      apply pair_congr
      intro e he
      rw [ite_eq_left (show Inside M e.1 from (h.move e he).1)]
      ring
    rw [this]
    linarith
  rw [h₅] at h₄
  have h₆ : pair (fun e => ψ e.2 - ψ e.1) F =
      pair (fun e => ψ e.2 - (if Inside M e.2 then ψ e.2 else 0)) F +
      pair (fun e => (if Inside M e.2 then ψ e.2 else 0) - if Inside M e.1 then ψ e.1 else 0) F := by
    rw [← pair_add]
    apply pair_congr
    intro e he
    rw [ite_eq_left (show Inside M e.1 from (h.move e he).1)]
    ring
  rw [h₆]
  linarith

/-- The net form of the quadratic identity in Section 6, for the position proportional to `M - 2 r`
at the reference `r` of index `i`. -/
theorem IsNet.growth (h : IsNet M q g F α) (h₁ : pair (fun _ => 1) α = 1) (hq : q 0 = 1)
    (hp : ∀ i, 0 < q i) (hv : ∀ e, F e ≠ 0 → Valid q e.1.1) (i : Fin (L+1))
    (hi : 2 * q i < M) (hdv : q i ∣ M)
    (hr : ∀ e, F e ≠ 0 → 0 < e.1.1 i ∧ e.1.1 i < M)
    (hr' : ∀ u, α u ≠ 0 → 0 < u.1 i ∧ u.1 i < M) (hb : CostLe F b) :
    (q i : ℝ) * (q i - 2*g) * count i F - 2 * (M * (M+g) + M^2) ≤ (M - 2 * q i) * b := by
  have hM : (0 : ℝ) < M - 2 * q i := by
    have : (2 : ℝ) * q i < M := by exact_mod_cast hi
    linarith
  have hM' : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  let H : Node L → ℝ := fun u => M - 2 * u.1 i
  let σ : Node L → ℝ := fun u => if |H u| ≤ M - 2 * q i then H u / (M - 2 * q i) else 0
  have hσ (u) : |σ u| ≤ 1 := by
    unfold σ
    split
    next hh => rwa [abs_div,abs_of_pos hM,div_le_one hM]
    next => simp
  have hHb : ∀ e, F e ≠ 0 → σ e.1 = H e.1 / (M - 2 * q i) := by
    intro e he
    apply ite_eq_left
    obtain ⟨h₁,h₂⟩ := hr e he
    have hd := (hv e he i).1
    have h₃ := Int.le_of_dvd h₁ hd
    have h₄ := Int.le_of_dvd (sub_pos.mpr h₂) (dvd_sub (Int.natCast_dvd_natCast.mpr hdv) hd)
    have h₃ : (q i : ℝ) ≤ e.1.1 i := by exact_mod_cast h₃
    have h₄ : (q i : ℝ) ≤ M - e.1.1 i := by exact_mod_cast h₄
    unfold H
    rw [abs_le]
    constructor <;> linarith
  let ψ : Node L → ℝ := fun u => H u * u.2 + (u.1 i : ℝ)^2
  have hψ (u : Node L) (h₂ : 0 ≤ u.1 i ∧ u.1 i ≤ M) (h₃ : 0 ≤ u.1 0 ∧ u.1 0 ≤ M) (h₄ : Good M g u) :
      |ψ u| ≤ M * (M+g) + M^2 := by
    have a₁ : (0 : ℝ) ≤ u.1 i := by exact_mod_cast h₂.1
    have a₂ : (u.1 i : ℝ) ≤ M := by exact_mod_cast h₂.2
    have a₃ : (0 : ℝ) ≤ u.1 0 := by exact_mod_cast h₃.1
    have a₄ : (u.1 0 : ℝ) ≤ M := by exact_mod_cast h₃.2
    have a₅ := abs_le.mp h₄.1
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      apply mul_le_mul _ _ (abs_nonneg _) hM'
      · unfold H; rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
    · rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ a₁ a₂ 2
  have hc := h.change h₁ (ψ := ψ) (B := M * (M+g) + M^2)
    (fun u hu => by
      have h₂ := (h.init u hu).1
      have h₃ := hr' u hu
      exact (le_abs_self _).trans (hψ u ⟨h₃.1.le,h₃.2.le⟩ ⟨h₂.1.le,h₂.2.le⟩ (h.init u hu).2))
    (fun e he _ => by
      have h₂ := h.move e he
      obtain ⟨hm,hrf⟩ := move_price hq h₂
      have h₃ := hr e he
      have h₀ : 0 ≤ e.2.1 0 ∧ e.2.1 0 ≤ M := by have := h₂.1; omega
      refine (neg_le_neg (hψ e.2 ?_ h₀ (h.good e he).2)).trans (neg_abs_le _)
      rw [hrf i]
      split
      · exact h₀
      · exact ⟨h₃.1.le,h₃.2.le⟩)
  have hcost := hb σ hσ
  have hstep : (q i : ℝ) * (q i - 2*g) * count i F + pair (fun e => ψ e.2 - ψ e.1) F ≤
      (M - 2 * q i) * pair (fun e => σ e.1 * (e.2.2 - e.1.2)) F := by
    rw [count,← pair_mul,← pair_add,← pair_mul]
    apply pair_mono h.pos
    intro e he
    rw [hHb e he,← mul_assoc,mul_div_cancel₀ _ hM.ne']
    have hj := jump hq hp (hv e he) (h.move e he) i
    have hrf := (move_price hq (h.move e he)).2 i
    have hgd := abs_le.mp (h.good e he).2.1
    by_cases hh : e.1.1 i = e.2.1 i
    · simp only [hh,ne_eq,not_true_eq_false,ite_false,mul_zero,ψ,H]
      linarith
    · rw [ite_eq_left hh] at hj
      rw [ite_eq_left hh,mul_one]
      have hp' : e.2.1 i = e.2.1 0 := by
        rw [hrf]
        split
        · rfl
        next hn => exact absurd (hrf.trans (ite_eq_right hn)).symm hh
      rw [← hp'] at hgd
      have hq' : (0 : ℝ) < q i := by exact_mod_cast hp i
      have hj' : ((e.2.1 i : ℝ) - e.1.1 i = q i) ∨ ((e.2.1 i : ℝ) - e.1.1 i = -q i) := by
        rcases abs_choice (e.2.1 i - e.1.1 i) with hc | hc <;> rw [hc] at hj
        · left; exact_mod_cast hj
        · right
          have : e.2.1 i - e.1.1 i = -(q i : ℤ) := by omega
          exact_mod_cast this
      simp only [ψ,H]
      rcases hj' with hj' | hj'
      · have : (e.1.1 i : ℝ) = e.2.1 i - q i := by linarith
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_left hgd.1 hq'.le]
      · have : (e.1.1 i : ℝ) = e.2.1 i + q i := by linarith
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_left hgd.2 hq'.le]
  have := mul_le_mul_of_nonneg_left hcost hM.le
  linarith

end
end Net

end CoarseMoveCountTradeableVolatilitySynthesis
