/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Split

/-!
# Counts of circulations

On one arc the travel at a fine scale pays for the travel at a coarser scale and for the change
of the distance between the two references. Around a circulation the distances cancel.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

namespace Net
open scoped Classical
noncomputable section

variable {L M : ℕ} {q : Fin (L+1) → ℕ} {g : ℝ} {G : Arcs L} {v w : Fin (L+1) → ℤ}

/-- Used to turn changes of a reference into travel in the local gap inequality. -/
theorem jump (hq : q 0 = 1) (hp : ∀ i, 0 < q i) (hv : Valid q v) (h : IsMove M q v w) (i) :
    |w i - v i| = if v i ≠ w i then (q i : ℤ) else 0 := by
  obtain ⟨hm,hr⟩ := move_price (e := ((v,0),(w,0))) hq h
  dsimp only at hm hr
  by_cases he : v i = w i
  · simp [he]
  rw [ite_eq_left he]
  have hd : (q i : ℤ) ∣ w 0 := by
    by_contra hn
    exact he (by rw [hr i,ite_eq_right hn])
  have hw : w i = w 0 := by rw [hr i,ite_eq_left hd]
  have hs := hp i
  have hn := abs_lt.mp (hv i).2
  rcases lt_or_gt_of_ne he with hl | hl
  · have := Int.le_of_dvd (sub_pos.mpr hl) (dvd_sub (hw ▸ hd) (hv i).1)
    rw [abs_of_pos (sub_pos.mpr hl)]
    omega
  · have := Int.le_of_dvd (sub_pos.mpr hl) (dvd_sub (hv i).1 (hw ▸ hd))
    rw [abs_of_neg (sub_neg.mpr hl)]
    omega

theorem local_gap (hq : q 0 = 1) (hp : ∀ i, 0 < q i) (hv : Valid q v) (h : IsMove M q v w)
    {i j} (hij : q i ∣ q j) :
    |w i - w j| - |v i - v j| ≤
      (q i : ℤ) * (if v i ≠ w i then 1 else 0) - q j * (if v j ≠ w j then 1 else 0) := by
  have hi := jump hq hp hv h i
  have hj := jump hq hp hv h j
  rw [mul_ite,mul_ite,mul_one,mul_one,mul_zero,mul_zero,← hi,← hj]
  have hr := (move_price (e := ((v,0),(w,0))) hq h).2
  dsimp only at hr
  by_cases hd : (q j : ℤ) ∣ w 0
  · have h₁ : w j = w 0 := by rw [hr j,ite_eq_left hd]
    have h₂ : w i = w 0 := by
      rw [hr i,ite_eq_left (dvd_trans (Int.natCast_dvd_natCast.mpr hij) hd)]
    rw [h₁,h₂,sub_self,abs_zero]
    have := abs_sub_le (w 0) (v i) (v j)
    linarith
  · have h₁ : w j = v j := by rw [hr j,ite_eq_right hd]
    rw [h₁,sub_self,abs_zero]
    have := abs_sub_le (w i) (v i) (v j)
    linarith

theorem count_nonneg (hG : ∀ e, 0 ≤ G e) (i) : 0 ≤ count i G :=
  pair_nonneg hG fun _ _ => by split <;> norm_num

theorem count_nested (h : IsNet M q g G 0) (hq : q 0 = 1) (hp : ∀ i, 0 < q i)
    (hv : ∀ e, G e ≠ 0 → Valid q e.1.1) {i j} (hij : q i ∣ q j) :
    (q j : ℝ) * count j G ≤ q i * count i G := by
  rw [← sub_nonneg,count,count,← pair_mul,← pair_mul,← pair_sub]
  refine (h.bal_zero (fun u => ((|u.1 i - u.1 j| : ℤ) : ℝ))).symm.le.trans ?_
  apply pair_mono h.pos
  intro e he
  have := local_gap hq hp (hv e he) (h.move e he) hij
  have : ((|e.2.1 i - e.2.1 j| - |e.1.1 i - e.1.1 j| : ℤ) : ℝ) ≤
      (((q i : ℤ) * (if e.1.1 i ≠ e.2.1 i then 1 else 0) -
        q j * (if e.1.1 j ≠ e.2.1 j then 1 else 0) : ℤ) : ℝ) := by exact_mod_cast this
  push_cast at this ⊢
  exact this

/-- Used to fix the coarser references of a component before it is translated. -/
theorem unchanged (hG : ∀ e, 0 ≤ G e) {i} (h : count i G = 0) {e} (he : G e ≠ 0) :
    e.1.1 i = e.2.1 i := by
  by_contra hn
  have := pair_pos hG (φ := fun e => if e.1.1 i ≠ e.2.1 i then 1 else 0)
    (fun _ _ => by split <;> norm_num) he (by simp [hn])
  exact this.ne' h

theorem changed {i} (h : 0 < count i G) :
    ∃ e, G e ≠ 0 ∧ e.1.1 i ≠ e.2.1 i := by
  by_contra! hn
  exact h.ne' (pair_eq_zero fun e he => by simp [hn e he])

theorem steps_pos (h : IsNet M q g G 0) (hq : q 0 = 1) {e} (he : G e ≠ 0) : 0 < count 0 G := by
  apply pair_pos h.pos (fun _ _ => by split <;> norm_num) he
  have := (move_price hq (h.move e he)).1
  rw [ite_eq_left (by omega)]
  exact one_pos

end
end Net

end CoarseMoveCountTradeableVolatilitySynthesis
