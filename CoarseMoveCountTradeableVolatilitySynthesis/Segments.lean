/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Paths

/-!
# Straight extensions of a walk

Appending a monotone segment counts its length on grids containing both endpoints.
On a larger grid a segment inside the open band leaves the reference unchanged.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


variable {N x t u a : ℕ} {ω η : ℕ → ℤ}

theorem reference_congr (he : ∀ i ≤ t, ω i = η i) :
    reference a ω t = reference a η t := by
  induction t with
  | zero => exact he _ le_rfl
  | succ t ih =>
    rw [reference, reference, he _ le_rfl, ih (fun i hi => he i (by omega))]

theorem travel_congr (he : ∀ i ≤ t, ω i = η i) : travel a ω t = travel a η t := by
  unfold travel
  congr 1
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [reference_congr (t := i+1) (a := a) (fun k hk => he k (by omega)),
    reference_congr (t := i) (a := a) (fun k hk => he k (by omega))]

/-- The price moves in just one direction on the indicated time interval. -/
def Straight (ω : ℕ → ℤ) (t u : ℕ) : Prop :=
  (∀ i, t ≤ i → i < u → ω (i+1) = ω i + 1) ∨
  (∀ i, t ≤ i → i < u → ω (i+1) = ω i - 1)

theorem Straight.take (h : Straight ω t u) {v} (hv : v ≤ u) : Straight ω t v :=
  h.imp (fun H i hi hi' => H i hi (hi'.trans_le hv)) (fun H i hi hi' => H i hi (hi'.trans_le hv))

theorem Straight.between (h : Straight ω t u) {i} (hi : t ≤ i) (hi' : i ≤ u) :
    (ω t ≤ ω i ∧ ω i ≤ ω u) ∨ (ω u ≤ ω i ∧ ω i ≤ ω t) := by
  rcases h with h | h
  · have mono (j k : ℕ) (h₁ : t ≤ j) (h₂ : j ≤ k) (h₃ : k ≤ u) : ω j ≤ ω k := by
      induction k, h₂ using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih =>
        have := ih (by omega)
        have := h k (by omega) h₃
        omega
    exact .inl ⟨mono t i le_rfl hi hi', mono i u hi hi' le_rfl⟩
  · have mono (j k : ℕ) (h₁ : t ≤ j) (h₂ : j ≤ k) (h₃ : k ≤ u) : ω k ≤ ω j := by
      induction k, h₂ using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih =>
        have := ih (by omega)
        have := h k (by omega) h₃
        omega
    exact .inr ⟨mono i u hi hi' le_rfl, mono t i le_rfl hi hi'⟩

theorem Straight.travel_eq (hs : Straight ω t u) (htu : t ≤ u) (h : Prefix N x ω u)
    (ha : 0 < a) (hx : a ∣ x) (ht : (a : ℤ) ∣ ω t) :
    travel a ω u = travel a ω t + |reference a ω u - ω t| ∧
    ((ω t ≤ reference a ω u ∧ reference a ω u ≤ ω u) ∨
     (ω u ≤ reference a ω u ∧ reference a ω u ≤ ω t)) := by
  induction u, htu using Nat.le_induction with
  | base => simp [reference_hit ht]
  | succ u hu ih =>
    obtain ⟨he,hb⟩ := ih (hs.take (Nat.le_succ _)) (h.take (Nat.le_succ _))
    have hm := hs.between hu (Nat.le_succ u)
    rw [h.travel_step ha hx, he]
    by_cases hd : (a : ℤ) ∣ ω (u+1)
    · rw [reference_hit hd]
      simp only [abs_eq_max_neg]
      omega
    · rw [show reference a ω (u+1) = reference a ω u by rw [reference, ite_eq_right hd],
          sub_self, abs_zero]
      omega

theorem Straight.no_change (hs : Straight ω t u) (htu : t ≤ u) (h : Prefix N x ω u)
    (ha : 0 < a) (hx : a ∣ x) (he : |ω u - reference a ω t| < (a : ℤ)) :
    reference a ω u = reference a ω t ∧ travel a ω u = travel a ω t := by
  have hn := (h.take htu).near ha hx
  have hb (i) (hi : t ≤ i) (hi' : i ≤ u) : |ω i - reference a ω t| < (a : ℤ) := by
    have := hs.between hi hi'
    rw [abs_lt] at he ⊢
    omega
  clear hs he
  induction u, htu using Nat.le_induction with
  | base => exact ⟨rfl,rfl⟩
  | succ u hu ih =>
    obtain ⟨hr,hd⟩ := ih (h.take (Nat.le_succ _)) (fun i hi hi' => hb i hi (by omega))
    have hr' : reference a ω (u+1) = reference a ω t := by
      rw [reference, hr]
      split
      · rename_i hy
        have := abs_lt.mp (hb _ (by omega) le_rfl)
        exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (dvd_sub hy hn.1) (by omega))
      · rfl
    rw [h.travel_step ha hx, hd, hr, hr', sub_self, abs_zero, add_zero]
    exact ⟨rfl,rfl⟩

theorem Prefix.extend (h : Prefix N x ω t) (ht : 0 < ω t ∧ ω t < N)
    {z : ℤ} (hz : 0 ≤ z ∧ z ≤ N) :
    ∃ (η : ℕ → ℤ) (u : ℕ), Prefix N x η u ∧ t ≤ u ∧ (∀ i ≤ t, η i = ω i) ∧
      Straight η t u ∧ (∀ i, u ≤ i → η i = z) := by
  let u := t + (z - ω t).natAbs
  let η := fun i : ℕ => if i < t then ω i else
    if ω t ≤ z then min z (ω t + i - t) else max z (ω t - i + t)
  have agree (i) (hi : i ≤ t) : η i = ω i := by
    unfold η
    split_ifs <;> first | rfl | (rw [show i = t by omega]; omega)
  have after (i) (hi : t ≤ i) :
      η i = if ω t ≤ z then min z (ω t + i - t) else max z (ω t - i + t) := by
    simp only [η, ite_eq_right (not_lt.mpr hi)]
  have hu : t ≤ u := Nat.le_add_right _ _
  have hs : Straight η t u := by
    by_cases hle : ω t ≤ z
    · left
      intro i hi hi'
      rw [after i hi, after _ (by omega), ite_eq_left hle, ite_eq_left hle]
      unfold u at hi'
      omega
    · right
      intro i hi hi'
      rw [after i hi, after _ (by omega), ite_eq_right hle, ite_eq_right hle]
      unfold u at hi'
      omega
  refine ⟨η,u,⟨(agree 0 (Nat.zero_le _)).trans h.start, ?_, ?_⟩,hu,agree,hs,?_⟩
  · intro i hi
    by_cases hit : i < t
    · rw [agree i hit.le]
      exact h.interior i hit
    rw [after _ (by omega)]
    unfold u at hi
    split <;> omega
  · intro i hi
    by_cases hit : i < t
    · rw [agree i hit.le, agree _ hit]
      exact h.step i hit
    exact hs.imp (fun H => H i (by omega) hi) (fun H => H i (by omega) hi)
  · intro i hi
    rw [after i (by omega)]
    unfold u at hi
    split <;> omega

end CoarseMoveCountTradeableVolatilitySynthesis

