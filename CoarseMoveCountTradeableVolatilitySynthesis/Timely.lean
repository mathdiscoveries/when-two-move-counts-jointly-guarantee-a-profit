/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Feasibility

/-!
# Realizing the means with a time constraint

Including spacing one as an extra scale fixes the expected duration. The
new gap is zero, so the previous feasibility theorem applies.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


variable {L N x : ℕ} {d : Fin (L+1) → ℕ} {m : Fin (L+1) → ℝ}

theorem IsPricePath.unit_count {ω} (hw : IsPricePath N x ω) (hx : 0 < x) (hx' : x < N) :
    moveCount N 1 ω = settleTime N ω := by
  unfold moveCount
  rw [filter_true_of_mem,card_range]
  intro t ht
  have hs := (hw.before hx hx').step t (mem_range.mp ht)
  rw [reference_hit (show ((1 : ℕ) : ℤ) ∣ ω (t+1) by simp),
    reference_hit (show ((1 : ℕ) : ℤ) ∣ ω t by simp)]
  omega

theorem IsGrid.with_unit (hd : IsGrid N x d) (hm : ∀ i, 0 ≤ gap N x d m i) :
    ∃ Q ∈ lawsWithMeans N x d m, HasMeanCount N 1 (d 0 * m 0) Q := by
  by_cases he : d 0 = 1
  · obtain ⟨Q,hQ,_⟩ := hd.realize hm
    refine ⟨Q,hQ,?_⟩
    simpa [he] using hQ.2 0
  let e : Fin (L+2) → ℕ := Fin.cons 1 d
  let v : Fin (L+2) → ℝ := Fin.cons (d 0 * m 0) m
  have heg : IsGrid N x e := by
    refine ⟨hd.start_pos,hd.start_lt,by simp [e],?_,?_,hd.dvd_start,hd.dvd_end,hd.three_le⟩
    · intro i j hij
      cases j using Fin.cases with
      | zero => exact absurd hij (not_lt.mpr (Fin.zero_le _))
      | succ j =>
        cases i using Fin.cases with
        | zero =>
          have hj := hd.strictMono.monotone (Fin.zero_le j)
          have := hd.scale_pos
          simpa [e] using (show 1 < d j by omega)
        | succ i => simpa [e] using hd.strictMono (Fin.succ_lt_succ_iff.mp hij)
    · intro i
      cases i using Fin.cases with
      | zero => simp [e]
      | succ i => exact hd.dvd_succ i
  have hv : ∀ i, 0 ≤ gap N x e v i := by
    intro i
    cases i using Fin.cases with
    | zero => simp [gap,e,v]
    | succ i =>
      by_cases hi : i.val < L
      · rw [gap,dite_eq_left (show i.succ.val < L+1 from Nat.succ_lt_succ hi)]
        specialize hm i
        rw [gap,dite_eq_left hi] at hm
        exact hm
      · rw [gap,dite_eq_right (show ¬i.succ.val < L+1 from mt Nat.lt_of_succ_lt_succ hi)]
        specialize hm i
        rw [gap,dite_eq_right hi] at hm
        exact hm
  obtain ⟨Q,hQ,_⟩ := heg.realize hv
  exact ⟨Q,⟨hQ.1,fun i => hQ.2 i.succ⟩,hQ.2 0⟩

theorem IsGrid.timely (hd : IsGrid N x d) (hm : ∀ i, 0 ≤ gap N x d m i) :
    ∃ Q ∈ lawsWithMeans N x d m, Integrable (fun ω => (settleTime N ω : ℝ)) Q ∧
      (∫ ω, (settleTime N ω : ℝ) ∂Q) = d 0 * m 0 := by
  obtain ⟨Q,hQ,hi,he⟩ := hd.with_unit hm
  have hf : (fun ω => (moveCount N 1 ω : ℝ)) =ᵐ[Q] fun ω => (settleTime N ω : ℝ) :=
    hQ.1.2.mono fun _ h => by dsimp only; rw [h.unit_count hd.start_pos hd.start_lt]
  exact ⟨Q,hQ,hi.congr hf,(integral_congr_ae hf).symm.trans he⟩

end CoarseMoveCountTradeableVolatilitySynthesis

