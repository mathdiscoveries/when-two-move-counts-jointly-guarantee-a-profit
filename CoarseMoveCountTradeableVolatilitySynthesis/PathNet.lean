/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Refine

/-!
# Nets of single price paths

A price path on the normalized grid carries one unit along its reference vectors. The labels on
the path may be chosen freely in the band.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

namespace Net
open scoped Classical
noncomputable section

variable {L M y : ℕ} {q : Fin (L+1) → ℕ} {g : ℝ} {ω : ℕ → ℤ} {l : ℕ → ℝ}

/-- The labeled reference vector at time `k`. -/
def stage (q : Fin (L+1) → ℕ) (ω : ℕ → ℤ) (l : ℕ → ℝ) (k : ℕ) : Node L :=
  (fun i => reference (q i) ω k,l k)

/-- One unit along the first `T` steps. -/
def track (q : Fin (L+1) → ℕ) (ω : ℕ → ℤ) (l : ℕ → ℝ) (T : ℕ) : Arcs L :=
  ∑ k ∈ range T, Finsupp.single (stage q ω l k,stage q ω l (k+1)) 1

theorem pair_track (φ : Node L × Node L → ℝ) (T : ℕ) :
    pair φ (track q ω l T) = ∑ k ∈ range T, φ (stage q ω l k,stage q ω l (k+1)) := by
  simp only [track,map_sum,pair_single,one_mul]

theorem track_ne {T : ℕ} {e} (h : track q ω l T e ≠ 0) :
    ∃ k < T, e = (stage q ω l k,stage q ω l (k+1)) := by
  rw [track,Finsupp.finsetSum_apply] at h
  obtain ⟨k,hk,h⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨k,mem_range.mp hk,((Finsupp.single_apply_ne_zero.mp h).1)⟩

theorem track_nonneg (T : ℕ) (e) : 0 ≤ track q ω l T e := by
  rw [track,Finsupp.finsetSum_apply]
  exact sum_nonneg fun k _ => by rw [Finsupp.single_apply]; split <;> norm_num

theorem ne_track {T k : ℕ} (hk : k < T) :
    track q ω l T (stage q ω l k,stage q ω l (k+1)) ≠ 0 := by
  rw [track,Finsupp.finsetSum_apply]
  refine (sum_pos' (fun j _ => ?_) ⟨k,mem_range.mpr hk,?_⟩).ne'
  · rw [Finsupp.single_apply]; split <;> norm_num
  · rw [Finsupp.single_apply,ite_eq_left rfl]; norm_num

theorem stage_price (hq : q 0 = 1) (k : ℕ) : (stage q ω l k).1 0 = ω k := by
  change reference (q 0) ω k = ω k
  rw [hq]
  exact reference_hit (by simp)

theorem stage_move (hq : q 0 = 1) {T : ℕ} (h : Prefix M y ω T) {k : ℕ} (hk : k < T) :
    IsMove M q (stage q ω l k).1 (stage q ω l (k+1)).1 := by
  unfold IsMove
  rw [stage_price hq]
  refine ⟨h.interior k hk,?_⟩
  rcases h.step k hk with hs | hs
  · left; rw [← hs]; rfl
  · right; rw [← hs]; rfl

theorem track_net (hq : q 0 = 1) (h : IsPricePath M y ω) (hy : 0 < y) (hyM : y < M)
    (hl : ∀ k, |l k - ω k| ≤ g) (he : l (settleTime M ω) = ω (settleTime M ω)) :
    IsNet M q g (track q ω l (settleTime M ω)) (Finsupp.single (stage q ω l 0) 1) := by
  have hp := h.before hy hyM
  have hi (k) (hk : k < settleTime M ω) : Inside M (stage q ω l k) := by
    unfold Inside; rw [stage_price hq]; exact hp.interior k hk
  have hT : 0 < settleTime M ω := by
    by_contra! hn
    have := h.hit
    rw [Nat.le_zero.mp hn,h.1] at this
    omega
  have hg (k) (hk : k ≤ settleTime M ω) : Good M g (stage q ω l k) := by
    constructor
    · rw [stage_price hq]; exact hl k
    · intro hn
      rcases hk.eq_or_lt with rfl | hk
      · rw [stage_price hq]; exact he
      · exact absurd (hi k hk) hn
  have hend : ¬ Inside M (stage q ω l (settleTime M ω)) := by
    unfold Inside; rw [stage_price hq]; have := h.hit; omega
  refine ⟨track_nonneg _,fun u => ?_,fun e he => ?_,fun e he => ?_,fun u hu => ?_,fun ψ hψ => ?_⟩
  · rw [Finsupp.single_apply]; split <;> norm_num
  · obtain ⟨k,hk,rfl⟩ := track_ne he
    exact stage_move hq hp hk
  · obtain ⟨k,hk,rfl⟩ := track_ne he
    exact ⟨hg k hk.le,hg _ hk⟩
  · rw [(Finsupp.single_apply_ne_zero.mp hu).1]
    exact ⟨hi 0 hT,hg 0 (Nat.zero_le _)⟩
  · rw [pair_track,pair_single,sum_range_sub (fun k => ψ (stage q ω l k)),hψ _ hend]
    ring

theorem track_reach (T : ℕ) :
    Reach (track q ω l T) (Finsupp.single (stage q ω l 0) 1) := by
  intro p hp hs e he
  have hall : ∀ k ≤ T, p (stage q ω l k) := by
    intro k hk
    induction k with
    | zero => exact hp _ (by simp)
    | succ k ih => exact hs _ (ne_track hk) (ih (by omega))
  obtain ⟨k,hk,rfl⟩ := track_ne he
  exact hall k hk.le

theorem count_track (i : Fin (L+1)) :
    count i (track q ω l (settleTime M ω)) = moveCount M (q i) ω := by
  rw [count,pair_track,moveCount,← sum_boole]
  exact sum_congr rfl fun k _ => by
    simp only [stage,ne_comm]
    congr

end
end Net

end CoarseMoveCountTradeableVolatilitySynthesis
