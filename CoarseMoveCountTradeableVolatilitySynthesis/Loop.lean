/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.PathNet
public import CoarseMoveCountTradeableVolatilitySynthesis.Split
public import CoarseMoveCountTradeableVolatilitySynthesis.Attain

/-!
# Round trips with a constant label

A straight trip to a point `z` and back is a circulation through the start. If `z` is at most twice the
cost away, a label halfway between the ends stays in the band, so the circulation has no cost.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

variable {L N x : ℕ} {d : Fin (L+1) → ℕ}

theorem IsGrid.loop (hd : IsGrid N x d) (j : Fin (L+1)) {z : ℤ} (hz : 0 < z ∧ z < N)
    (hle : ∀ i ≤ j, (d i : ℤ) ∣ z) (hgt : ∀ i, j < i → |z - x| < (d i : ℤ)) :
    ∃ (ω : ℕ → ℤ) (v : ℕ), Prefix N x ω v ∧ ω v = x ∧
      (∀ k ≤ v, (x ≤ ω k ∧ ω k ≤ z) ∨ (z ≤ ω k ∧ ω k ≤ x)) ∧
      ∀ i, travel (d i) ω v = if i ≤ j then 2 * |z - x| else 0 := by
  have hx : 0 < (x : ℤ) ∧ (x : ℤ) < N := by exact_mod_cast And.intro hd.start_pos hd.start_lt
  have h : Prefix N x (fun _ => (x : ℤ)) 0 := ⟨rfl,by simp,by simp⟩
  obtain ⟨η,u,hu,htu,he,hs,hend⟩ := h.extend hx (z := z) ⟨hz.1.le,hz.2.le⟩
  have hzu := hend u le_rfl
  obtain ⟨ξ,v,hv,huv,he',hs',hend'⟩ := hu.extend (by rw [hzu]; exact hz)
    (z := x) ⟨hx.1.le,hx.2.le⟩
  have hxv := hend' v le_rfl
  have ht₀ : η 0 = x := he 0 le_rfl
  have hu' : ξ u = z := (he' _ le_rfl).trans hzu
  have hdx (i) : (d i : ℤ) ∣ x := by exact_mod_cast hd.divides_start i
  have hη₀ (i) : reference (d i) η 0 = x := ht₀
  refine ⟨ξ,v,hv,hxv,fun k hk => ?_,fun i => ?_⟩
  · rcases le_total k u with hku | hku
    · have := hs.between (Nat.zero_le k) hku
      rwa [← he' k hku,ht₀,hzu] at this
    · have := hs'.between hku hk
      rw [hu',hxv] at this
      exact this.symm
  have hi := hd.pos i
  have hix := hd.divides_start i
  split
  next hij =>
    have hzi := hle i hij
    rw [(hs'.travel_eq huv hv hi hix (by rw [hu']; exact hzi)).1,travel_congr he',
      (hs.travel_eq htu hu hi hix (by rw [ht₀]; exact hdx i)).1,travel_zero,
      reference_hit (by rw [hzu]; exact hzi),hzu,ht₀,
      reference_hit (by rw [hxv]; exact hdx i),hxv,hu',abs_sub_comm (x : ℤ) z]
    ring
  next hij =>
    obtain ⟨h₁,h₂⟩ := hs.no_change htu hu hi hix
      (by rw [hη₀,hzu]; exact hgt i (lt_of_not_ge hij))
    rw [(hs'.no_change huv hv hi hix (by
      rw [reference_congr he',h₁,hη₀,hxv,sub_self,abs_zero]; omega)).2,
      travel_congr he',h₂,travel_zero]

namespace Net
open scoped Classical
variable {M y : ℕ} {q : Fin (L+1) → ℕ} {g : ℝ}

theorem count_steps (i : Fin (L+1)) (ω : ℕ → ℤ) (l : ℕ → ℝ) (T : ℕ) :
    (q i : ℝ) * count i (track q ω l T) = travel (q i) ω T := by
  rw [count,pair_track,travel]
  push_cast
  congr 1
  apply sum_congr rfl
  intro k _
  simp only [stage,ne_comm]
  congr

/-- The free round trips of Sections 6 and 9, as a circulation through the start. -/
theorem loop_net (hn : IsGrid M y q) (hq : q 0 = 1) (j : Fin (L+1)) {z : ℤ} (hz : 0 < z ∧ z < M)
    (hle : ∀ i ≤ j, (q i : ℤ) ∣ z) (hgt : ∀ i, j < i → |z - y| < (q i : ℤ)) {s : ℝ}
    (hs : |s - y| ≤ g) (hs' : |s - z| ≤ g) :
    ∃ F : Arcs L, IsNet M q g F 0 ∧ CostLe F 0 ∧ From F ((fun _ => (y : ℤ)),s) ∧
      (∀ e, F e ≠ 0 → Valid q e.1.1) ∧
      ∀ i, (q i : ℝ) * count i F = if i ≤ j then 2 * |(z : ℝ) - y| else 0 := by
  obtain ⟨ω,v,hω,hv,hb,ht⟩ := hn.loop j hz hle hgt
  let l : ℕ → ℝ := fun _ => s
  have h₀ : stage q ω l 0 = ((fun _ => (y : ℤ)),s) := by
    refine Prod.ext (funext fun i => ?_) rfl
    exact hω.start
  have h₁ : stage q ω l v = ((fun _ => (y : ℤ)),s) := by
    refine Prod.ext (funext fun i => ?_) rfl
    change reference (q i) ω v = y
    rw [reference_hit (by rw [hv]; exact_mod_cast hn.divides_start i),hv]
  have hy : 0 < (y : ℤ) ∧ (y : ℤ) < M := by exact_mod_cast And.intro hn.start_pos hn.start_lt
  have hin (k) (hk : k ≤ v) : Inside M (stage q ω l k) := by
    unfold Inside
    rw [stage_price hq]
    have := hb k hk
    omega
  have hg (k) (hk : k ≤ v) : Good M g (stage q ω l k) := by
    refine ⟨?_,fun hn => absurd (hin k hk) hn⟩
    rw [stage_price hq]
    change |s - ω k| ≤ g
    rw [abs_le] at hs hs' ⊢
    rcases hb k hk with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · have h₁ : (y : ℝ) ≤ ω k := by exact_mod_cast h₁
      have h₂ : (ω k : ℝ) ≤ z := by exact_mod_cast h₂
      constructor <;> linarith
    · have h₁ : (z : ℝ) ≤ ω k := by exact_mod_cast h₁
      have h₂ : (ω k : ℝ) ≤ y := by exact_mod_cast h₂
      constructor <;> linarith
  refine ⟨track q ω l v,⟨track_nonneg _,fun _ => le_rfl,fun e he => ?_,fun e he => ?_,
    fun _ hu => absurd rfl hu,fun ψ _ => ?_⟩,fun σ _ => ?_,fun p hp hs e he => ?_,
    fun e he => ?_,fun i => ?_⟩
  · obtain ⟨k,hk,rfl⟩ := track_ne he
    exact stage_move hq hω hk
  · obtain ⟨k,hk,rfl⟩ := track_ne he
    exact ⟨hg k hk.le,hg _ hk⟩
  · rw [pair_track,map_zero,sum_range_sub (fun k => ψ (stage q ω l k)),h₀,h₁]
    ring
  · rw [pair_track]
    exact (sum_eq_zero fun k _ => by simp [stage,l]).le
  · have := track_reach (q := q) (ω := ω) (l := l) v p (fun u hu => by
      rw [(Finsupp.single_apply_ne_zero.mp hu).1,h₀]; exact hp) hs
    exact this e he
  · obtain ⟨k,hk,rfl⟩ := track_ne he
    intro i
    have := (hω.take hk.le).near (hn.pos i) (hn.divides_start i)
    rw [stage_price hq]
    exact ⟨this.1,abs_lt.mpr ⟨by change _ < ω k - reference (q i) ω k; linarith [this.2.1],
      by change ω k - reference (q i) ω k < _; linarith [this.2.2]⟩⟩
  · rw [count_steps,ht]
    split <;> simp

end Net

end CoarseMoveCountTradeableVolatilitySynthesis
