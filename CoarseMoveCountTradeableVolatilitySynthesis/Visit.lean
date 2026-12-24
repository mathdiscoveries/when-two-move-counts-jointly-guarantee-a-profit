/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Attain

/-!
# A path through a prescribed base state

The path goes straight to a point `z`, back to the start and then to a nearer endpoint. All
references up to index `j` equal `z` at the turning point and all coarser ones stay at the start.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

variable {L N x : ℕ} {d : Fin (L+1) → ℕ}

theorem IsGrid.visit (hd : IsGrid N x d) (j : Fin (L+1)) {z : ℤ} (hz : 0 < z ∧ z < N)
    (hle : ∀ i ≤ j, (d i : ℤ) ∣ z) (hgt : ∀ i, j < i → |z - x| < (d i : ℤ)) :
    ∃ (ω : ℕ → ℤ) (t : ℕ), IsPricePath N x ω ∧ t < settleTime N ω ∧ ω t = z ∧
      (∀ i, reference (d i) ω t = if i ≤ j then z else x) ∧
      ∀ i, (d i : ℝ) * moveCount N (d i) ω =
        (min x (N-x) : ℕ) + if i ≤ j then 2 * |(z : ℝ) - x| else 0 := by
  have hx : 0 < (x : ℤ) ∧ (x : ℤ) < N := by exact_mod_cast And.intro hd.start_pos hd.start_lt
  have h : Prefix N x (fun _ => (x : ℤ)) 0 := ⟨rfl,by simp,by simp⟩
  obtain ⟨η,u,hu,htu,he,hs,hend⟩ := h.extend hx (z := z) ⟨hz.1.le,hz.2.le⟩
  have hzu := hend u le_rfl
  obtain ⟨ξ,v,hv,huv,he',hs',hend'⟩ := hu.extend (by rw [hzu]; exact hz)
    (z := x) ⟨hx.1.le,hx.2.le⟩
  have hxv := hend' v le_rfl
  obtain ⟨y,hy,hy'⟩ : ∃ y : ℤ, (y = 0 ∨ y = N) ∧ |y - x| = (min x (N-x) : ℕ) := by
    by_cases hle : x ≤ N-x
    · exact ⟨0,Or.inl rfl, by rw [abs_of_nonpos (by omega)]; omega⟩
    · exact ⟨N,Or.inr rfl, by rw [abs_of_nonneg (by omega)]; omega⟩
  obtain ⟨ζ,w,hw,hvw,he'',hs'',hend''⟩ := hv.extend (by rw [hxv]; exact hx) (z := y) (by omega)
  obtain ⟨hζ,hT⟩ := hw.finish hy hend''
  have hvw' : v < w := by
    rcases hvw.eq_or_lt with rfl | h
    · have := he'' v le_rfl
      rw [hend'' v le_rfl,hxv] at this
      omega
    · exact h
  have ht₀ : η 0 = x := he 0 le_rfl
  have hu' : ξ u = z := (he' _ le_rfl).trans hzu
  have hv' : ζ v = x := (he'' _ le_rfl).trans hxv
  have hdx (i) : (d i : ℤ) ∣ x := by exact_mod_cast hd.divides_start i
  have hη₀ (i) : reference (d i) η 0 = x := ht₀
  have href (i) : reference (d i) η u = if i ≤ j then z else x := by
    split
    next hij => rw [reference_hit (by rw [hzu]; exact hle i hij),hzu]
    next hij =>
      rw [(hs.no_change htu hu (hd.pos i) (hd.divides_start i)
        (by rw [hη₀,hzu]; exact hgt i (lt_of_not_ge hij))).1,hη₀]
  refine ⟨ζ,u,hζ,by rw [hT]; omega,?_,fun i => ?_,fun i => ?_⟩
  · rw [he'' u huv,hu']
  · rw [reference_congr (fun k hk => (he'' k (hk.trans huv)).trans (he' k hk)),href]
  have hi := hd.pos i
  have hix := hd.divides_start i
  have h₁ : travel (d i) η u = if i ≤ j then |z - x| else 0 := by
    split
    next hij =>
      rw [(hs.travel_eq htu hu hi hix (by rw [ht₀]; exact hdx i)).1,travel_zero,zero_add,href,
        ite_eq_left hij,ht₀]
    next hij =>
      rw [(hs.no_change htu hu hi hix (by rw [hη₀,hzu]; exact hgt i (lt_of_not_ge hij))).2,
        travel_zero]
  have h₂ : travel (d i) ξ v = if i ≤ j then 2 * |z - x| else 0 := by
    split
    next hij =>
      rw [(hs'.travel_eq huv hv hi hix (by rw [hu']; exact hle i hij)).1,travel_congr he',h₁,
        ite_eq_left hij,reference_hit (by rw [hxv]; exact hdx i),hxv,hu',abs_sub_comm (x : ℤ) z]
      ring
    next hij =>
      rw [(hs'.no_change huv hv hi hix (by
        rw [reference_congr he',href,ite_eq_right hij,hxv,sub_self,abs_zero]; omega)).2,
        travel_congr he',h₁,ite_eq_right hij]
  have h₃ : (d i : ℤ) ∣ ζ w := by
    rw [hend'' _ le_rfl]
    rcases hy with rfl | rfl
    · exact dvd_zero _
    · exact_mod_cast hd.divides_end i
  have heq := travel_final (N := N) (ω := ζ) (a := d i)
  rw [hT,(hs''.travel_eq hvw hw hi hix (by rw [hv']; exact hdx i)).1,travel_congr he'',h₂,
    reference_hit h₃,hend'' _ le_rfl,hv',hy',add_comm] at heq
  have := congrArg (Int.cast : ℤ → ℝ) heq.symm
  push_cast at this ⊢
  exact this

end CoarseMoveCountTradeableVolatilitySynthesis
