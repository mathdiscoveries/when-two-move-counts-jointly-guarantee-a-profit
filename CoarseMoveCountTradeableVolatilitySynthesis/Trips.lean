/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Segments

/-!
# Excursions for prescribed mean counts

One trip moves to an interior neighbor on a chosen grid and back. Its travel is twice
the spacing on all finer grids and zero on coarser grids. A final straight segment
settles at a nearer boundary.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


variable {L N x t : ℕ} {d : Fin (L+1) → ℕ} {ω : ℕ → ℤ}

theorem IsGrid.neighbor (hd : IsGrid N x d) (j) :
    ∃ z : ℤ, (0 < z ∧ z < N) ∧ |z - x| = (d j : ℤ) ∧ (d j : ℤ) ∣ z := by
  have h₁ := Nat.le_of_dvd hd.start_pos (hd.divides_start j)
  have h₂ := Nat.le_of_dvd (Nat.sub_pos_of_lt hd.start_lt)
    (Nat.dvd_sub (hd.divides_end j) (hd.divides_start j))
  have h₃ : 3 * d j ≤ N :=
    (Nat.mul_le_mul_left 3 (hd.strictMono.monotone (Fin.le_last j))).trans
      ((Nat.le_div_iff_mul_le (hd.pos _)).mp hd.three_le)
  have h₄ : (d j : ℤ) ∣ x := by exact_mod_cast hd.divides_start j
  have hp := hd.pos j
  have hx := hd.start_lt
  by_cases he : x + d j < N
  · refine ⟨(x : ℤ) + d j, ⟨by omega,by omega⟩, ?_, dvd_add h₄ (dvd_refl _)⟩
    rw [add_sub_cancel_left, abs_of_nonneg (by omega)]
  · refine ⟨(x : ℤ) - d j, ⟨by omega,by omega⟩, ?_, dvd_sub h₄ (dvd_refl _)⟩
    rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg (by omega)]

theorem IsGrid.trip (hd : IsGrid N x d) (j) (h : Prefix N x ω t) (ht : ω t = x) :
    ∃ (ξ : ℕ → ℤ) (v : ℕ), Prefix N x ξ v ∧ ξ v = x ∧
      ∀ i, travel (d i) ξ v = travel (d i) ω t + if i ≤ j then 2 * (d j : ℤ) else 0 := by
  obtain ⟨z,hz,hz',hz''⟩ := hd.neighbor j
  have hx : 0 < (x : ℤ) ∧ (x : ℤ) < N := by exact_mod_cast And.intro hd.start_pos hd.start_lt
  obtain ⟨η,u,hu,htu,he,hs,hend⟩ := h.extend (ht.symm ▸ hx : 0 < ω t ∧ ω t < N)
    (z := z) ⟨hz.1.le,hz.2.le⟩
  have hzu := hend u le_rfl
  obtain ⟨ξ,v,hv,huv,he',hs',hend'⟩ := hu.extend (by rw [hzu]; exact hz)
    (z := x) ⟨hx.1.le,hx.2.le⟩
  have hxv := hend' v le_rfl
  refine ⟨ξ,v,hv,hxv,?_⟩
  intro i
  have hi := hd.pos i
  have hix := hd.divides_start i
  have ht' := (he _ le_rfl).trans ht
  have hu' := (he' _ le_rfl).trans hzu
  have hdt : (d i : ℤ) ∣ η t := by rw [ht']; exact_mod_cast hix
  have hdv : (d i : ℤ) ∣ ξ v := by rw [hxv]; exact_mod_cast hix
  split
  next hij =>
    have hiz := dvd_trans (Int.ofNat_dvd.mpr (hd.divides hij)) hz''
    have hdu : (d i : ℤ) ∣ η u := by rw [hzu]; exact hiz
    have hdu' : (d i : ℤ) ∣ ξ u := by rw [hu']; exact hiz
    rw [(hs'.travel_eq huv hv hi hix hdu').1, travel_congr he',
      (hs.travel_eq htu hu hi hix hdt).1, travel_congr he, reference_hit hdv,
      reference_hit hdu, hxv, hu', hzu, ht', abs_sub_comm (x : ℤ) z, hz']
    omega
  next hij =>
    have hzlt : |η u - reference (d i) η t| < (d i : ℤ) := by
      rw [reference_hit hdt, hzu, ht', hz']
      exact_mod_cast hd.strictMono (lt_of_not_ge hij)
    obtain ⟨hr,htr⟩ := hs.no_change htu hu hi hix hzlt
    have hxlt : |ξ v - reference (d i) ξ u| < (d i : ℤ) := by
      rw [reference_congr he', hr, reference_hit hdt, hxv, ht', sub_self, abs_zero]
      omega
    rw [(hs'.no_change huv hv hi hix hxlt).2, travel_congr he', htr, travel_congr he, add_zero]

theorem IsGrid.trips (hd : IsGrid N x d) (j) (r : ℕ) :
    ∃ (ω : ℕ → ℤ) (t : ℕ), Prefix N x ω t ∧ ω t = x ∧
      ∀ i, travel (d i) ω t = if i ≤ j then (r : ℤ) * (2 * d j) else 0 := by
  induction r with
  | zero =>
    refine ⟨fun _ => x, 0, ⟨rfl, by simp, by simp⟩, rfl, ?_⟩
    simp
  | succ r ih =>
    obtain ⟨η,u,hu,he,hs⟩ := ih
    obtain ⟨ξ,v,hv,hx,htr⟩ := hd.trip j hu he
    refine ⟨ξ,v,hv,hx,?_⟩
    intro i
    rw [htr, hs, Nat.cast_succ]
    split <;> ring

theorem Prefix.finish {z : ℤ} (h : Prefix N x ω t) (hz : z = 0 ∨ z = N)
    (he : ∀ i, t ≤ i → ω i = z) : IsPricePath N x ω ∧ settleTime N ω = t := by
  have hit : ω t = 0 ∨ ω t = N := by rw [he t le_rfl]; exact hz
  have hp : IsPricePath N x ω := by
    refine ⟨h.start, ?_, ?_, t, hit⟩
    · intro i h₁ h₂
      apply h.step
      by_contra! h'
      have := he i h'
      omega
    · intro i hi
      have h' : t ≤ i := by
        by_contra! h'
        have := h.interior i h'
        omega
      rw [he i h', he (i+1) (by omega)]
  refine ⟨hp, le_antisymm (Nat.sInf_le (s := {j | ω j = 0 ∨ ω j = N}) hit) ?_⟩
  by_contra! h'
  have := h.interior _ h'
  have := hp.hit
  omega

theorem IsGrid.excursion_path (hd : IsGrid N x d) (j) (r : ℕ) :
    ∃ ω, IsPricePath N x ω ∧ ∀ i,
      (d i : ℝ) * moveCount N (d i) ω =
        (min x (N-x) : ℕ) + if i ≤ j then (r : ℝ) * (2 * d j) else 0 := by
  obtain ⟨ω,t,h,ht,htr⟩ := hd.trips j r
  have hx := hd.start_lt
  have hp := hd.start_pos
  obtain ⟨z,hz,hz'⟩ : ∃ z : ℤ, (z = 0 ∨ z = N) ∧ |z - x| = (min x (N-x) : ℕ) := by
    by_cases hle : x ≤ N-x
    · exact ⟨0,Or.inl rfl, by rw [abs_of_nonpos (by omega)]; omega⟩
    · exact ⟨N,Or.inr rfl, by rw [abs_of_nonneg (by omega)]; omega⟩
  obtain ⟨η,u,hu,htu,he,hs,hend⟩ := h.extend (by omega) (z := z) (by omega)
  obtain ⟨hη,hu'⟩ := hu.finish hz hend
  refine ⟨η,hη,?_⟩
  intro i
  have ht' := (he _ le_rfl).trans ht
  have hd₁ : (d i : ℤ) ∣ η t := by rw [ht']; exact_mod_cast hd.divides_start i
  have hd₂ : (d i : ℤ) ∣ η u := by
    rw [hend _ le_rfl]
    rcases hz with rfl | rfl
    · exact dvd_zero _
    · exact_mod_cast hd.divides_end i
  have heq := travel_final (N := N) (ω := η) (a := d i)
  rw [hu', (hs.travel_eq htu hu (hd.pos i) (hd.divides_start i) hd₁).1,
    travel_congr he, htr, reference_hit hd₂, hend _ le_rfl, ht', hz', add_comm] at heq
  split_ifs at * <;> exact_mod_cast heq.symm

end CoarseMoveCountTradeableVolatilitySynthesis

