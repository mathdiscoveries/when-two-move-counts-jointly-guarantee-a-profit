/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Matching

/-!
# Every point of the ramp

The cost is between half the coarse spacing and the difference of the two spacings. The expected
number of returns in the outer corridors is a continuous function of the final drift, and the ramp
recovers the drift from it. So a law of the family, with extra round trips, attains the ramp for
every half excess of the fine mean up to the cutoff and every coarse mean at or above the boundary.
Beyond the cutoff such a law attains zero, for every coarse mean at or above the boundary taken at the
cutoff.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

open Net IsGrid
open scoped Classical

variable {n p k h : ℕ} {c g v f μ : ℝ}

theorem returns_continuous (p : ℕ) (g : ℝ) : Continuous (returns p g) := by
  unfold returns back
  fun_prop

/-- Describes the piecewise linear function that the corners in Section 8 determine. -/
theorem returns_level (hp : 2 ≤ p) (hg : 1 ≤ g) (hv : 0 ≤ v) (hvb : v ≤ p-1-g) :
    (∀ j : ℕ, 1 ≤ j → j < p →
      j*(p-1-g) - j*(j-1)/2 - (1+2*g)*returns p g v ≤ j*v) ∧
    ∃ j : ℕ, 1 ≤ j ∧ j < p ∧ (1+2*g)*returns p g v = j*(p-1-g) - j*(j-1)/2 - j*v := by
  have hC : 0 < 1+2*g := by linarith
  have hr : (1+2*g)*returns p g v = ∑ l ∈ Ico 1 p, max ((p : ℝ)-v-g-l) 0 := by
    rw [returns,mul_sum]
    exact sum_congr rfl fun l _ => mul_div_cancel₀ _ hC.ne'
  have hsum (j : ℕ) : ∑ l ∈ Ico 1 (j+1), ((p : ℝ)-v-g-l) = j*(p-1-g) - j*(j-1)/2 - j*v := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_Ico_succ_top (by omega),ih]
      push_cast
      ring
  have hsplit (j : ℕ) (h₁ : 1 ≤ j) (h₂ : j < p) : ∑ l ∈ Ico 1 p, max ((p : ℝ)-v-g-l) 0 =
      ∑ l ∈ Ico 1 (j+1), max ((p : ℝ)-v-g-l) 0 + ∑ l ∈ Ico (j+1) p, max ((p : ℝ)-v-g-l) 0 :=
    (sum_Ico_consecutive _ (by omega) (by omega)).symm
  constructor
  · intro j h₁ h₂
    have h₃ := hsum j
    have h₄ : ∑ l ∈ Ico 1 (j+1), ((p : ℝ)-v-g-l) ≤ ∑ l ∈ Ico 1 (j+1), max ((p : ℝ)-v-g-l) 0 :=
      sum_le_sum fun _ _ => le_max_left _ _
    have h₅ : 0 ≤ ∑ l ∈ Ico (j+1) p, max ((p : ℝ)-v-g-l) 0 := sum_nonneg fun _ _ => le_max_right _ _
    rw [hr,hsplit j h₁ h₂]
    linarith
  · let j := max 1 ⌈(p : ℝ)-1-g-v⌉₊
    have h₁ : 1 ≤ j := le_max_left _ _
    have h₂ : j < p := by
      refine max_lt (by omega) ?_
      have : ⌈(p : ℝ)-1-g-v⌉₊ ≤ p-2 := by
        rw [Nat.ceil_le,Nat.cast_sub hp]
        push_cast
        linarith
      omega
    refine ⟨j,h₁,h₂,?_⟩
    rw [hr,hsplit j h₁ h₂,← hsum j]
    have h₃ : ∑ l ∈ Ico (j+1) p, max ((p : ℝ)-v-g-l) 0 = 0 := by
      refine sum_eq_zero fun l hl => max_eq_right ?_
      have h₄ : j + 1 ≤ l := (mem_Ico.mp hl).1
      have h₅ : ((⌈(p : ℝ)-1-g-v⌉₊ : ℕ) : ℝ) + 1 ≤ l := by
        exact_mod_cast (Nat.succ_le_succ (le_max_right 1 ⌈(p : ℝ)-1-g-v⌉₊)).trans h₄
      have := Nat.le_ceil ((p : ℝ)-1-g-v)
      linarith
    rw [h₃,add_zero]
    refine sum_congr rfl fun l hl => max_eq_left ?_
    have h₄ : l ≤ j := by have := (mem_Ico.mp hl).2; omega
    rcases le_total ⌈(p : ℝ)-1-g-v⌉₊ 1 with h | h
    · have : l ≤ 1 := by rw [show j = 1 from max_eq_left h] at h₄; exact h₄
      have : (l : ℝ) ≤ 1 := by exact_mod_cast this
      linarith
    · have h₅ : l ≤ ⌈(p : ℝ)-1-g-v⌉₊ := by rwa [show j = _ from max_eq_right h] at h₄
      have h₆ := (mem_Ico.mp hl).1
      have h₇ : l-1 < ⌈(p : ℝ)-1-g-v⌉₊ := by omega
      have := Nat.lt_ceil.mp h₇
      rw [Nat.cast_sub h₆] at this
      push_cast at this
      linarith

section Scaled
variable (hp : 2 ≤ p) (hh : 1 ≤ h) (hg : 1 ≤ g)
include hp hh hg

/-- Identifies the drift of the family with the ramp, so one family covers all corners and the
segments between them. -/
theorem ramp_returns (hv : 0 ≤ v) (hvb : v ≤ p-1-g) :
    ramp p h ((p*h : ℕ) : ℝ) (h*g) (returns p g v) = h*v := by
  have hH : (0 : ℝ) < h := by exact_mod_cast hh
  obtain ⟨h₁,j,h₂,h₃,h₄⟩ := returns_level hp hg hv hvb
  have line (i : ℕ) (hi : 1 ≤ i) : ((p*h : ℕ) : ℝ) - h - h*g - ((i : ℝ)-1)*h/2 -
      (h+2*(h*g))*returns p g v/i = h*((i*(p-1-g) - i*(i-1)/2 - (1+2*g)*returns p g v)/i) := by
    have : (0 : ℝ) < i := by exact_mod_cast hi
    push_cast
    field_simp
  apply le_antisymm
  · refine (fold_max_le _).mpr ⟨by positivity,fun i hi => ?_⟩
    obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
    rw [line i hi]
    refine mul_le_mul_of_nonneg_left ?_ hH.le
    rw [div_le_iff₀ (by exact_mod_cast hi : (0 : ℝ) < i)]
    linarith [h₁ i hi hi']
  · refine (le_fold_max _).mpr (.inr ⟨j,mem_Ico.mpr ⟨h₂,h₃⟩,?_⟩)
    rw [line j h₂,h₄]
    refine mul_le_mul_of_nonneg_left ?_ hH.le
    rw [le_div_iff₀ (by exact_mod_cast h₂ : (0 : ℝ) < j)]
    linarith

/-- Identifies the drift zero with the last corner of Section 8. -/
theorem cutoff_returns (hgb : g ≤ p-1) :
    cutoff p h ((p*h : ℕ) : ℝ) (h*g) = returns p g 0 := by
  have hH : (0 : ℝ) < h := by exact_mod_cast hh
  have hC : 0 < (h : ℝ)+2*(h*g) := by positivity
  have hb : (0 : ℝ) ≤ p-1-g := by linarith
  have h₀ : 0 ≤ returns p g 0 := sum_nonneg fun l _ => back_nonneg hg l
  apply le_antisymm
  · by_contra! hlt
    have := (ramp_pos_iff hC h₀).mpr hlt
    rw [ramp_returns hp hh hg le_rfl hb,mul_zero] at this
    exact lt_irrefl _ this
  · obtain ⟨_,j,h₂,h₃,h₄⟩ := returns_level hp hg le_rfl hb
    refine (le_fold_max _).mpr (.inr ⟨j,mem_Ico.mpr ⟨h₂,h₃⟩,?_⟩)
    rw [le_div_iff₀ hC]
    push_cast
    have := congrArg (fun r : ℝ => (h : ℝ)*r) h₄
    linarith

end Scaled

/-- Replaces the choice of a corner law and of a number of round trips in Section 9 by a continuous
choice of two parameters. -/
theorem offset_exists (hn : 3 ≤ n) (hk : 0 < k) (hkn : k < n) (hg : 0 ≤ g) (hp : (p : ℝ) ≤ 2*g)
    (hμ : (p*(k*(n-k)) - g*|(n : ℝ)-2*k| - 2*(p-1-g) - (n-2)*v) / (p-2*(p-1-g)) ≤ μ) :
    ∃ e θ : ℝ, |e| ≤ g ∧ 0 ≤ θ ∧
      (θ = 0 ∨ ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (0 < k+σ ∧ k+σ < n) ∧ e = σ*g) ∧
      moves n p k g v e + 2*θ = μ := by
  have hγ : (0 : ℝ) < p-2*(p-1-g) := by linarith
  obtain ⟨σ,hσ,hin,hσa⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ (0 < k+σ ∧ k+σ < n) ∧
      |(n : ℝ)-2*k| = σ*(n-2*k) := by
    by_cases h : 2*k ≤ n
    · refine ⟨1,.inl rfl,by omega,?_⟩
      have : (2 : ℝ)*k ≤ n := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      simp
    · refine ⟨-1,.inr rfl,by omega,?_⟩
      have : (n : ℝ) ≤ 2*k := by exact_mod_cast (by omega : n ≤ 2*k)
      rw [abs_of_nonpos (by linarith)]
      simp
  have hab : |(σ : ℝ)*g| = g := by rcases hσ with h | h <;> rw [h] <;> simp [abs_of_nonneg hg]
  by_cases hmax : moves n p k g v (σ*g) ≤ μ
  · exact ⟨σ*g,(μ - moves n p k g v (σ*g))/2,hab.le,by linarith,.inr ⟨σ,hσ,hin,rfl⟩,by ring⟩
  · push Not at hmax
    rw [div_le_iff₀ hγ,hσa] at hμ
    unfold moves at hmax
    rw [lt_div_iff₀ hγ] at hmax
    have hD : 0 < g*((σ : ℝ)*(n-2*k)) := by linarith
    have hne : (n : ℝ)-2*k ≠ 0 := by
      intro h; rw [h] at hD; simp at hD
    have hD' : 0 < |(n : ℝ)-2*k| := abs_pos.mpr hne
    refine ⟨(μ*(p-2*(p-1-g)) - p*(k*(n-k)) + 2*(p-1-g) + (n-2)*v)/(n-2*k),0,?_,le_rfl,.inl rfl,?_⟩
    · rw [abs_div,div_le_iff₀ hD',hσa,abs_le]
      constructor <;> linarith
    · unfold moves
      rw [div_mul_cancel₀ _ hne]
      field_simp
      ring

/-- Collects the upper bounds of Sections 8 and 9 in the cost range in which the coarse boundary is
defined. -/
theorem ramp_attain (hn : 3 ≤ n) (hp : 2 ≤ p) (hk : 0 < k) (hkn : k < n) (hh : 1 ≤ h)
    (hd : ((p*h : ℕ) : ℝ) ≤ 2*c) (hcd : c ≤ ((p*h : ℕ) : ℝ) - h) (hf : 0 ≤ f)
    (h₀ : (f ≤ cutoff p h ((p*h : ℕ) : ℝ) c ∧ coarseBoundary p n k h ((p*h : ℕ) : ℝ) c f ≤ μ) ∨
      (cutoff p h ((p*h : ℕ) : ℝ) c ≤ f ∧
        coarseBoundary p n k h ((p*h : ℕ) : ℝ) c (cutoff p h ((p*h : ℕ) : ℝ) c) ≤ μ)) :
    Attain (n*(p*h)) (k*(p*h)) ![h,p*h] c ![p*μ + 2*f,μ] (ramp p h ((p*h : ℕ) : ℝ) c f) := by
  have hH : (0 : ℝ) < h := by exact_mod_cast hh
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨g,rfl⟩ : ∃ g : ℝ, c = h*g := ⟨c/h,(mul_div_cancel₀ _ hH.ne').symm⟩
  have hgp : (p : ℝ) ≤ 2*g := by
    refine le_of_mul_le_mul_left ?_ hH
    push_cast at hd
    linarith
  have hgb : g ≤ p-1 := by
    refine le_of_mul_le_mul_left ?_ hH
    push_cast at hcd
    linarith
  have hg : 1 ≤ g := by linarith
  have hb : (0 : ℝ) ≤ p-1-g := by linarith
  have hC : 0 < (h : ℝ)+2*(h*g) := by positivity
  have hct := cutoff_returns hp hh hg hgb
  have hbd (v : ℝ) (hv : 0 ≤ v) (hvb : v ≤ p-1-g) :
      coarseBoundary p n k h ((p*h : ℕ) : ℝ) (h*g) (returns p g v) =
        (p*(k*(n-k)) - g*|(n : ℝ)-2*k| - 2*(p-1-g) - (n-2)*v) / (p-2*(p-1-g)) := by
    have hγ : (p : ℝ) - 2*(p-1-g) ≠ 0 := by linarith
    rw [coarseBoundary,ramp_returns hp hh hg hv hvb]
    rw [show ((p*h : ℕ) : ℝ) - 2*(((p*h : ℕ) : ℝ) - h - h*g) = h*(p-2*(p-1-g)) by push_cast; ring,
      show ((p*h : ℕ) : ℝ) * (k*((n : ℝ)-k)) - h*g*|(n : ℝ)-2*k| - 2*(((p*h : ℕ) : ℝ) - h - h*g) -
        (n-2)*(h*v) = h*(p*(k*(n-k)) - g*|(n : ℝ)-2*k| - 2*(p-1-g) - (n-2)*v) by push_cast; ring,
      mul_div_mul_left _ _ hH.ne']
  rcases h₀ with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have hz : returns p g (p-1-g) = 0 := by
      refine sum_eq_zero fun l hl => ?_
      have : (1 : ℝ) ≤ l := by exact_mod_cast (mem_Ico.mp hl).1
      rw [back,max_eq_right (by linarith),zero_div]
    obtain ⟨v,⟨hv,hvb⟩,rfl⟩ := intermediate_value_Icc' hb (returns_continuous p g).continuousOn
      (show f ∈ Set.Icc (returns p g (p-1-g)) (returns p g 0) by rw [hz,← hct]; exact ⟨hf,h₁⟩)
    rw [hbd v hv hvb] at h₂
    obtain ⟨e,θ,he,hθ,hσ,rfl⟩ := offset_exists hn hk hkn (by linarith) hgp h₂
    have := family_attain (φ := 0) hn hp hk hkn hh hgp hgb hv hvb he hθ le_rfl hσ
    rw [ramp_returns hp hh hg hv hvb]
    simpa only [add_zero] using this
  · rw [hct] at h₁ h₂
    rw [hbd 0 le_rfl hb] at h₂
    obtain ⟨e,θ,he,hθ,hσ,rfl⟩ := offset_exists hn hk hkn (by linarith) hgp h₂
    have := family_attain (φ := f - returns p g 0) hn hp hk hkn hh hgp hgb le_rfl hb he hθ
      (sub_nonneg.mpr h₁) hσ
    rw [ramp_eq_zero hC (by rw [hct]; exact h₁)]
    simpa only [add_sub_cancel,mul_zero] using this

end CoarseMoveCountTradeableVolatilitySynthesis
