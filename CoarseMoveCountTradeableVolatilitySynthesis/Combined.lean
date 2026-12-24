/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Attempts
public import CoarseMoveCountTradeableVolatilitySynthesis.ProgramValue
public import CoarseMoveCountTradeableVolatilitySynthesis.Envelope

/-!
# Profit of the combined rule on two scales

The joint value with two prescribed means is the value of the two-scale grid. The combined position
gives a lower bound. For a cost between half the coarse spacing and the difference of the two
spacings, and a half excess of the fine mean up to the cutoff, it exceeds the ramp when the coarse
mean is below the boundary.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

open Net IsGrid
open scoped Classical

variable {n p k h j : ℕ} {c μ ν : ℝ}

/-- Lets the theorems on nested grids be used for the two scales `h` and `p h`. -/
theorem pair_grid (hn : 3 ≤ n) (hp : 2 ≤ p) (hk : 0 < k) (hkn : k < n) (hh : 1 ≤ h) :
    IsGrid (n*(p*h)) (k*(p*h)) ![h,p*h] := by
  have hd : 0 < p*h := Nat.mul_pos (by omega) hh
  have hlt : h < p*h := by nlinarith
  refine ⟨Nat.mul_pos hk hd,Nat.mul_lt_mul_of_pos_right hkn hd,hh,?_,?_,dvd_mul_left _ _,
    dvd_mul_left _ _,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact hlt | exact absurd hij (by decide)
  · intro i
    fin_cases i
    exact dvd_mul_left _ _
  · change 3 ≤ n*(p*h)/(p*h)
    rwa [Nat.mul_div_cancel _ hd]

theorem pair_feasible (hp : 2 ≤ p) (hh : 1 ≤ h) (hμ : ((min k (n-k) : ℕ) : ℝ) ≤ μ)
    (hν : (p : ℝ) * μ ≤ ν) : ∀ i, 0 ≤ gap (n*(p*h)) (k*(p*h)) ![h,p*h] ![ν,μ] i := by
  have hd : 0 < p*h := Nat.mul_pos (by omega) hh
  intro i
  fin_cases i
  · have h₀ : (h : ℝ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
    simpa [gap,mul_div_cancel_right₀ _ h₀] using sub_nonneg.mpr hν
  · simpa [gap,← Nat.sub_mul,Nat.mul_div_cancel _ hd] using sub_nonneg.mpr hμ

theorem pair_laws (N x a b : ℕ) : {Q | Q ∈ lawsWithMean N x b μ ∧ HasMeanCount N a ν Q} =
    lawsWithMeans N x ![a,b] ![ν,μ] := by
  ext Q
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    exact ⟨h₁,Fin.forall_fin_two.mpr ⟨h₃,h₂⟩⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨⟨h₁,h₂ 1⟩,h₂ 0⟩

theorem joint_eq (N x a b : ℕ) : jointValue N x a b c ν μ =
    guaranteedValue N c (lawsWithMeans N x ![a,b] ![ν,μ]) := by
  rw [jointValue,pair_laws]

theorem pair_scales (hh : 1 ≤ h) : scales ![h,p*h] = duo p := by
  funext i
  fin_cases i
  · exact Nat.div_self hh
  · exact Nat.mul_div_cancel _ hh

theorem pair_units (hh : 1 ≤ h) (r : ℕ) : r*(p*h) / (![h,p*h] : Fin 2 → ℕ) 0 = r*p := by
  change r*(p*h)/h = r*p
  rw [← mul_assoc,Nat.mul_div_cancel _ hh]

/-- The bound (9) of Section 7 as a statement about the joint value. It is read off the net of an
optimal flow, so no trading rule is constructed here. -/
theorem combined_bound (hn : 3 ≤ n) (hp : 2 ≤ p) (hk : 0 < k) (hkn : k < n) (hh : 1 ≤ h)
    (hc : 0 ≤ c) (hμ : ((min k (n-k) : ℕ) : ℝ) ≤ μ) (hν : (p : ℝ) * μ ≤ ν) (hj : 1 ≤ j) (hjp : j < p) :
    (((2*j*((p*h : ℕ) - h - c - ((j : ℝ)-1)*h/2 - (h+2*c)*((ν-p*μ)/2)/j) +
      ((p*h : ℕ) * (k*((n : ℝ)-k)) - ((p*h : ℕ) - 2*((p*h : ℕ)-h-c))*μ - c*|(n : ℝ)-2*k| -
        2*((p*h : ℕ)-h-c))) / (2*j+n-2) : ℝ) : EReal) ≤
      jointValue (n*(p*h)) (k*(p*h)) h (p*h) c ν μ := by
  obtain ⟨F,A,b,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hv⟩ :=
    optimal_net (pair_grid hn hp hk hkn hh) hc (pair_feasible hp hh hμ hν)
  rw [joint_eq,hv,EReal.coe_le_coe_iff]
  have hH : (0 : ℝ) < h := by exact_mod_cast hh
  let g := c/(h : ℝ)
  have hg : 0 ≤ g := div_nonneg hc hH.le
  have hgc : c = h*g := (mul_div_cancel₀ _ hH.ne').symm
  rw [pair_scales hh,pair_units hh] at h₁
  rw [pair_scales hh] at h₄
  rw [pair_units hh] at h₂ h₅
  change IsNet (n*p) (duo p) g F A at h₁
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hS : (0 : ℝ) < 2*j+n-2 := by linarith
  have hb (e) (he : F e ≠ 0) := cash_bound hp hj hjp hg (h₁.move e he) (h₄ e he) (h₅ e he 1)
  have hpos := h₁.position (y := k*p) h₂ h₃ h₆ hS (tilt n p j) (fun e he => (hb e he).1)
  have hpot := h₁.potential (y := k*p) h₂ h₃ (level n p j g)
    ![-(1+2*g),(1+2*g)*p-(2+2*g-p)] (κ := Net.cash (n*p) g (tilt n p j)) (fun e he => by
      have hne : e.1.1 0 ≠ e.2.1 0 := by
        have := (move_price (q := duo p) rfl (h₁.move e he)).1
        omega
      rw [Fin.sum_univ_two,ite_eq_left hne]
      simpa using (hb e he).2)
  have hp₀ : 0 < p := by omega
  have e₁ : tilt n p j (fun _ => ((k*p : ℕ) : ℤ)) = 2*k-n := by
    rw [tilt_eq (i := k) (δ := 1) (l := 0) hp₀ (.inl rfl) (by push_cast; ring) (by push_cast; ring)]
    simp
  have e₂ : level n p j g (fun _ => ((k*p : ℕ) : ℤ)) =
      -(p*(k : ℝ)^2) - (2*j*(p-1-g) - j^2 + j - 2*(p-1-g)) := by
    rw [level_eq (i := k) (δ := 1) (l := 0) hp₀ (.inl rfl) (by push_cast; ring) (by push_cast; ring)]
    simp
  rw [e₁] at hpos
  rw [e₂,Fin.sum_univ_two,h₇,h₇] at hpot
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at hpot
  rw [div_le_iff₀ hS]
  have h₀ : |(n : ℝ)-2*k| = |2*(k : ℝ)-n| := abs_sub_comm _ _
  have hjc : 2*j*((p*h : ℕ) - h - c - ((j : ℝ)-1)*h/2 - (h+2*c)*((ν-p*μ)/2)/j) =
      2*j*((p*h : ℕ) - h - c) - j*(j-1)*h - (h+2*c)*(ν-p*μ) := by
    field_simp
  rw [h₀,hjc]
  change _ ≤ (h : ℝ)*b*(2*j+n-2)
  have := mul_le_mul_of_nonneg_left (add_le_add hpos hpot) hH.le
  rw [hgc]
  push_cast at this ⊢
  linarith

/-- The strict inequality below the boundary in Theorem 2, from `combined_bound` for a line that
attains the ramp. -/
theorem ramp_lt_joint (hn : 3 ≤ n) (hp : 2 ≤ p) (hk : 0 < k) (hkn : k < n) (hh : 1 ≤ h)
    (hd : ((p*h : ℕ) : ℝ) ≤ 2*c) (hcd : c ≤ (p*h : ℕ) - h)
    (hμ : ((min k (n-k) : ℕ) : ℝ) ≤ μ) (hν : (p : ℝ) * μ ≤ ν)
    (hf : (ν-p*μ)/2 ≤ cutoff p h (p*h : ℕ) c)
    (hB : μ < coarseBoundary p n k h (p*h : ℕ) c ((ν-p*μ)/2)) :
    ((ramp p h (p*h : ℕ) c ((ν-p*μ)/2) : ℝ) : EReal) <
      jointValue (n*(p*h)) (k*(p*h)) h (p*h) c ν μ := by
  have hH : (0 : ℝ) < h := by exact_mod_cast hh
  have hc : 0 ≤ c := by have := Nat.cast_nonneg (α := ℝ) (p*h); linarith
  have hC : 0 < (h : ℝ)+2*c := by positivity
  set f := (ν-p*μ)/2 with hfd
  have hf₀ : 0 ≤ f := by rw [hfd]; linarith
  set D : ℝ := ((p*h : ℕ) : ℝ) with hD
  -- a line of the ramp that attains its value
  obtain ⟨j,hj,hline⟩ : ∃ j ∈ Ico 1 p, ramp p h D c f ≤
      D - h - c - ((j : ℝ)-1)*h/2 - (h+2*c)*f/j := by
    obtain h₀ | h₀ := (le_fold_max _).mp (le_refl (ramp p h D c f))
    · have hz : ramp p h D c f = 0 := le_antisymm h₀ (ramp_nonneg _ _ _ _ _)
      have hfc : f = cutoff p h D c := by
        refine le_antisymm hf (not_lt.mp fun hlt => ?_)
        exact ((ramp_pos_iff hC hf₀).mpr hlt).ne' hz
      obtain h₁ | ⟨j,hj,h₁⟩ := (le_fold_max _).mp (le_refl (cutoff p h D c))
      · have : f = 0 := le_antisymm (hfc.le.trans h₁) hf₀
        refine ⟨1,mem_Ico.mpr ⟨le_rfl,by omega⟩,?_⟩
        rw [hz,this]
        simp
        linarith
      · refine ⟨j,hj,?_⟩
        have hj' : (0 : ℝ) < j := by exact_mod_cast (mem_Ico.mp hj).1
        have h₂ : f ≤ j*(D-h-c-((j : ℝ)-1)*h/2)/(h+2*c) := hfc.le.trans h₁
        rw [le_div_iff₀ hC] at h₂
        rw [hz,sub_nonneg,div_le_iff₀ hj']
        linarith
    · exact h₀
  have hj' := mem_Ico.mp hj
  refine lt_of_lt_of_le ?_ (combined_bound hn hp hk hkn hh hc hμ hν hj'.1 hj'.2)
  rw [EReal.coe_lt_coe_iff]
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj'.1
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hS : (0 : ℝ) < 2*j+n-2 := by linarith
  have hγ : 0 < D - 2*(D-h-c) := by linarith
  rw [lt_div_iff₀ hS]
  rw [coarseBoundary,lt_div_iff₀ hγ] at hB
  have := mul_le_mul_of_nonneg_left hline (by linarith : (0 : ℝ) ≤ 2*j)
  linarith

end CoarseMoveCountTradeableVolatilitySynthesis
