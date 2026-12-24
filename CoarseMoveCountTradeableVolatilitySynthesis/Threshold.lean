/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Ramp
public import CoarseMoveCountTradeableVolatilitySynthesis.TwoScale

/-!
# The sharp two-scale thresholds

At a cost of at least half the coarse spacing, the attained ramp, its zero tail and the lower bound of
the combined rule give the exact value in the ranges stated in Theorem 2.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

open Net IsGrid
open scoped Classical

variable {n p k h : ℕ} {c c' f μ ν : ℝ}

/-- The step of Section 9 that raises the cost. -/
theorem Attain.costlier {L N x : ℕ} {d : Fin (L+1) → ℕ} {m : Fin (L+1) → ℝ} {v : ℝ}
    (hd : IsGrid N x d) (hc : 0 ≤ c) (hcc : c ≤ c') (h : Attain N x d c m v) :
    Attain N x d c' m v := by
  obtain ⟨Q,hQ,ht,hcap⟩ := h
  refine ⟨Q,hQ,ht,(cap_payoff hd (hc.trans hcc) hQ ht).mpr fun r => ?_⟩
  refine le_trans (integral_mono
    (Game.pure_integrable hQ.1 hd.start_pos hd.start_lt ht (hc.trans hcc) r)
    (Game.pure_integrable hQ.1 hd.start_pos hd.start_lt ht hc r) fun ω => ?_)
    ((cap_payoff hd hc hQ ht).mp hcap r)
  unfold Game.payoff profit
  exact sum_le_sum fun t _ => sub_le_sub_left (mul_le_mul_of_nonneg_right hcc (abs_nonneg _)) _

section
variable (hn : 3 ≤ n) (hp : 2 ≤ p) (hk : 0 < k) (hkn : k < n) (hh : 1 ≤ h)
  (hd : ((p*h : ℕ) : ℝ) ≤ 2*c)
include hn hp hk hkn hh hd

omit hn hk hkn hd in
theorem cutoff_zero (hc : 0 ≤ c) (hcd : ((p*h : ℕ) : ℝ) - h ≤ c) :
    cutoff p h ((p*h : ℕ) : ℝ) c = 0 :=
  le_antisymm (not_lt.mp fun h' => not_lt.mpr hcd
    ((cutoff_pos_iff hp (by exact_mod_cast hh) hc).mp h')) (cutoff_nonneg _ _ _ _)

/-- Covers both cost ranges in which Theorem 2 gives the value zero. -/
theorem zero_attain (hf : cutoff p h ((p*h : ℕ) : ℝ) c ≤ f)
    (h₀ : (c ≤ ((p*h : ℕ) : ℝ) - h ∧
        coarseBoundary p n k h ((p*h : ℕ) : ℝ) c (cutoff p h ((p*h : ℕ) : ℝ) c) ≤ μ) ∨
      (((p*h : ℕ) : ℝ) - h ≤ c ∧ (k : ℝ)*((n : ℝ)-k) ≤ μ)) :
    Attain (n*(p*h)) (k*(p*h)) ![h,p*h] c ![p*μ + 2*f,μ] 0 := by
  have hH : (0 : ℝ) < h := by exact_mod_cast hh
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hD : (2 : ℝ)*h ≤ ((p*h : ℕ) : ℝ) := by push_cast; exact mul_le_mul_of_nonneg_right hpR hH.le
  have hc : 0 ≤ c := by linarith
  have hf₀ : 0 ≤ f := (cutoff_nonneg _ _ _ _).trans hf
  rcases h₀ with ⟨hcd,h₁⟩ | ⟨hcd,h₂⟩
  · have := ramp_attain hn hp hk hkn hh hd hcd hf₀ (.inr ⟨hf,h₁⟩)
    rwa [ramp_eq_zero (by positivity) hf] at this
  · set D : ℝ := ((p*h : ℕ) : ℝ) with hDd
    have hz := cutoff_zero hp hh (c := D-h) (by linarith) le_rfl
    have hB : coarseBoundary p n k h D (D-h) (cutoff p h D (D-h)) ≤ μ := by
      have hr := ramp_nonneg p h D (D-h) (cutoff p h D (D-h))
      have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have h₃ : 0 ≤ (D-h)*|(n : ℝ)-2*k| := mul_nonneg (by linarith) (abs_nonneg _)
      have h₄ := mul_nonneg (by linarith : (0 : ℝ) ≤ n-2) hr
      rw [coarseBoundary,div_le_iff₀ (by linarith)]
      have h₅ := mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ D)
      linarith
    have := ramp_attain (c := D-h) hn hp hk hkn hh (by linarith) le_rfl hf₀
      (.inr ⟨by rw [hz]; exact hf₀,hB⟩)
    rw [ramp_eq_zero (by linarith) (by rw [hz]; exact hf₀)] at this
    exact this.costlier (pair_grid hn hp hk hkn hh) (by linarith) hcd

omit hp hh hd in
theorem square_le : (2 : ℝ) ≤ (k : ℝ)*((n : ℝ)-k) := by
  have h₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h₂ : (1 : ℝ) ≤ n-k := by
    have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
    linarith
  have h₃ : (3 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

theorem boundary_le (hcd : c ≤ ((p*h : ℕ) : ℝ) - h) (f : ℝ) :
    coarseBoundary p n k h ((p*h : ℕ) : ℝ) c f ≤ p*((k : ℝ)*((n : ℝ)-k))/2 := by
  have hH : (0 : ℝ) < h := by exact_mod_cast hh
  refine (boundary_upper (by exact_mod_cast (by omega : 2 ≤ n)) (Nat.cast_nonneg _)
    (by exact_mod_cast hkn.le) hH hd hcd (Nat.cast_nonneg _) p f).trans (le_of_eq ?_)
  push_cast
  field_simp

/-- The upper bound for formula (2). -/
theorem large_attain (hf : 0 ≤ f) (hμ : (p : ℝ)*((k : ℝ)*((n : ℝ)-k)) ≤ μ) :
    Attain (n*(p*h)) (k*(p*h)) ![h,p*h] c ![p*μ + 2*f,μ] (ramp p h ((p*h : ℕ) : ℝ) c f) := by
  have hH : (0 : ℝ) < h := by exact_mod_cast hh
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hF := square_le hn hk hkn
  have hc : 0 ≤ c := by have := Nat.cast_nonneg (α := ℝ) (p*h); linarith
  have hB (hcd : c ≤ ((p*h : ℕ) : ℝ) - h) (f : ℝ) := (boundary_le hn hp hk hkn hh hd hcd f).trans
    (show p*((k : ℝ)*((n : ℝ)-k))/2 ≤ μ by nlinarith)
  rcases le_total f (cutoff p h ((p*h : ℕ) : ℝ) c) with h₀ | h₀
  · rcases le_total c (((p*h : ℕ) : ℝ) - h) with hcd | hcd
    · exact ramp_attain hn hp hk hkn hh hd hcd hf (.inl ⟨h₀,hB hcd f⟩)
    · have hz := cutoff_zero hp hh hc hcd
      rw [ramp_eq_zero (by positivity) (by rw [hz]; exact hf)]
      exact zero_attain hn hp hk hkn hh hd (by rw [hz]; exact hf) (.inr ⟨hcd,by nlinarith⟩)
  · rw [ramp_eq_zero (by positivity) h₀]
    exact zero_attain hn hp hk hkn hh hd h₀ ((le_total c (((p*h : ℕ) : ℝ) - h)).imp
      (fun h => ⟨h,hB h _⟩) fun h => ⟨h,by nlinarith⟩)

end

/-- Translates a bound for the two-scale grid into the notation of Theorem 2. -/
theorem Attain.pair {N x a b : ℕ} {v : ℝ} (h : Attain N x ![a,b] c ![ν,μ] v) :
    ∃ Q ∈ lawsWithMean N x b μ, HasMeanCount N a ν Q ∧
      Integrable (fun ω => (settleTime N ω : ℝ)) Q ∧ CapsEveryRule N c Q (v : EReal) := by
  obtain ⟨Q,hQ,ht,hc⟩ := h
  exact ⟨Q,⟨hQ.1,hQ.2 1⟩,hQ.2 0,ht,hc⟩

/-- Every equality in Theorem 2 is attained by one price law with a finite expected settlement time,
which bounds the expected profit of every rule by the value. The setting is that of
`joint_move_count_threshold`. The four parts are the value `R(f)` for `μ ≥ p F` or for `c ≤ d - h`,
`f ≤ f_*`, `μ ≥ B(f)`; the value `0` for `c ≤ d - h`, `f ≥ f_*`, `μ ≥ B(f_*)`; the value `0` for
`c ≥ d - h`, `μ ≥ F`; and the value `0` for either mean alone when `μ ≥ p F`. -/
theorem two_scale_attaining_laws {n p k h : ℕ} {c μ ν : ℝ} (hn : 3 ≤ n) (hp : 2 ≤ p) (hk : 0 < k)
    (hkn : k < n) (hh : 1 ≤ h) (hc : ((p * h : ℕ) : ℝ) ≤ 2 * c)
    (hμ : ((min k (n - k) : ℕ) : ℝ) ≤ μ) (hν : (p : ℝ) * μ ≤ ν) :
    let d := p * h
    let N := n * d
    let x := k * d
    let F := (k : ℝ) * ((n : ℝ) - k)
    let f := (ν - (p : ℝ) * μ) / 2
    let t := cutoff p h d c
    let B := coarseBoundary p n k h d c
    ((p : ℝ) * F ≤ μ ∨ (c ≤ (d : ℝ) - h ∧ f ≤ t ∧ B f ≤ μ) →
      ∃ Q ∈ lawsWithMean N x d μ, HasMeanCount N h ν Q ∧
        Integrable (fun ω => (settleTime N ω : ℝ)) Q ∧
        CapsEveryRule N c Q ((ramp p h d c f : ℝ) : EReal)) ∧
    ((c ≤ (d : ℝ) - h ∧ t ≤ f ∧ B t ≤ μ) ∨ ((d : ℝ) - h ≤ c ∧ F ≤ μ) →
      ∃ Q ∈ lawsWithMean N x d μ, HasMeanCount N h ν Q ∧
        Integrable (fun ω => (settleTime N ω : ℝ)) Q ∧ CapsEveryRule N c Q 0) ∧
    ((p : ℝ) * F ≤ μ →
      (∃ Q ∈ lawsWithMean N x d μ,
        Integrable (fun ω => (settleTime N ω : ℝ)) Q ∧ CapsEveryRule N c Q 0) ∧
      ∃ Q ∈ lawsWithMean N x h ν,
        Integrable (fun ω => (settleTime N ω : ℝ)) Q ∧ CapsEveryRule N c Q 0) := by
  intro d N x F f t B
  have hH : (0 : ℝ) < h := by exact_mod_cast hh
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hcR : (0 : ℝ) ≤ c := by have := Nat.cast_nonneg (α := ℝ) (p*h); linarith
  have hf : 0 ≤ f := by change 0 ≤ (ν-p*μ)/2; linarith
  have hνf : (p : ℝ)*μ + 2*f = ν := by change (p : ℝ)*μ + 2*((ν-p*μ)/2) = ν; ring
  have hF : 2 ≤ F := square_le hn hk hkn
  refine ⟨fun h₀ => ?_,fun h₀ => ?_,fun h₀ => ⟨?_,?_⟩⟩
  · have : Attain N x ![h,d] c ![p*μ+2*f,μ] (ramp p h d c f) := by
      rcases h₀ with h₀ | ⟨h₁,h₂,h₃⟩
      · exact large_attain hn hp hk hkn hh hc hf h₀
      · exact ramp_attain hn hp hk hkn hh hc h₁ hf (.inl ⟨h₂,h₃⟩)
    rw [hνf] at this
    exact this.pair
  · have : Attain N x ![h,d] c ![p*μ+2*f,μ] 0 := by
      rcases h₀ with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂⟩
      · exact zero_attain hn hp hk hkn hh hc h₂ (.inl ⟨h₁,h₃⟩)
      · have hz : t = 0 := cutoff_zero hp hh hcR h₁
        exact zero_attain hn hp hk hkn hh hc (hz.le.trans hf) (.inr ⟨h₁,h₂⟩)
    rw [hνf] at this
    exact this.pair
  · have := large_attain (f := t) hn hp hk hkn hh hc (cutoff_nonneg _ _ _ _) h₀
    rw [ramp_eq_zero (by positivity) le_rfl] at this
    obtain ⟨Q,hQ,_,ht,hq⟩ := this.pair
    exact ⟨Q,hQ,ht,hq⟩
  · have ht : t ≤ p := by
      refine (fold_max_le _).mpr ⟨by linarith,fun j hj => ?_⟩
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
      have h₁ : (1 : ℝ) ≤ j := by exact_mod_cast h₁
      have h₂ : (j : ℝ) ≤ p := by exact_mod_cast h₂.le
      have hC : 0 < (h : ℝ)+2*c := by positivity
      have h₃ := mul_nonneg (sub_nonneg.mpr h₁) hH.le
      rw [div_le_iff₀ hC]
      exact (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans
        (mul_le_mul_of_nonneg_right h₂ hC.le)
    have hz : 0 ≤ t := cutoff_nonneg _ _ _ _
    have h₁ : (p : ℝ)*F/2 ≤ (ν-2*t)/p := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have := zero_attain (f := t) (μ := (ν-2*t)/p) hn hp hk hkn hh hc le_rfl
      ((le_total c (((p*h : ℕ) : ℝ) - h)).imp
        (fun h₂ => ⟨h₂,(boundary_le hn hp hk hkn hh hc h₂ _).trans h₁⟩)
        fun h₂ => ⟨h₂,le_trans (by nlinarith) h₁⟩)
    rw [mul_div_cancel₀ _ (by linarith : (p : ℝ) ≠ 0),sub_add_cancel] at this
    obtain ⟨Q,hQ,ht,hq⟩ := this
    exact ⟨Q,⟨hQ.1,hQ.2 0⟩,ht,hq⟩

/-- The sharp joint threshold and the worked example. The grid has `n ≥ 3` coarse steps of `d = p h`
ticks with `p ≥ 2` and `h ≥ 1`, the price starts at `x = k d` with `0 < k < n`, the cost is at least
`d / 2`, and the means `μ = E K_d ≥ min (k, n - k)` and `ν = E K_h ≥ p μ` are any feasible ones. Write
`F = k (n - k)`, `f = (ν - p μ) / 2` and `t = f_*`.

* For `μ ≥ p F` the value is `R(f)`. It is positive exactly for `f < t`, and `t > 0` exactly for
  `c < d - h`. Either mean alone gives the value zero.
* For `c ≤ d - h` and `f ≤ t`, the value is `R(f)` if and only if `μ ≥ B(f)`, and for `μ < B(f)` it is
  larger.
* For `c ≤ d - h`, `f ≥ t` and `μ ≥ B(t)` the value is zero.
* For `c ≥ d - h` and `μ ≥ F` the value is zero.

In the example `N = 24`, `x = 8`, `h = 1`, `d = 8`, `c = 4` and `μ = 16`. The value is `3` for
`ν = 128`, it is `1 / 2` for `ν = 129`, and it is `0` for every `ν ≥ 388 / 3`. -/
theorem joint_move_count_threshold :
    (∀ (n p k h : ℕ) (c μ ν : ℝ), 3 ≤ n → 2 ≤ p → 0 < k → k < n → 1 ≤ h →
      let d := p * h
      let N := n * d
      let x := k * d
      let F := (k : ℝ) * ((n : ℝ) - k)
      let f := (ν - (p : ℝ) * μ) / 2
      let t := cutoff p h d c
      let B := coarseBoundary p n k h d c
      let V := jointValue N x h d c ν μ
      let R : EReal := (ramp p h d c f : ℝ)
      (d : ℝ) ≤ 2 * c → ((min k (n - k) : ℕ) : ℝ) ≤ μ → (p : ℝ) * μ ≤ ν →
      ((p : ℝ) * F ≤ μ → V = R ∧ (0 < V ↔ f < t) ∧ (0 < t ↔ c < (d : ℝ) - h) ∧
        guaranteedValue N c (lawsWithMean N x d μ) = 0 ∧
        guaranteedValue N c (lawsWithMean N x h ν) = 0) ∧
      (c ≤ (d : ℝ) - h → f ≤ t → (V = R ↔ B f ≤ μ) ∧ (μ < B f → R < V)) ∧
      (c ≤ (d : ℝ) - h → t ≤ f → B t ≤ μ → V = 0) ∧
      ((d : ℝ) - h ≤ c → F ≤ μ → V = 0)) ∧
    (jointValue 24 8 1 8 4 128 16 = 3 ∧ jointValue 24 8 1 8 4 129 16 = ((1 / 2 : ℝ) : EReal) ∧
      ∀ ν : ℝ, 388 / 3 ≤ ν → jointValue 24 8 1 8 4 ν 16 = 0) := by
  refine ⟨fun n p k h c μ ν hn hp hk hkn hh => ?_,example_joint_values⟩
  intro d N x F f t B V R hc hμ hν
  have hH : (0 : ℝ) < h := by exact_mod_cast hh
  have hcR : (0 : ℝ) ≤ c := by have := Nat.cast_nonneg (α := ℝ) (p*h); linarith
  have hf : 0 ≤ f := by change 0 ≤ (ν-p*μ)/2; linarith
  have hR : R ≤ V := ramp_le_joint hn hk hkn hh hcR p ν μ
  have hV : 0 ≤ V := value_nonneg _ _ _
  obtain ⟨h₁,h₂,h₃⟩ := two_scale_attaining_laws hn hp hk hkn hh hc hμ hν
  have hup (h₀ : (p : ℝ)*F ≤ μ ∨ (c ≤ (d : ℝ)-h ∧ f ≤ t ∧ B f ≤ μ)) : V = R := by
    obtain ⟨Q,hQ,hQ',_,hq⟩ := h₁ h₀
    exact le_antisymm (value_le_cap ⟨hQ,hQ'⟩ hq) hR
  have hzero (h₀ : (c ≤ (d : ℝ)-h ∧ t ≤ f ∧ B t ≤ μ) ∨ ((d : ℝ)-h ≤ c ∧ F ≤ μ)) : V = 0 := by
    obtain ⟨Q,hQ,hQ',_,hq⟩ := h₂ h₀
    exact le_antisymm (value_le_cap ⟨hQ,hQ'⟩ hq) hV
  refine ⟨fun h₀ => ?_,fun hcd hft => ?_,fun hcd hft hB => hzero (.inl ⟨hcd,hft,hB⟩),
    fun hcd hF => hzero (.inr ⟨hcd,hF⟩)⟩
  · obtain ⟨⟨P,hP,_,hP'⟩,⟨Q,hQ,_,hQ'⟩⟩ := h₃ h₀
    refine ⟨hup (.inl h₀),?_,cutoff_pos_iff hp hH hcR,
      le_antisymm (value_le_cap hP hP') (value_nonneg _ _ _),
      le_antisymm (value_le_cap hQ hQ') (value_nonneg _ _ _)⟩
    rw [hup (.inl h₀)]
    exact EReal.coe_pos.trans (ramp_pos_iff (by positivity) hf)
  · have hlt (h₀ : μ < B f) : R < V := ramp_lt_joint hn hp hk hkn hh hc hcd hμ hν hft h₀
    exact ⟨⟨fun he => not_lt.mp fun h₀ => (hlt h₀).ne he.symm,fun h₀ => hup (.inr ⟨hcd,hft,h₀⟩)⟩,hlt⟩

end CoarseMoveCountTradeableVolatilitySynthesis
