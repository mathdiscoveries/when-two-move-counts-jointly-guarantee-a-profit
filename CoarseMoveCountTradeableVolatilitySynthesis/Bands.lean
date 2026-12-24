/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Moves
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.CompleteLatticeIntervals

/-!
# Shadow prices of one price law

On the tree of move lists we choose prices in the transaction band that equal the conditional mean
of the next price, moved into the band. The rule that is long after a positive drift, short after a
negative drift and otherwise keeps its position trades only at the edge of the band where its
trades cost nothing extra, so its expected profit is the total absolute drift.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

open scoped Classical

variable {P v S : List Bool → ℝ} {g : ℝ} {I : List Bool → Prop}

/-- The weighted change of the price `S` in the move after `σ`. -/
def treeDrift (P S : List Bool → ℝ) (σ : List Bool) : ℝ :=
  P (true :: σ) * S (true :: σ) + P (false :: σ) * S (false :: σ) - P σ * S σ

/-- Prices in the band around `v` that are fixed under conditional means moved into the band. -/
structure Banded (P v : List Bool → ℝ) (g : ℝ) (I : List Bool → Prop) (S : List Bool → ℝ) :
    Prop where
  near : ∀ σ, |S σ - v σ| ≤ g
  exact : ∀ σ, ¬ I σ → S σ = v σ
  high : ∀ σ, I σ → 0 < treeDrift P S σ → S σ = v σ + g
  low : ∀ σ, I σ → treeDrift P S σ < 0 → S σ = v σ - g

theorem band_apply {E S A B p : ℝ} (hp : 0 < p) (hAB : A ≤ B) (h : S = max A (min B (E / p))) :
    (0 < E - p * S → S = B) ∧ (E - p * S < 0 → S = A) := by
  have he : p * (E / p) = E := mul_div_cancel₀ _ hp.ne'
  constructor
  · intro hd
    have h₁ : S < E / p := by
      by_contra! hn
      have := mul_le_mul_of_nonneg_left hn hp.le
      linarith
    rcases le_total B (E / p) with h₂ | h₂
    · rw [h,min_eq_left h₂,max_eq_right hAB]
    · rw [min_eq_right h₂] at h
      exact absurd (h ▸ le_max_right A (E/p)) (not_le.mpr h₁)
  · intro hd
    have h₁ : E / p < S := by
      by_contra! hn
      have := mul_le_mul_of_nonneg_left hn hp.le
      linarith
    rcases le_total A (min B (E / p)) with h₂ | h₂
    · rw [max_eq_right h₂] at h
      exact absurd (h ▸ min_le_right B (E/p)) (not_le.mpr h₁)
    · rw [h,max_eq_left h₂]

/-- Uses the Knaster–Tarski fixed point theorem, so no truncation of the tree or passage to a limit
is needed. -/
theorem bands_exist (hP : ∀ σ, 0 ≤ P σ) (hg : 0 ≤ g)
    (hb : ∀ σ, I σ → P σ = P (true :: σ) + P (false :: σ)) : ∃ S, Banded P v g I S := by
  let _ (σ) : Fact (v σ - g ≤ v σ + g) := ⟨by linarith⟩
  let X := ∀ σ : List Bool, Set.Icc (v σ - g) (v σ + g)
  let mean := fun (S : X) (σ : List Bool) =>
    (P (true :: σ) * (S (true :: σ)).1 + P (false :: σ) * (S (false :: σ)).1) / P σ
  let F : X →o X :=
    { toFun := fun S σ => if I σ then
          ⟨max (v σ - g) (min (v σ + g) (mean S σ)),le_max_left _ _,
            max_le (by linarith) (min_le_left _ _)⟩
        else ⟨v σ,by linarith,by linarith⟩
      monotone' := by
        intro S T h σ
        dsimp only
        split
        · apply Subtype.mk_le_mk.mpr
          refine max_le_max le_rfl (min_le_min le_rfl ?_)
          refine div_le_div_of_nonneg_right ?_ (hP σ)
          exact add_le_add (mul_le_mul_of_nonneg_left (h _) (hP _))
            (mul_le_mul_of_nonneg_left (h _) (hP _))
        · exact le_rfl }
  obtain ⟨S,hS⟩ : ∃ S : X, F S = S := ⟨F.lfp,F.map_lfp⟩
  have hval (σ) (hi : I σ) : (S σ).1 = max (v σ - g) (min (v σ + g) (mean S σ)) := by
    conv_lhs => rw [← hS]
    change (if I σ then _ else _ : Set.Icc (v σ - g) (v σ + g)).1 = _
    rw [ite_eq_left hi]
  have hout (σ) (hi : ¬ I σ) : (S σ).1 = v σ := by
    conv_lhs => rw [← hS]
    change (if I σ then _ else _ : Set.Icc (v σ - g) (v σ + g)).1 = _
    rw [ite_eq_right hi]
  have hz (σ) (hi : I σ) (h : P σ = 0) : treeDrift P (fun σ => (S σ).1) σ = 0 := by
    have := hb σ hi
    have h₁ : P (true :: σ) = 0 := by linarith [hP (true :: σ),hP (false :: σ)]
    have h₂ : P (false :: σ) = 0 := by linarith [hP (true :: σ),hP (false :: σ)]
    simp [treeDrift,h,h₁,h₂]
  refine ⟨fun σ => (S σ).1,fun σ => abs_le.mpr ⟨?_,?_⟩,hout,fun σ hi h => ?_,fun σ hi h => ?_⟩
  · linarith [(S σ).2.1]
  · linarith [(S σ).2.2]
  · have hp : 0 < P σ := (hP σ).lt_of_ne' fun h' => h.ne' (hz σ hi h')
    exact (band_apply hp (by linarith) (hval σ hi)).1 h
  · have hp : 0 < P σ := (hP σ).lt_of_ne' fun h' => h.ne (hz σ hi h')
    exact (band_apply hp (by linarith) (hval σ hi)).2 h

/-- The position with the sign of the last nonzero drift. -/
noncomputable def follow (D : List Bool → ℝ) : List Bool → ℝ
  | [] => if 0 < D [] then 1 else if D [] < 0 then -1 else 0
  | b :: σ => if 0 < D (b :: σ) then 1 else if D (b :: σ) < 0 then -1 else follow D σ

theorem follow_eq (D : List Bool → ℝ) (σ) :
    follow D σ = if 0 < D σ then 1 else if D σ < 0 then -1 else prior (follow D) σ := by
  cases σ <;> rfl

theorem follow_bound (D : List Bool → ℝ) (σ) : |follow D σ| ≤ 1 := by
  induction σ with
  | nil =>
    rw [follow]
    split
    · simp
    · split <;> simp
  | cons b σ ih =>
    rw [follow]
    split
    · simp
    · split
      · simp
      · exact ih

theorem follow_drift (D : List Bool → ℝ) (σ) : follow D σ * D σ = |D σ| := by
  rw [follow_eq]
  split
  · rename_i h; rw [one_mul,abs_of_pos h]
  · split
    · rename_i h; rw [neg_one_mul,abs_of_neg h]
    · rename_i h h'
      have : D σ = 0 := le_antisymm (not_lt.mp h) (not_lt.mp h')
      simp [this]

/-- This is the equality case of the comparison (3) for the rule that follows the drift. -/
theorem Banded.trade (h : Banded P v g I S) {σ} (hi : I σ) :
    let G := follow (treeDrift P S)
    S σ * (G σ - prior G σ) = v σ * (G σ - prior G σ) + g * |G σ - prior G σ| := by
  dsimp only
  have hp : |prior (follow (treeDrift P S)) σ| ≤ 1 := by
    cases σ
    · simp [prior]
    · exact follow_bound _ _
  have hp' := abs_le.mp hp
  rw [follow_eq]
  split
  · rename_i hd
    rw [h.high σ hi hd,abs_of_nonneg (by linarith)]
    ring
  · split
    · rename_i hd
      rw [h.low σ hi hd,abs_of_nonpos (by linarith)]
      ring
    · simp

/-- Sums `Banded.trade` along the record. The price and its shadow agree at settlement, so no
boundary term is left. -/
theorem Banded.gain (h : Banded P v g I S) {τ} (hτ : ∀ b σ, b :: σ <:+ τ → I σ) (he : ¬ I τ) :
    let G := follow (treeDrift P S)
    along (fun p => G p.2 * (v (p.1 :: p.2) - v p.2) - g * |G p.2 - prior G p.2|) τ =
      along (fun p => G p.2 * (S (p.1 :: p.2) - S p.2)) τ := by
  intro G
  suffices ∀ τ, (∀ b σ, b :: σ <:+ τ → I σ) →
      along (fun p => G p.2 * (v (p.1 :: p.2) - v p.2) - g * |G p.2 - prior G p.2|) τ -
        prior G τ * v τ = along (fun p => G p.2 * (S (p.1 :: p.2) - S p.2)) τ - prior G τ * S τ by
    have := this τ hτ
    rw [h.exact τ he] at this
    linarith
  intro τ hτ
  induction τ with
  | nil => simp [along,prior]
  | cons b σ ih =>
    have h₁ := ih fun b' σ' hs => hτ b' σ' (hs.trans (List.suffix_cons _ _))
    have h₂ := h.trade (hτ b σ List.suffix_rfl)
    dsimp only at h₂
    change S σ * (G σ - prior G σ) = v σ * (G σ - prior G σ) + g * |G σ - prior G σ| at h₂
    rw [along,along,prior]
    dsimp only
    linarith only [h₁,h₂]

end CoarseMoveCountTradeableVolatilitySynthesis
