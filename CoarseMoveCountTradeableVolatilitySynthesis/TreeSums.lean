/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Prefixes

/-!
# Series over lists of moves

A series over all lists of moves is regrouped by the list before the last move. This gives the
balance of the expected masses on the infinite tree.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

variable {F : List Bool → ℝ} {s : ℝ}

/-- Regroups a series over moves by the list of moves before each of them. -/
theorem hasSum_pairs {f : Bool × List Bool → ℝ} (h : HasSum f s) :
    HasSum (fun σ => f (true,σ) + f (false,σ)) s := by
  have h' : HasSum (fun p : List Bool × Bool => f (p.2,p.1)) s :=
    (Equiv.prodComm (List Bool) Bool).hasSum_iff.mpr h
  refine h'.prod_fiberwise fun σ => ?_
  have := hasSum_fintype fun b : Bool => f (b,σ)
  rwa [Fintype.sum_bool] at this

theorem cons_injective : Function.Injective fun p : Bool × List Bool => p.1 :: p.2 := by
  rintro ⟨a,σ⟩ ⟨b,τ⟩ h
  simpa using h

theorem not_cons {σ : List Bool} (h : σ ∉ Set.range fun p : Bool × List Bool => p.1 :: p.2) :
    σ = [] := by
  cases σ with
  | nil => rfl
  | cons b σ => exact absurd ⟨(b,σ),rfl⟩ h

/-- Used to pass between the masses of all lists and the masses of the successors. -/
theorem hasSum_list : HasSum (fun p : Bool × List Bool => F (p.1 :: p.2)) s ↔
    HasSum F (s + F []) := by
  let f := fun σ => F σ - if σ = [] then F [] else 0
  have h₁ : HasSum (fun p : Bool × List Bool => F (p.1 :: p.2)) s ↔ HasSum f s := by
    rw [← cons_injective.hasSum_iff (f := f) (fun σ hσ => by simp [f,not_cons hσ])]
    simp [f,Function.comp_def]
  rw [h₁]
  have h₂ : HasSum (fun σ : List Bool => if σ = [] then F [] else 0) (F []) :=
    hasSum_ite_eq [] (F [])
  constructor
  · intro h
    exact (h.add h₂).congr_fun fun σ => by simp [f]
  · intro h
    simpa [f] using h.sub h₂

/-- The global balance of the infinite tree at one node. -/
theorem hasSum_root (h : Summable F) :
    HasSum (fun σ => F σ - (F (true :: σ) + F (false :: σ))) (F []) := by
  obtain ⟨s,hs⟩ := h
  have h₁ : HasSum (fun p : Bool × List Bool => F (p.1 :: p.2)) (s - F []) :=
    hasSum_list.mpr (by simpa using hs)
  simpa using hs.sub (hasSum_pairs h₁)

end CoarseMoveCountTradeableVolatilitySynthesis
