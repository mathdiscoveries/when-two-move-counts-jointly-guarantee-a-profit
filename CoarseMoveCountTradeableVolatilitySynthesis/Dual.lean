/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.ProgramMinimum

/-!
# Supporting inequalities of the flow cone

A linear form nonnegative on the cone gives a potential at each copy and a
coefficient on each outgoing drift. We keep the cost coefficient explicit so
zero-cost forms can also test feasibility.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


namespace LP
open scoped Classical
noncomputable section
variable {L M y : ℕ} {q : Fin (L+1) → ℕ} {g : ℝ}

/-- One coordinate in the balance equations. -/
def balDir (u : Node L) : Data L := (0,0,0,0,Pi.single u 1,0)

/-- One coordinate in the outgoing drift vector. -/
def driftDir (u : Node L) : Data L := (0,0,0,0,0,Pi.single u 1)

/-- Coefficients for a homogeneous supporting inequality, including the case
where the coefficient of the objective is zero. -/
structure Support (M y : ℕ) (q : Fin (L+1) → ℕ) (g : ℝ) (l : Data L →ₗ[ℝ] ℝ) : Prop where
  valid : ∀ z, system M y q g z → 0 ≤ l z

variable {l : Data L →ₗ[ℝ] ℝ}

/-- Starting guarantee and count prices act with the opposite sign to the cost. -/
def price (l : Data L →ₗ[ℝ] ℝ) (i : Fin (L+1)) := -l (countDir i)

/-- Count charge for one base edge. -/
def charge (l : Data L →ₗ[ℝ] ℝ) (a b : Fin (L+1) → ℤ) :=
  ∑ i, if a i ≠ b i then price l i else 0

/-- Continuation potential on labeled copies. -/
def pot (l : Data L →ₗ[ℝ] ℝ) (u : Node L) := -l (balDir u)

theorem Support.base (h : Support M y q g l) {z}
    (hz : residual ((copies M y q g).filter fun u => u.1 ≠ fun _ => (y : ℤ))
      ((copies M y q g).filter fun u => 0 < u.1 0 ∧ u.1 0 < (M : ℤ)) z) : 0 ≤ l z :=
  h.valid _ ⟨0,by simp,0,by simp,by simpa using hz⟩

theorem Support.cost (h : Support M y q g l) : 0 ≤ l (costDir L) := by
  apply h.base
  simp [residual,costDir]

theorem Support.terminal (h : Support M y q g l) (u : Node L)
    (hu : ¬ (0 < u.1 0 ∧ u.1 0 < (M : ℤ))) : pot l u = 0 := by
  have he (v : Node L) (hv : 0 < v.1 0 ∧ v.1 0 < (M : ℤ)) : v ≠ u :=
    fun hvu => hu (hvu ▸ hv)
  have h₁ : 0 ≤ l (balDir u) := by
    apply h.base
    simp [residual,balDir,Pi.single_apply]
    exact fun v s _ hv hv' => he (v,s) ⟨hv,hv'⟩
  have h₂ : 0 ≤ l (-balDir u) := by
    apply h.base
    simp [residual,balDir,Pi.single_apply]
    exact fun v s _ hv hv' => he (v,s) ⟨hv,hv'⟩
  rw [map_neg] at h₂
  unfold pot
  linarith

theorem Support.drift (h : Support M y q g l) (u : Node L) :
    |l (driftDir u)| ≤ l (costDir L) := by
  have hb (s : Finset (Node L)) : (∑ v ∈ s, |(Pi.single u (1 : ℝ) : Node L → ℝ) v|) ≤ 1 := by
    simp [Pi.single_apply,apply_ite abs]
    split <;> norm_num
  have h₁ : 0 ≤ l (costDir L + driftDir u) := by
    apply h.base
    simpa [residual,costDir,driftDir] using
      hb ((copies M y q g).filter fun v => 0 < v.1 0 ∧ v.1 0 < (M : ℤ))
  have h₂ : 0 ≤ l (costDir L - driftDir u) := by
    apply h.base
    simpa [residual,costDir,driftDir] using
      hb ((copies M y q g).filter fun v => 0 < v.1 0 ∧ v.1 0 < (M : ℤ))
  rw [map_add] at h₁
  rw [map_sub] at h₂
  rw [abs_le]
  constructor <;> linarith

theorem Support.start (h : Support M y q g l) {u : Node L} (hu : u ∈ copies M y q g)
    (ho : u.1 = fun _ => (y : ℤ)) : -l (rhs 0) ≤ pot l u := by
  have hh : 0 ≤ l (rhs 0 - balDir u) := by
    apply h.valid
    refine ⟨0,by simp,fun v => if v = u then 1 else 0,?_,?_⟩
    · intros; dsimp only; split <;> norm_num
    simp only [Pi.zero_apply,zero_smul,sum_const_zero,sub_zero,ite_smul,one_smul,
      sum_ite_eq',ite_eq_left hu]
    simp [residual,rhs,balDir,massCol,Pi.single_apply,eq_comm (a := u)]
    constructor
    · exact fun a b _ hn he => hn ((congrArg Prod.fst he).trans ho)
    · intros; split <;> simp
  rw [map_sub] at hh
  unfold pot
  linarith

theorem edge_decompose (u v : Node L) :
    edgeCol (u,v) = balDir u - balDir v + (v.2-u.2) • driftDir u +
      ∑ i, if u.1 i ≠ v.1 i then countDir i else 0 := by
  have he : (∑ i, if u.1 i ≠ v.1 i then countDir i else 0) =
      (0,0,(fun i => if u.1 i ≠ v.1 i then 1 else 0),0,0,0) := by
    rw [← sum_filter]
    ext <;> simp [countDir,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
  rw [he]
  ext <;> simp [edgeCol,balDir,driftDir,Pi.single_apply,eq_comm (a := u),eq_comm (a := v),mul_ite]

theorem Support.edge (h : Support M y q g l) {u v : Node L} (he : (u,v) ∈ edges M y q g) :
    pot l u + charge l u.1 v.1 ≤ pot l v + (v.2-u.2) * l (driftDir u) := by
  have hh : 0 ≤ l (edgeCol (u,v)) := by
    apply h.valid
    refine ⟨fun e => if e = (u,v) then 1 else 0,?_,0,by simp,?_⟩
    · intros; dsimp only; split <;> norm_num
    simp [ite_smul, sum_ite_eq', he, residual]
  rw [edge_decompose,map_add,map_add,map_sub,map_smul,smul_eq_mul,map_sum] at hh
  unfold pot charge price
  simp only [apply_ite l,map_zero] at hh
  rw [← sum_filter,sum_neg_distrib,sum_filter]
  linarith

end
end LP

end CoarseMoveCountTradeableVolatilitySynthesis

