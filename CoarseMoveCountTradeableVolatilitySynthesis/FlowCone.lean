/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Polyhedral

/-!
# A finite half-space description for the flow epigraph

The six coordinates are total source mass, cost bound, global counts, initial
masses, balances and outgoing drifts. The initial-mass coordinates are tested
only off the starting vertex. Balances and drifts are tested only at interior copies.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


namespace LP
open scoped Classical
noncomputable section

/-- One copy in the program with L+1 reference scales. -/
abbrev Node (L : ℕ) := (Fin (L+1) → ℤ) × ℝ

/-- Constraint coordinates. Functions on the ambient copy type are inspected
only on the finite subsets specified by the graph. -/
abbrev Data (L : ℕ) := ℝ × ℝ × (Fin (L+1) → ℝ) × (Node L → ℝ) ×
    (Node L → ℝ) × (Node L → ℝ)

variable {L : ℕ}

/-- Zero right sides after subtracting the columns for the flows and initial masses.
The cost bound absorbs the absolute residual drift. -/
def residual (A B : Finset (Node L)) (z : Data L) : Prop :=
  z.1 = 0 ∧ (∀ i ∈ (univ : Finset (Fin (L+1))), z.2.2.1 i = 0) ∧
  (∀ u ∈ A, z.2.2.2.1 u = 0) ∧ (∀ u ∈ B, z.2.2.2.2.1 u = 0) ∧
  (∑ u ∈ B, |z.2.2.2.2.2 u|) ≤ z.2.1

theorem described_residual (A B : Finset (Node L)) : Described (residual A B) := by
  let fst : Data L →ₗ[ℝ] ℝ := LinearMap.fst _ _ _
  let snd : Data L →ₗ[ℝ] ℝ := ⟨⟨fun z => z.2.1, by intros; rfl⟩, by intros; rfl⟩
  let count : Fin (L+1) → Data L →ₗ[ℝ] ℝ :=
    fun i => ⟨⟨fun z => z.2.2.1 i, by intros; rfl⟩, by intros; rfl⟩
  let initial : Node L → Data L →ₗ[ℝ] ℝ :=
    fun i => ⟨⟨fun z => z.2.2.2.1 i, by intros; rfl⟩, by intros; rfl⟩
  let balance : Node L → Data L →ₗ[ℝ] ℝ :=
    fun i => ⟨⟨fun z => z.2.2.2.2.1 i, by intros; rfl⟩, by intros; rfl⟩
  let drift : Node L → Data L →ₗ[ℝ] ℝ :=
    fun i => ⟨⟨fun z => z.2.2.2.2.2 i, by intros; rfl⟩, by intros; rfl⟩
  exact (Described.zero fst).and ((Described.all univ (fun i => Described.zero (count i))).and
    ((Described.all A (fun u => Described.zero (initial u))).and
    ((Described.all B (fun u => Described.zero (balance u))).and
    (Described.absolute B drift snd))))

/-- Column of one edge, recording its incidence, counts and drift. -/
def edgeCol (e : Node L × Node L) : Data L :=
  (0,0,(fun i => if e.1.1 i ≠ e.2.1 i then 1 else 0),0,
    (fun u => (if e.1 = u then 1 else 0) - (if e.2 = u then 1 else 0)),
    fun u => if e.1 = u then e.2.2 - e.1.2 else 0)

/-- Column of a unit of starting mass. -/
def massCol (u : Node L) : Data L :=
  (1,0,0,(fun v => if u = v then 1 else 0),(fun v => if u = v then -1 else 0),0)

/-- Cost direction in the space of right sides. -/
def costDir (L : ℕ) : Data L := (0,1,0,0,0,0)

/-- Normalized right side before adding a cost bound. -/
def rhs (m : Fin (L+1) → ℝ) : Data L := (1,0,m,0,0,0)

variable (M y : ℕ) (q : Fin (L+1) → ℕ) (g : ℝ)

/-- Cone after adjoining all source and edge columns. -/
def system (z : Data L) : Prop :=
  ∃ f : Node L × Node L → ℝ, (∀ e ∈ edges M y q g, 0 ≤ f e) ∧
  ∃ α : Node L → ℝ, (∀ u ∈ copies M y q g, 0 ≤ α u) ∧
  residual ((copies M y q g).filter fun u => u.1 ≠ fun _ => (y : ℤ))
    ((copies M y q g).filter fun u => 0 < u.1 0 ∧ u.1 0 < (M : ℤ))
    (z - (∑ e ∈ edges M y q g, f e • edgeCol e) - ∑ u ∈ copies M y q g, α u • massCol u)

theorem described_system : Described (system M y q g) :=
  ((described_residual _ _).columns (copies M y q g) massCol).columns (edges M y q g) edgeCol

theorem system_mono (z : Data L) (hz : system M y q g z) (t : ℝ) (ht : 0 ≤ t) :
    system M y q g (z + t • costDir L) := by
  obtain ⟨f,hf,α,ha,h,h',h'',h''',hc⟩ := hz
  refine ⟨f,hf,α,ha,?_,?_,?_,?_,?_⟩ <;>
    simp only [costDir, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd,smul_zero, add_zero, smul_eq_mul, mul_zero, mul_one] at *
  · exact h
  · exact h'
  · exact h''
  · exact h'''
  · linarith

set_option maxHeartbeats 800000 in
theorem residual_iff (m : Fin (L+1) → ℝ) (t : ℝ) (f : Node L × Node L → ℝ)
    (α : Node L → ℝ) :
    residual ((copies M y q g).filter fun u => u.1 ≠ fun _ => (y : ℤ))
      ((copies M y q g).filter fun u => 0 < u.1 0 ∧ u.1 0 < (M : ℤ))
      (rhs m + t • costDir L - (∑ e ∈ edges M y q g, f e • edgeCol e) -
        ∑ u ∈ copies M y q g, α u • massCol u) ↔
    (∑ u ∈ copies M y q g, α u = 1) ∧ (∀ i, flowCount M y q g f i = m i) ∧
    (∀ u ∈ copies M y q g, u.1 ≠ (fun _ => (y : ℤ)) → α u = 0) ∧
    (∀ u ∈ copies M y q g, 0 < u.1 0 → u.1 0 < (M : ℤ) →
      ∑ e ∈ edges M y q g with e.1 = u, f e - ∑ e ∈ edges M y q g with e.2 = u, f e = α u) ∧
    flowCost M y q g f ≤ t := by
  simp only [residual,rhs,costDir,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
    Prod.fst_sum, Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,edgeCol,massCol,
    Pi.sub_apply,Pi.zero_apply,Pi.smul_apply,Pi.neg_apply,Finset.sum_apply,smul_eq_mul,mul_ite,mul_zero,mul_one,
    mul_neg,smul_zero,add_zero,zero_add,sum_const_zero,sub_zero,zero_sub,
    sum_ite_eq',mem_univ,forall_const,flowCount,flowCost,sum_filter,mul_sub,sum_sub_distrib,
    abs_neg,sub_eq_zero,neg_eq_zero,mem_filter,and_imp,mul_comm]
  have split_ite (p : Prop) [Decidable p] (a b : ℝ) :
      (if p then a-b else 0) = (if p then a else 0) - (if p then b else 0) := by split <;> simp
  simp +contextual only [split_ite, sum_sub_distrib, ite_true, neg_inj,
    show ∀ i a, m i = a ↔ a = m i from fun _ _ => eq_comm]

  exact and_congr eq_comm Iff.rfl

theorem system_iff (m : Fin (L+1) → ℝ) (t : ℝ) :
    system M y q g (rhs m + t • costDir L) ↔ ∃ w ∈ programCosts M y q g m, w ≤ t := by
  constructor
  · rintro ⟨f,hf,α,ha,h⟩
    obtain ⟨hs,hc,ho,hb,hw⟩ := (residual_iff M y q g m t f α).mp h
    exact ⟨_,⟨f,α,⟨hf,ha,ho,hs,hb⟩,hc,rfl⟩,hw⟩
  · rintro ⟨_,⟨f,α,⟨hf,ha,ho,hs,hb⟩,hc,rfl⟩,hw⟩
    exact ⟨f,hf,α,ha,(residual_iff M y q g m t f α).mpr ⟨hs,hc,ho,hb,hw⟩⟩

end
end LP

end CoarseMoveCountTradeableVolatilitySynthesis

