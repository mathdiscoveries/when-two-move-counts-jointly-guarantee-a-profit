/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Shadow

/-!
# Finite certificates with two outgoing directions

Weights specify the expected numbers of down steps, up steps and stops
at each state. Testing balance against every function avoids a separate
matrix of incoming weights. Normalization gives the transition probabilities.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


namespace Occupation
noncomputable section
open scoped Classical
variable {I : Type} [Fintype I]

/-- A binary transition diagram with its expected edge and terminal counts. -/
structure Diagram (I : Type) where
  start : I
  lo : I → I
  hi : I → I
  down : I → ℝ
  up : I → ℝ
  endMass : I → ℝ

namespace Diagram
variable (D : Diagram I)

/-- Total visits including the stopping test. -/
def visits (i : I) := D.down i + D.up i + D.endMass i

/-- Normalized transitions. Coincident destinations are allowed. -/
def trans (i j : I) := ((if D.lo i = j then D.down i else 0) +
    (if D.hi i = j then D.up i else 0)) / D.visits i

/-- Reachability by propagation from the initial state. -/
def Reach : Prop := ∀ p : I → Prop, p D.start →
    (∀ i, p i → 0 < D.down i → p (D.lo i)) →
    (∀ i, p i → 0 < D.up i → p (D.hi i)) → ∀ i, p i

/-- Positivity and conservation of mass for an occupation certificate. -/
structure Valid : Prop where
  nonneg : ∀ i, 0 ≤ D.down i ∧ 0 ≤ D.up i ∧ 0 ≤ D.endMass i ∧ 0 < D.visits i
  balance : ∀ f : I → ℝ, (∑ i, D.visits i * f i) =
    f D.start + ∑ i, (D.down i * f (D.lo i) + D.up i * f (D.hi i))
  reachable : D.Reach

variable {D}

theorem Valid.transitions (h : D.Valid) (i j) : 0 ≤ D.trans i j := by
  obtain ⟨hd,hu,_,hv⟩ := h.nonneg i
  unfold trans
  split_ifs <;> positivity

theorem Valid.weighted (h : D.Valid) (i) (f : I → ℝ) :
    D.visits i * (∑ j, D.trans i j * f j) =
      D.down i * f (D.lo i) + D.up i * f (D.hi i) := by
  have hv := (h.nonneg i).2.2.2
  rw [mul_sum]
  simp only [trans,← mul_assoc, mul_div_cancel₀ _ hv.ne',add_mul, sum_add_distrib,
    ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

theorem Valid.reaches (h : D.Valid) (j) :
    Relation.ReflTransGen (fun a b => 0 < D.trans a b) D.start j := by
  apply h.reachable _ .refl _ _ j
  · intro i hi hd
    apply hi.tail
    obtain ⟨_,hu,_,hv⟩ := h.nonneg i
    unfold trans
    simp only; split_ifs <;> positivity
  · intro i hi hu
    apply hi.tail
    obtain ⟨hd,_,_,hv⟩ := h.nonneg i
    unfold trans
    simp only; split_ifs <;> positivity

/-- The chain read from a valid diagram. -/
def Valid.chain (h : D.Valid) : Chain I where
  P := D.trans
  α := fun i => if D.start = i then 1 else 0
  v := D.visits
  stop := fun i => D.endMass i / D.visits i
  balance := by
    refine ⟨h.transitions,fun i => ?_,fun i => (h.nonneg i).2.2.2.le,?_⟩
    · split <;> norm_num
    · intro j
      have he := h.balance (fun i => if i = j then 1 else 0)
      simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at he
      simp only [trans, mul_div_cancel₀ _ (h.nonneg _).2.2.2.ne']
      exact he
  reach := fun j _ => ⟨D.start,by simp,h.reaches j⟩
  stop_nonneg := fun i => div_nonneg (h.nonneg i).2.2.1 (h.nonneg i).2.2.2.le
  row := by
    intro i
    have he := h.weighted i (fun _ => 1)
    simp only [mul_one] at he
    apply mul_left_cancel₀ (h.nonneg i).2.2.2.ne'
    rw [mul_add,mul_div_cancel₀ _ (h.nonneg i).2.2.2.ne',he,mul_one]
    exact add_comm _ _
  start := by simp

/-- Tick and shadow conditions. Positive branch weights determine which
successor prices and references must be checked. -/
structure Market (D : Diagram I) (N x : ℕ) (c : ℝ) (X : I → ℤ) (S : I → ℝ) : Prop
    extends D.Valid where
  origin : X D.start = x
  band : ∀ i, |S i - X i| ≤ c
  terminal : ∀ i, 0 < D.endMass i → (X i = 0 ∨ X i = N) ∧ S i = X i
  down : ∀ i, 0 < D.down i → (0 < X i ∧ X i < N) ∧ (X (D.lo i) = X i + 1 ∨ X (D.lo i) = X i - 1)
  up : ∀ i, 0 < D.up i → (0 < X i ∧ X i < N) ∧ (X (D.hi i) = X i + 1 ∨ X (D.hi i) = X i - 1)

theorem branch {i j} (h : D.Valid) (hp : 0 < D.trans i j) :
    (0 < D.down i ∧ D.lo i = j) ∨ (0 < D.up i ∧ D.hi i = j) := by
  have ht := (div_pos_iff_of_pos_right (h.nonneg i).2.2.2).mp hp
  by_cases hl : D.lo i = j <;> by_cases hu : D.hi i = j <;>
    simp [hl,hu] at ht ⊢ <;> try assumption
  by_cases hd : 0 < D.down i
  · exact .inl hd
  · exact .inr (by linarith)

variable {N x : ℕ} {c : ℝ} {X : I → ℤ} {S : I → ℝ}

/-- Price walk read from a diagram. -/
def Market.walk (h : D.Market N x c X S) : Walk N x I where
  toChain := h.toValid.chain
  X := X
  start_price := by
    intro i hi
    by_cases e : D.start = i
    · rw [← e,h.origin]
    · simp [Valid.chain,e] at hi
  step := by
    intro i j he
    rcases branch h.toValid he with ⟨hd,rfl⟩ | ⟨hu,rfl⟩
    · exact h.down i hd
    · exact h.up i hu
  finish := fun i hi =>
    (h.terminal i ((div_pos_iff_of_pos_right (h.nonneg i).2.2.2).mp hi)).1

theorem Market.shadow (h : D.Market N x c X S) : h.walk.Shadow c S :=
  ⟨h.band, fun i hi => (h.terminal i
    ((div_pos_iff_of_pos_right (h.nonneg i).2.2.2).mp hi)).2⟩

/-- The expected count from the two outgoing weights at each node. -/
def count (D : Diagram I) (r : I → ℤ) : ℝ :=
  ∑ i, (D.down i * (if r (D.lo i) ≠ r i then 1 else 0) +
    D.up i * (if r (D.hi i) ≠ r i then 1 else 0))

/-- Total absolute outgoing shadow drift. -/
def cost (D : Diagram I) (S : I → ℝ) : ℝ :=
  ∑ i, |D.down i * (S (D.lo i) - S i) + D.up i * (S (D.hi i) - S i)|

theorem Market.cap (h : D.Market N x c X S) (hx : 0 < x) (hx' : x < N) (hc : 0 ≤ c) :
    CapsEveryRule N c h.walk.Q (D.cost S) := by
  have he : D.cost S = ∑ i, h.walk.v i * |h.walk.drift S i| := by
    apply sum_congr rfl
    intro i _
    change _ = D.visits i * |∑ j, D.trans i j * (S j - S i)|
    rw [← abs_of_pos (h.nonneg i).2.2.2,← abs_mul,
      h.weighted i (fun j => S j - S i)]
  rw [he]
  exact h.shadow.cap hx hx' hc

theorem Market.mean (h : D.Market N x c X S) (d : ℕ) (r : I → ℤ)
    (hs : r D.start = x)
    (hd : ∀ i, 0 < D.down i → r (D.lo i) = if (d : ℤ) ∣ X (D.lo i) then X (D.lo i) else r i)
    (hu : ∀ i, 0 < D.up i → r (D.hi i) = if (d : ℤ) ∣ X (D.hi i) then X (D.hi i) else r i) :
    HasMeanCount N d (D.count r) h.walk.Q := by
  have ht : h.walk.Tracks d r := by
    constructor
    · intro i hi
      by_cases e : D.start = i
      · rwa [← e]
      · simp [walk,Valid.chain,e] at hi
    · intro i j he
      rcases branch h.toValid he with ⟨h₁,rfl⟩ | ⟨h₁,rfl⟩
      · exact hd i h₁
      · exact hu i h₁
  have he : D.count r = ∑ i, h.walk.v i * h.walk.changeReward r i := by
    apply sum_congr rfl
    intro i _
    exact (h.weighted i (fun j => if r j ≠ r i then 1 else 0)).symm
  rw [he]
  exact ht.mean

end Diagram
end
end Occupation

end CoarseMoveCountTradeableVolatilitySynthesis

