/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.FlowCone
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.Finsupp.SMul

/-!
# Finitely supported flows on labeled copies

A net is a finitely supported flow on arcs between labeled reference vectors. The labels are
arbitrary real numbers in the transaction band, not only members of the price list. Balance,
counts and costs are linear functionals tested against functions, so sums and multiples of nets
can be handled without choosing a common finite graph.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open Finset

namespace Net
open scoped Classical
noncomputable section

/-- A labeled reference vector. -/
abbrev Node (L : ℕ) := LP.Node L

/-- Finitely supported weights on arcs. -/
abbrev Arcs (L : ℕ) := (Node L × Node L) →₀ ℝ

/-- The weighted sum of a function. -/
def pair {A : Type} (φ : A → ℝ) : (A →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ φ

section Pair
variable {A : Type} {φ ψ : A → ℝ} {F G : A →₀ ℝ}

theorem pair_eq (φ : A → ℝ) (F : A →₀ ℝ) : pair φ F = ∑ a ∈ F.support, F a * φ a := rfl

theorem pair_on (φ : A → ℝ) (F : A →₀ ℝ) {s : Finset A} (hs : F.support ⊆ s) :
    pair φ F = ∑ a ∈ s, F a * φ a := by
  rw [pair_eq]
  apply sum_subset hs
  intro a _ ha
  rw [Finsupp.notMem_support_iff.mp ha,zero_mul]

@[simp] theorem pair_single (φ : A → ℝ) (a : A) (w : ℝ) :
    pair φ (Finsupp.single a w) = w * φ a := by
  simp [pair]

theorem pair_congr (h : ∀ a, F a ≠ 0 → φ a = ψ a) : pair φ F = pair ψ F :=
  sum_congr rfl fun a ha => by
    change F a * φ a = F a * ψ a
    rw [h a (Finsupp.mem_support_iff.mp ha)]

theorem pair_mono (hF : ∀ a, 0 ≤ F a) (h : ∀ a, F a ≠ 0 → φ a ≤ ψ a) : pair φ F ≤ pair ψ F :=
  sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a (Finsupp.mem_support_iff.mp ha)) (hF a)

theorem pair_add (φ ψ : A → ℝ) (F : A →₀ ℝ) :
    pair (fun a => φ a + ψ a) F = pair φ F + pair ψ F := by
  simp only [pair_eq,mul_add,sum_add_distrib]

theorem pair_sub (φ ψ : A → ℝ) (F : A →₀ ℝ) :
    pair (fun a => φ a - ψ a) F = pair φ F - pair ψ F := by
  simp only [pair_eq,mul_sub,sum_sub_distrib]

theorem pair_mul (r : ℝ) (φ : A → ℝ) (F : A →₀ ℝ) :
    pair (fun a => r * φ a) F = r * pair φ F := by
  simp only [pair_eq,mul_sum,mul_left_comm]

theorem pair_zero_fun (F : A →₀ ℝ) : pair (fun _ => 0) F = 0 := by simp [pair_eq]

theorem pair_eq_zero (h : ∀ a, F a ≠ 0 → φ a = 0) : pair φ F = 0 :=
  (pair_congr h).trans (pair_zero_fun F)

theorem pair_nonneg (hF : ∀ a, 0 ≤ F a) (h : ∀ a, F a ≠ 0 → 0 ≤ φ a) : 0 ≤ pair φ F := by
  rw [← pair_zero_fun F]
  exact pair_mono hF h

theorem pair_pos (hF : ∀ a, 0 ≤ F a) (h : ∀ a, F a ≠ 0 → 0 ≤ φ a) {a : A} (ha : F a ≠ 0)
    (hp : 0 < φ a) : 0 < pair φ F :=
  sum_pos' (fun b hb => mul_nonneg (hF b) (h b (Finsupp.mem_support_iff.mp hb)))
    ⟨a,Finsupp.mem_support_iff.mpr ha,mul_pos ((hF a).lt_of_ne' ha) hp⟩

end Pair

variable {L M : ℕ} {q : Fin (L+1) → ℕ} {g : ℝ}

/-- The price is strictly between the endpoints. -/
def Inside (M : ℕ) (u : Node L) : Prop := 0 < u.1 0 ∧ u.1 0 < (M : ℤ)

/-- The label is in the band, and is exact at settlement. -/
def Good (M : ℕ) (g : ℝ) (u : Node L) : Prop :=
  |u.2 - u.1 0| ≤ g ∧ (¬ Inside M u → u.2 = u.1 0)

/-- A balanced flow `F` with initial masses `α`. Balance is tested against every function that
vanishes at settlement. -/
structure IsNet (M : ℕ) (q : Fin (L+1) → ℕ) (g : ℝ) (F : Arcs L) (α : Node L →₀ ℝ) : Prop where
  pos : ∀ e, 0 ≤ F e
  src : ∀ u, 0 ≤ α u
  move : ∀ e, F e ≠ 0 → IsMove M q e.1.1 e.2.1
  good : ∀ e, F e ≠ 0 → Good M g e.1 ∧ Good M g e.2
  init : ∀ u, α u ≠ 0 → Inside M u ∧ Good M g u
  bal : ∀ ψ : Node L → ℝ, (∀ u, ¬ Inside M u → ψ u = 0) →
    pair (fun e => ψ e.2 - ψ e.1) F + pair ψ α = 0

/-- Expected number of changes of reference `i`. -/
def count (i : Fin (L+1)) : Arcs L →ₗ[ℝ] ℝ :=
  pair fun e => if e.1.1 i ≠ e.2.1 i then 1 else 0

/-- The total absolute drift is at most `b`, tested against all choices of signs. -/
def CostLe (F : Arcs L) (b : ℝ) : Prop :=
  ∀ σ : Node L → ℝ, (∀ u, |σ u| ≤ 1) → pair (fun e => σ e.1 * (e.2.2 - e.1.2)) F ≤ b

/-- Every arc of the flow starts at a node reached from the initial masses. -/
def Reach (F : Arcs L) (α : Node L →₀ ℝ) : Prop :=
  ∀ p : Node L → Prop, (∀ u, α u ≠ 0 → p u) → (∀ e, F e ≠ 0 → p e.1 → p e.2) →
    ∀ e, F e ≠ 0 → p e.1

section Algebra
variable {F G : Arcs L} {α β : Node L →₀ ℝ} {a b r : ℝ}

theorem add_ne {A : Type} {F G : A →₀ ℝ} {e : A} (h : (F+G) e ≠ 0) : F e ≠ 0 ∨ G e ≠ 0 := by
  by_contra! hn
  exact h (by rw [Finsupp.add_apply,hn.1,hn.2,add_zero])

theorem left_ne {A : Type} {F G : A →₀ ℝ} (hF : ∀ a, 0 ≤ F a) (hG : ∀ a, 0 ≤ G a) {e : A}
    (h : F e ≠ 0) : (F+G) e ≠ 0 :=
  (add_pos_of_pos_of_nonneg ((hF e).lt_of_ne' h) (hG e)).ne'

theorem right_ne {A : Type} {F G : A →₀ ℝ} (hF : ∀ a, 0 ≤ F a) (hG : ∀ a, 0 ≤ G a) {e : A}
    (h : G e ≠ 0) : (F+G) e ≠ 0 :=
  (add_pos_of_nonneg_of_pos (hF e) ((hG e).lt_of_ne' h)).ne'

theorem smul_ne {A : Type} {F : A →₀ ℝ} {e : A} (h : (r • F) e ≠ 0) : F e ≠ 0 :=
  fun h' => h (by rw [Finsupp.smul_apply,h',smul_zero])

theorem ne_smul {A : Type} {F : A →₀ ℝ} {e : A} (hr : r ≠ 0) (h : F e ≠ 0) : (r • F) e ≠ 0 := by
  rw [Finsupp.smul_apply,smul_eq_mul]
  exact mul_ne_zero hr h

theorem IsNet.add (h : IsNet M q g F α) (h' : IsNet M q g G β) :
    IsNet M q g (F+G) (α+β) where
  pos e := add_nonneg (h.pos e) (h'.pos e)
  src u := add_nonneg (h.src u) (h'.src u)
  move e he := (add_ne he).elim (h.move e) (h'.move e)
  good e he := (add_ne he).elim (h.good e) (h'.good e)
  init u hu := (add_ne hu).elim (h.init u) (h'.init u)
  bal ψ hψ := by
    rw [map_add,map_add]
    linarith [h.bal ψ hψ,h'.bal ψ hψ]

theorem IsNet.smul (h : IsNet M q g F α) (hr : 0 ≤ r) : IsNet M q g (r • F) (r • α) where
  pos e := mul_nonneg hr (h.pos e)
  src u := mul_nonneg hr (h.src u)
  move e he := h.move e (smul_ne he)
  good e he := h.good e (smul_ne he)
  init u hu := h.init u (smul_ne hu)
  bal ψ hψ := by rw [map_smul,map_smul,← smul_add,h.bal ψ hψ,smul_zero]

theorem IsNet.zero : IsNet M q g (0 : Arcs L) 0 where
  pos _ := le_rfl
  src _ := le_rfl
  move _ he := absurd rfl he
  good _ he := absurd rfl he
  init _ he := absurd rfl he
  bal _ _ := by simp

theorem CostLe.add (h : CostLe F a) (h' : CostLe G b) : CostLe (F+G) (a+b) :=
  fun σ hσ => by rw [map_add]; exact add_le_add (h σ hσ) (h' σ hσ)

theorem CostLe.smul (h : CostLe F a) (hr : 0 ≤ r) : CostLe (r • F) (r*a) :=
  fun σ hσ => by rw [map_smul]; exact mul_le_mul_of_nonneg_left (h σ hσ) hr

theorem CostLe.mono (h : CostLe F a) (hab : a ≤ b) : CostLe F b := fun σ hσ => (h σ hσ).trans hab

theorem CostLe.zero : CostLe (0 : Arcs L) 0 := fun _ _ => by simp

theorem CostLe.nonneg (h : CostLe F a) : 0 ≤ a := by
  simpa [pair_eq] using h 0 (by simp)

/-- Used when a bound is needed but its size does not matter. -/
theorem CostLe.exists (hF : ∀ e, 0 ≤ F e) : ∃ b, CostLe F b :=
  ⟨pair (fun e => |e.2.2 - e.1.2|) F,fun σ hσ => pair_mono hF fun e _ => by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hσ _)⟩

theorem Reach.add (hF : ∀ e, 0 ≤ F e) (hG : ∀ e, 0 ≤ G e) (hα : ∀ u, 0 ≤ α u)
    (hβ : ∀ u, 0 ≤ β u) (h : Reach F α) (h' : Reach G β) : Reach (F+G) (α+β) := by
  intro p hp hs e he
  rcases add_ne he with h₁ | h₁
  · exact h p (fun u hu => hp u (left_ne hα hβ hu)) (fun e he => hs e (left_ne hF hG he)) e h₁
  · exact h' p (fun u hu => hp u (right_ne hα hβ hu)) (fun e he => hs e (right_ne hF hG he)) e h₁

theorem Reach.smul (h : Reach F α) (hr : r ≠ 0) : Reach (r • F) (r • α) :=
  fun p hp hs e he => h p (fun u hu => hp u (ne_smul hr hu)) (fun e he => hs e (ne_smul hr he)) e
    (smul_ne he)

/-- Every arc can be reached from the node `o`. -/
def From (F : Arcs L) (o : Node L) : Prop :=
  ∀ p : Node L → Prop, p o → (∀ e, F e ≠ 0 → p e.1 → p e.2) → ∀ e, F e ≠ 0 → p e.1

/-- Used to hang round trips and circulations on a net without losing reachability. -/
theorem Reach.attach (hF : ∀ e, 0 ≤ F e) (hG : ∀ e, 0 ≤ G e) (h : Reach F α) {o : Node L}
    (ho : α o ≠ 0 ∨ ∃ e, F e ≠ 0 ∧ (e.1 = o ∨ e.2 = o)) (h' : From G o) : Reach (F+G) α := by
  intro p hp hs e he
  have hF' := h p hp (fun e he => hs e (left_ne hF hG he))
  have hpo : p o := by
    rcases ho with ho | ⟨e,he,rfl | rfl⟩
    · exact hp o ho
    · exact hF' e he
    · exact hs e (left_ne hF hG he) (hF' e he)
  rcases add_ne he with h₁ | h₁
  · exact hF' e h₁
  · exact h' p hpo (fun e he => hs e (right_ne hF hG he)) e h₁

theorem From.smul {o : Node L} (h : From F o) : From (r • F) o := by
  rcases eq_or_ne r 0 with rfl | hr
  · intro p _ _ e he
    simp at he
  · exact fun p hp hs e he => h p hp (fun e he => hs e (ne_smul hr he)) e (smul_ne he)

end Algebra

end
end Net

end CoarseMoveCountTradeableVolatilitySynthesis
