/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Attempts
public import CoarseMoveCountTradeableVolatilitySynthesis.Split

/-!
# Pieces of the two-scale laws

The matching laws are assembled from forks, which split a node between two labels with the right
mean, and from straight runs with a constant label. The net of all pieces is reachable because labels
change on every arc that does not lead outward.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

namespace Net
open scoped Classical
noncomputable section

variable {n p : ℕ} {g : ℝ} {F G : Arcs 1} {i δ : ℤ}

/-- An arc that keeps its label starts away from a multiple of `p` and leads outward. -/
def Outward (e : Node 1 × Node 1) : Prop :=
  e.1.2 = e.2.2 → e.1.1 0 ≠ e.1.1 1 ∧
    (e.2.1 0 = e.2.1 1 ∨ |e.2.1 0 - e.2.1 1| = |e.1.1 0 - e.1.1 1| + 1)

/-- A nonnegative combination of admissible arcs. -/
structure Piece (n p : ℕ) (g : ℝ) (F : Arcs 1) : Prop where
  pos : ∀ e, 0 ≤ F e
  move : ∀ e, F e ≠ 0 → IsMove (n*p) (duo p) e.1.1 e.2.1
  good : ∀ e, F e ≠ 0 → Good (n*p) g e.1 ∧ Good (n*p) g e.2
  flat : ∀ e, F e ≠ 0 → Outward e

theorem Piece.zero : Piece n p g 0 :=
  ⟨fun _ => le_rfl,fun _ h => absurd rfl h,fun _ h => absurd rfl h,fun _ h => absurd rfl h⟩

theorem Piece.add (hF : Piece n p g F) (hG : Piece n p g G) : Piece n p g (F+G) :=
  ⟨fun e => add_nonneg (hF.pos e) (hG.pos e),fun e he => (add_ne he).elim (hF.move e) (hG.move e),
    fun e he => (add_ne he).elim (hF.good e) (hG.good e),
    fun e he => (add_ne he).elim (hF.flat e) (hG.flat e)⟩

theorem Piece.smul {r : ℝ} (hF : Piece n p g F) (hr : 0 ≤ r) : Piece n p g (r • F) :=
  ⟨fun e => mul_nonneg hr (hF.pos e),fun e he => hF.move e (smul_ne he),
    fun e he => hF.good e (smul_ne he),fun e he => hF.flat e (smul_ne he)⟩

theorem Piece.sum {A : Type} {s : Finset A} {H : A → Arcs 1} (h : ∀ a ∈ s, Piece n p g (H a)) :
    Piece n p g (∑ a ∈ s, H a) := by
  induction s using Finset.induction_on with
  | empty => exact .zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun b hb => h b (mem_insert_of_mem hb))

theorem Piece.single {u v : Node 1} {m : ℝ} (hm : 0 ≤ m) (h : IsMove (n*p) (duo p) u.1 v.1)
    (hu : Good (n*p) g u) (hv : Good (n*p) g v) (hf : Outward (u,v)) :
    Piece n p g (Finsupp.single (u,v) m) := by
  have he {e} (h : Finsupp.single (u,v) m e ≠ 0) : e = (u,v) := (Finsupp.single_apply_ne_zero.mp h).1
  refine ⟨fun e => ?_,fun e h' => ?_,fun e h' => ?_,fun e h' => ?_⟩
  · rw [Finsupp.single_apply]; split; exacts [hm,le_rfl]
  · rw [he h']; exact h
  · rw [he h']; exact ⟨hu,hv⟩
  · rw [he h']; exact hf

/-- Replaces the choice of explicit accessible paths in Section 8. An unreachable part would be a
circulation, whose labels would have to be constant along outward arcs. -/
theorem Piece.reach {α : Node 1 →₀ ℝ} (hP : Piece n p g F) (h : IsNet (n*p) (duo p) g F α)
    (hd : ∀ σ : Node 1 → ℝ, (∀ e, F e ≠ 0 → ¬ Inside (n*p) e.2 → σ e.1 = 0) →
      pair (fun e => σ e.1 * (e.2.2 - e.1.2)) F = 0) : Reach F α := by
  intro C hα hC
  by_contra! hn
  obtain ⟨e₀,he₀,hn₀⟩ := hn
  have hcl := h.closed hα hC
  have hiff : ∀ e, F e ≠ 0 → (¬ C e.1 ↔ ¬ C e.2) := fun e he =>
    ⟨fun h' => (hcl e he h').1,fun h' hc => h' (hC e he hc)⟩
  -- the unreached part is a circulation whose labels never change
  let K := F.filter fun e => ¬ C e.1
  have hK : IsNet (n*p) (duo p) g K 0 := by
    have := h.filter (fun u => ¬ C u) hiff
    rwa [show α.filter (fun u => ¬ C u) = 0 from
      Finsupp.filter_eq_zero_iff _ _ |>.mpr fun u hu => by_contra fun h' => hu (hα u h')] at this
  have hdrift (σ : Node 1 → ℝ) : pair (fun e => σ e.1 * (e.2.2 - e.1.2)) K = 0 := by
    rw [pair_filter]
    refine Eq.trans (pair_congr fun e _ => ?_) (hd (fun u => if ¬ C u then σ u else 0)
      (fun e he ho => ite_eq_right fun h' => ho (hcl e he h').2))
    split <;> simp
  have hsq : pair (fun e => (e.2.2 - e.1.2)^2) K = 0 := by
    have h₁ := hK.bal_zero fun u => u.2^2
    have h₂ := hdrift fun u => 2 * u.2
    have h₃ := pair_sub (fun e : Node 1 × Node 1 => e.2.2^2 - e.1.2^2)
      (fun e => 2 * e.1.2 * (e.2.2 - e.1.2)) K
    rw [h₁,h₂,sub_zero] at h₃
    rw [← h₃]
    exact pair_congr fun e _ => by ring
  have hflat : ∀ e, K e ≠ 0 → e.1.2 = e.2.2 := by
    intro e he
    by_contra hne
    exact (pair_pos hK.pos (fun e _ => sq_nonneg _) he
      (by have : e.2.2 - e.1.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne); positivity)).ne' hsq
  have hout : ∀ e, K e ≠ 0 → _ := fun e he => hP.flat e (filter_ne he).2 (hflat e he)
  -- no arc enters a multiple of `p`
  have hbase : ∀ e, K e ≠ 0 → e.2.1 0 ≠ e.2.1 1 := by
    intro e he h₀
    have h₁ := hK.bal_zero fun u => if u.1 0 = u.1 1 then 1 else 0
    refine (pair_pos hK.pos (fun e he => ?_) he ?_).ne' h₁
    · rw [ite_eq_right (hout e he).1]; split <;> norm_num
    · rw [ite_eq_right (hout e he).1,ite_eq_left h₀]; norm_num
  have h₁ := hK.bal_zero fun u => ((|u.1 0 - u.1 1| : ℤ) : ℝ)
  have h₂ (e) (he : K e ≠ 0) : (0 : ℝ) < ((|e.2.1 0 - e.2.1 1| : ℤ) : ℝ) - ((|e.1.1 0 - e.1.1 1| : ℤ) : ℝ) := by
    rw [((hout e he).2.resolve_left (hbase e he))]
    push_cast
    linarith
  exact (pair_pos hK.pos (fun e he => (h₂ e he).le) (ne_filter (C := fun e => ¬ C e.1) hn₀ he₀)
    (h₂ _ (ne_filter (C := fun e => ¬ C e.1) hn₀ he₀))).ne' h₁

/-- The node at depth `l` of the attempt from `i p` in direction `δ`, with its label measured in the
same direction. At depth `p` the attempt is complete. -/
def pt (p : ℕ) (i δ : ℤ) (l : ℕ) (t : ℝ) : Node 1 :=
  (![i*p + δ*l,if l < p then i*p else (i+δ)*p],i*p + δ*t)

/-- The node at the multiple `i p` with label offset `o`. -/
def hub (p : ℕ) (i : ℤ) (o : ℝ) : Node 1 := (![i*p,i*p],i*p + o)

theorem pt_zero (hp : 0 < p) (t : ℝ) : pt p i δ 0 t = hub p i (δ*t) := by
  simp [pt,hub,hp]

theorem pt_end (t : ℝ) : pt p i δ p t = hub p (i+δ) (δ*(t-p)) := by
  simp only [pt,hub,lt_irrefl,ite_false]
  refine Prod.ext ?_ ?_
  · simp only [add_mul]
  · push_cast; ring

section Arcs
variable (hp : 2 ≤ p) (hδ : δ = 1 ∨ δ = -1) (hi : 0 < i ∧ i < n)
include hp hδ hi

theorem pt_inside {l : ℕ} (hl : l < p) (t : ℝ) : Inside (n*p) (pt p i δ l t) := by
  have h₁ : (p : ℤ) ≤ i*p := by nlinarith
  have h₂ : i*p + p ≤ n*p := by nlinarith
  unfold Inside pt
  simp only [Matrix.cons_val_zero]
  push_cast
  rcases hδ with h | h <;> rw [h] <;> constructor <;> omega

theorem pt_good {l : ℕ} (hl : l < p) {t : ℝ} (ht : |t - l| ≤ g) : Good (n*p) g (pt p i δ l t) := by
  refine ⟨?_,fun hn => absurd (pt_inside hp hδ hi hl t) hn⟩
  have : (pt p i δ l t).2 - ((pt p i δ l t).1 0 : ℤ) = δ*(t-l) := by
    simp only [pt,Matrix.cons_val_zero]; push_cast; ring
  rw [this,abs_mul,show |(δ : ℝ)| = 1 by rcases hδ with h | h <;> rw [h] <;> simp,one_mul]
  exact ht

theorem pt_out {l : ℕ} (hl : l < p) (s t : ℝ) :
    IsMove (n*p) (duo p) (pt p i δ l s).1 (pt p i δ (l+1) t).1 := by
  refine ⟨pt_inside hp hδ hi hl s,?_⟩
  have key : (pt p i δ (l+1) t).1 = nextReferences (duo p) (pt p i δ l s).1
      (i*p + δ*(l+1 : ℕ)) := by
    funext j
    fin_cases j
    · simp [pt,nextReferences,duo]
    · change (if l+1 < p then i*p else (i+δ)*p) = if (p : ℤ) ∣ i*p + δ*(l+1 : ℕ) then
        i*p + δ*(l+1 : ℕ) else if l < p then i*p else (i+δ)*p
      by_cases h : l+1 < p
      · have := not_multiple (i := i) (k := ((l+1 : ℕ) : ℤ)) (p := p) (δ := δ) ⟨by omega,by exact_mod_cast h⟩ hδ
        rw [ite_eq_right this,ite_eq_left h,ite_eq_left hl]
      · have h' : l+1 = p := by omega
        have : (i : ℤ)*p + δ*(l+1 : ℕ) = (i+δ)*p := by rw [h']; ring
        rw [ite_eq_right h,this,ite_eq_left (dvd_mul_left _ _)]
  rw [key]
  simp only [pt,Matrix.cons_val_zero]
  rcases hδ with h | h <;> rw [h]
  · left; congr 1; push_cast; ring
  · right; congr 1; push_cast; ring

theorem pt_back {l : ℕ} (hl : l+1 < p) (s t : ℝ) :
    IsMove (n*p) (duo p) (pt p i δ (l+1) s).1 (pt p i δ l t).1 := by
  refine ⟨pt_inside hp hδ hi hl s,?_⟩
  have key : (pt p i δ l t).1 = nextReferences (duo p) (pt p i δ (l+1) s).1 (i*p + δ*l) := by
    funext j
    fin_cases j
    · simp [pt,nextReferences,duo]
    · change (if l < p then i*p else (i+δ)*p) = if (p : ℤ) ∣ i*p + δ*l then
        i*p + δ*l else if l+1 < p then i*p else (i+δ)*p
      rw [ite_eq_left hl,ite_eq_left (show l < p by omega)]
      rcases Nat.eq_zero_or_pos l with rfl | h
      · simp
      · rw [ite_eq_right (not_multiple (k := (l : ℤ)) ⟨by omega,by omega⟩ hδ)]
  rw [key]
  simp only [pt,Matrix.cons_val_zero]
  rcases hδ with h | h <;> rw [h]
  · right; congr 1; push_cast; ring
  · left; congr 1; push_cast; ring

omit hp hi in
theorem pt_flat {l : ℕ} (hl : l < p) (h₀ : 0 < l) (s t : ℝ) :
    Outward (pt p i δ l s,pt p i δ (l+1) t) := by
  intro _
  have ha (k : ℕ) (hk : k < p) (r : ℝ) :
      (pt p i δ k r).1 0 - (pt p i δ k r).1 1 = δ*k := by
    simp only [pt,Matrix.cons_val_zero,Matrix.cons_val_one,ite_eq_left hk]; ring
  have hb (k : ℕ) : |δ*(k : ℤ)| = k := by rcases hδ with h | h <;> rw [h] <;> simp
  constructor
  · rw [← sub_ne_zero,ha l hl,← abs_ne_zero,hb]
    omega
  · by_cases h : l+1 < p
    · right
      dsimp only
      rw [ha _ h,ha _ hl,hb,hb]
      push_cast
      rfl
    · left
      have h' : l+1 = p := by omega
      change i*p + δ*(l+1 : ℕ) = if l+1 < p then i*p else (i+δ)*p
      rw [ite_eq_right h,h']
      ring

omit hp hi in
theorem pt_label {k l : ℕ} {s t : ℝ} (h : s ≠ t) : Outward (pt p i δ k s,pt p i δ l t) := by
  intro h'
  exfalso
  apply h
  simp only [pt] at h'
  rcases hδ with h | h <;> rw [h] at h' <;> push_cast at h' <;> linarith

end Arcs

end
end Net

end CoarseMoveCountTradeableVolatilitySynthesis
