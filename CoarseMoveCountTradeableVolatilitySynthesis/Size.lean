/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Grid

/-!
# Counting the program variables and constraints

At a fixed price a single bit per scale identifies the reference. Strict divisibility
bounds the number of bit strings by twice the length of the normalized grid.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


open scoped Classical

variable {M y L : ℕ} {q : Fin (L+1) → ℕ} {v : Fin (L+1) → ℤ}

theorem vertex_near (hq : q 0 = 1) (hp : ∀ i, 0 < q i) (hy : ∀ i, q i ∣ y)
    (hv : v ∈ vertices M y q) (i) :
    (q i : ℤ) ∣ v i ∧ v i - q i < v 0 ∧ v 0 < v i + q i := by
  have h := (mem_filter.mp hv).2
  clear hv
  induction h with
  | refl =>
    have hpos := hp i
    dsimp only
    exact ⟨by exact_mod_cast hy i, by omega, by omega⟩
  | @tail a b _ hab ih =>
    rcases hab.2 with rfl | rfl
    · simpa only [nextReferences, hq, Nat.cast_one, one_dvd, ite_true] using
        updated_near ih.1 ih.2 (Or.inl rfl : a 0 + 1 = a 0 + 1 ∨ a 0 + 1 = a 0 - 1)
    · simpa only [nextReferences, hq, Nat.cast_one, one_dvd, ite_true] using
        updated_near ih.1 ih.2 (Or.inr rfl : a 0 - 1 = a 0 + 1 ∨ a 0 - 1 = a 0 - 1)

theorem vertex_bound (hq : q 0 = 1) (hp : ∀ i, 0 < q i) (hy : ∀ i, q i ∣ y)
    (hL : 2 ^ L ≤ M) : #(vertices M y q) ≤ 4 * M ^ 2 := by
  let code := fun a : Fin (L+1) → ℤ => ((a 0).toNat, fun i => decide (a i ≤ a 0))
  have box {a} (ha : a ∈ vertices M y q) :=
    mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp ha).1 0)
  calc
    _ ≤ #((range (M+1)) ×ˢ (univ : Finset (Fin (L+1) → Bool))) := by
      refine card_le_card_of_injOn code ?_ ?_
      · intro a ha
        have hb := box ha
        exact mem_product.mpr ⟨mem_range.mpr (by dsimp [code]; omega), mem_univ _⟩
      · intro a ha b hb he
        have ha₀ := box ha
        have hb₀ := box hb
        obtain ⟨he₀,he'⟩ := Prod.mk.inj he
        funext i
        have hs : a i ≤ a 0 ↔ b i ≤ b 0 := by simpa using congrFun he' i
        have h₁ := vertex_near hq hp hy ha i
        have h₂ := vertex_near hq hp hy hb i
        have hd := dvd_sub h₁.1 h₂.1
        apply sub_eq_zero.mp
        exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    _ = (M+1) * 2 ^ (L+1) := by simp
    _ ≤ (M + M) * (M * 2) := by
      have : 0 < 2 ^ L := by positivity
      rw [pow_succ]
      exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right 2 hL)
    _ = _ := by ring

theorem labels_bound (hM : 1 ≤ M) (g : ℝ) (a : Fin (L+1) → ℤ) :
    #(labels M g a) ≤ 4 * M := by
  unfold labels
  split
  · apply (card_filter_le _ _).trans
    unfold priceList
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add (card_union_le _ _) card_image_le).trans
    apply (Nat.add_le_add_right (Nat.add_le_add (card_insert_le _ _) card_image_le) _).trans
    simp only [card_singleton, Nat.card_Ioo]
    omega
  · rw [card_singleton]
    omega

private theorem union_bound {α β : Type} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    {k : ℕ} (hf : ∀ a, #(f a) ≤ k) : #(s.biUnion f) ≤ #s * k := by
  apply card_biUnion_le.trans
  simpa using (sum_le_sum (s := s) fun i _ => hf i)

theorem edge_bound (hM : 1 ≤ M) (g : ℝ) :
    #(edges M y q g) ≤ #(copies M y q g) * (8 * M) := by
  let out := fun u : (Fin (L+1) → ℤ) × ℝ => fun z : ℤ =>
    let w := nextReferences q u.1 z
    (labels M g w).image fun s => (u, w, s)
  have hout (u z) : #(out u z) ≤ 4 * M := card_image_le.trans (labels_bound hM _ _)
  apply le_trans _ (union_bound (copies M y q g)
    (fun u => out u (u.1 0 + 1) ∪ out u (u.1 0 - 1))
    (k := 8 * M) fun u => (card_union_le _ _).trans
      ((Nat.add_le_add (hout u _) (hout u _)).trans (by omega)))
  apply card_le_card
  rintro ⟨u,w,s⟩ he
  obtain ⟨hc,hm⟩ := mem_filter.mp he
  obtain ⟨hu,hw⟩ := mem_product.mp hc
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp hw
  obtain ⟨t,ht,heq⟩ := mem_image.mp ha
  cases heq
  refine mem_biUnion.mpr ⟨u,hu,mem_union.mpr ?_⟩
  rcases hm.2 with h | h
  · left
    dsimp only at h
    subst w
    exact mem_image.mpr ⟨s,ht,rfl⟩
  · right
    dsimp only at h
    subst w
    exact mem_image.mpr ⟨s,ht,rfl⟩

/-- The program has `O(M ^ 4)` variables and constraints, where `M = N / d 0`, with one constant for
all grids, numbers of scales and costs. The variables are the edge flows, the masses on the starting
copies and one upper bound for the absolute value at each nonterminal copy. The constraints are the
signs of the flows and masses, the total mass, the balance at each nonterminal copy, one count for each
scale and two inequalities for each absolute value. -/
theorem program_size :
    ∃ C : ℕ, ∀ (L N x : ℕ) (d : Fin (L + 1) → ℕ) (c : ℝ), IsGrid N x d → 0 ≤ c →
      let M := N / d 0
      let q : Fin (L + 1) → ℕ := fun i => d i / d 0
      let E := (edges M (x / d 0) q (c / d 0)).card
      let A := ((copies M (x / d 0) q (c / d 0)).filter
        fun u => u.1 = fun _ => ((x / d 0 : ℕ) : ℤ)).card
      let U := ((copies M (x / d 0) q (c / d 0)).filter
        fun u => 0 < u.1 0 ∧ u.1 0 < (M : ℤ)).card
      E + A + U ≤ C * M ^ 4 ∧ (E + A) + 1 + U + (L + 1) + 2 * U ≤ C * M ^ 4 := by
  refine ⟨194, ?_⟩
  intro L N x d c hd _ M q E A U
  have hL : L < M := (Nat.lt_two_pow_self).trans_le hd.num_bound
  have hM : 1 ≤ M := by omega
  have hq : q 0 = 1 := Nat.div_self hd.scale_pos
  have hp (i) : 0 < q i :=
    Nat.div_pos (hd.strictMono.monotone (Fin.zero_le i)) hd.scale_pos
  have hy (i) : q i ∣ x / d 0 :=
    Nat.div_dvd_div (hd.divides (Fin.zero_le i)) (hd.divides_start i)
  have hv := vertex_bound hq hp hy hd.num_bound
  let C := copies M (x / d 0) q (c / d 0)
  have hC : #C ≤ 16 * M ^ 3 := by
    unfold C copies
    apply (union_bound _ _ (k := 4*M) (fun a =>
      card_image_le.trans (labels_bound hM _ a))).trans
    apply (Nat.mul_le_mul_right _ hv).trans
    change 4 * M ^ 2 * (4 * M) ≤ _
    exact le_of_eq (by ring)
  have he : E ≤ 128 * M ^ 4 := by
    apply (edge_bound hM _).trans
    apply (Nat.mul_le_mul_right _ hC).trans
    exact le_of_eq (by ring)
  have hA : A ≤ #C := card_filter_le _ _
  have hU : U ≤ #C := card_filter_le _ _
  have h₁ : M ≤ M ^ 4 := Nat.le_self_pow (by decide) _
  have h₂ : M ^ 3 ≤ M ^ 4 := Nat.pow_le_pow_right hM (by decide)
  constructor <;> omega

end CoarseMoveCountTradeableVolatilitySynthesis

