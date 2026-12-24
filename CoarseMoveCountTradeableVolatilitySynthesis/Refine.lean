/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Realize

/-!
# Refining the smallest spacing

Every arc of a net is replaced by a corridor of `p` smaller steps. The walk in a corridor is fair
strictly between its ends and the label is interpolated linearly. The weights chosen here make the
balance and the cost telescope. A bound for the cost is multiplied by `p`, the old counts are kept,
and there are `p ^ 2` small steps in place of each old one.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

namespace Net
open scoped Classical
noncomputable section

variable {L M p : ℕ} {q : Fin (L+1) → ℕ} {g b : ℝ} {F : Arcs L} {α : Node L →₀ ℝ}

/-- The node at offset `i` in the corridor of the arc from `u` to `w`. -/
def corr (p : ℕ) (e : Node L × Node L) (i : ℕ) : Node (L+1) :=
  (Fin.cons ((p : ℤ) * e.1.1 0 + i * (e.2.1 0 - e.1.1 0))
      fun j => (p : ℤ) * if i < p then e.1.1 j else e.2.1 j,
    p * e.1.2 + i * (e.2.2 - e.1.2))

/-- The image of a node. -/
def lift (p : ℕ) (u : Node L) : Node (L+1) :=
  (Fin.cons ((p : ℤ) * u.1 0) fun j => (p : ℤ) * u.1 j, p * u.2)

/-- Weights in one corridor. -/
def block (p : ℕ) (e : Node L × Node L) : Arcs (L+1) :=
  ∑ i ∈ range p, (Finsupp.single (corr p e i,corr p e (i+1)) ((p : ℝ) - i) +
    Finsupp.single (corr p e (i+1),corr p e i) ((p : ℝ) - i - 1))

/-- Refinement of all arcs. -/
def refine (p : ℕ) : Arcs L →ₗ[ℝ] Arcs (L+1) := Finsupp.linearCombination ℝ (block p)

/-- Refinement of the initial masses. -/
def refineInit (p : ℕ) : (Node L →₀ ℝ) →ₗ[ℝ] (Node (L+1) →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun u => Finsupp.single (lift p u) 1

theorem pair_refine (φ : Node (L+1) × Node (L+1) → ℝ) (F : Arcs L) :
    pair φ (refine p F) = pair (fun e => pair φ (block p e)) F := by
  rw [refine,Finsupp.linearCombination_apply,Finsupp.sum,map_sum]
  simp only [map_smul]
  rfl

theorem pair_refineInit (φ : Node (L+1) → ℝ) (α : Node L →₀ ℝ) :
    pair φ (refineInit p α) = pair (fun u => φ (lift p u)) α := by
  rw [refineInit,Finsupp.linearCombination_apply,Finsupp.sum,map_sum]
  simp only [map_smul,pair_single,one_mul]
  rfl

theorem pair_block (φ : Node (L+1) × Node (L+1) → ℝ) (e : Node L × Node L) :
    pair φ (block p e) = ∑ i ∈ range p, (((p : ℝ) - i) * φ (corr p e i,corr p e (i+1)) +
      ((p : ℝ) - i - 1) * φ (corr p e (i+1),corr p e i)) := by
  simp only [block,map_sum,map_add,pair_single]

theorem corr_zero (hp : 0 < p) (e : Node L × Node L) : corr p e 0 = lift p e.1 := by
  simp [corr,lift,hp]

theorem corr_end (e : Node L × Node L) : corr p e p = lift p e.2 := by
  simp only [corr,lift,lt_irrefl,ite_false]
  congr 1
  · congr 1; ring
  · ring

theorem block_ne {e : Node L × Node L} {a} (h : block p e a ≠ 0) :
    (∃ i < p, a = (corr p e i,corr p e (i+1))) ∨
      ∃ i, i+1 < p ∧ a = (corr p e (i+1),corr p e i) := by
  rw [block,Finsupp.finsetSum_apply] at h
  obtain ⟨i,hi,h⟩ := exists_ne_zero_of_sum_ne_zero h
  have hi := mem_range.mp hi
  rw [Finsupp.add_apply,Finsupp.single_apply,Finsupp.single_apply] at h
  by_cases h₁ : (corr p e i,corr p e (i+1)) = a
  · exact .inl ⟨i,hi,h₁.symm⟩
  by_cases h₂ : (corr p e (i+1),corr p e i) = a
  · refine .inr ⟨i,lt_of_le_of_ne hi ?_,h₂.symm⟩
    intro he
    have : (p : ℝ) = i + 1 := by exact_mod_cast he.symm
    simp [h₁,this] at h
  · simp [h₁,h₂] at h

theorem block_nonneg (e : Node L × Node L) (a) : 0 ≤ block p e a := by
  rw [block,Finsupp.finsetSum_apply]
  apply sum_nonneg
  intro i hi
  have : (i : ℝ) + 1 ≤ p := by exact_mod_cast mem_range.mp hi
  rw [Finsupp.add_apply,Finsupp.single_apply,Finsupp.single_apply]
  split <;> split <;> linarith

theorem block_forward {e : Node L × Node L} {i : ℕ} (hi : i < p) :
    block p e (corr p e i,corr p e (i+1)) ≠ 0 := by
  rw [block,Finsupp.finsetSum_apply]
  apply ne_of_gt
  refine sum_pos' (fun j hj => ?_) ⟨i,mem_range.mpr hi,?_⟩
  · have : (j : ℝ) + 1 ≤ p := by exact_mod_cast mem_range.mp hj
    rw [Finsupp.add_apply,Finsupp.single_apply,Finsupp.single_apply]
    split <;> split <;> linarith
  · have : (i : ℝ) + 1 ≤ p := by exact_mod_cast hi
    rw [Finsupp.add_apply,Finsupp.single_apply,Finsupp.single_apply,ite_eq_left rfl]
    split <;> linarith

theorem refine_apply (F : Arcs L) (a) : refine p F a = pair (fun e => block p e a) F := by
  rw [refine,Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.finsetSum_apply]
  rfl

theorem refine_ne {a} (h : refine p F a ≠ 0) : ∃ e, F e ≠ 0 ∧ block p e a ≠ 0 := by
  by_contra! hn
  apply h
  rw [refine_apply]
  exact pair_eq_zero hn

theorem ne_refine (hF : ∀ e, 0 ≤ F e) {e a} (he : F e ≠ 0) (ha : block p e a ≠ 0) :
    refine p F a ≠ 0 := by
  rw [refine_apply]
  exact (pair_pos hF (fun e _ => block_nonneg e a) he ((block_nonneg e a).lt_of_ne' ha)).ne'

theorem refineInit_apply (α : Node L →₀ ℝ) (a) :
    refineInit p α a = pair (fun u => if lift p u = a then 1 else 0) α := by
  rw [refineInit,Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply,Finsupp.single_apply]
  rfl

theorem refineInit_ne {a} (h : refineInit p α a ≠ 0) : ∃ u, α u ≠ 0 ∧ a = lift p u := by
  by_contra! hn
  apply h
  rw [refineInit_apply]
  exact pair_eq_zero fun u hu => ite_eq_right (hn u hu).symm

theorem ne_refineInit (hα : ∀ u, 0 ≤ α u) {u} (hu : α u ≠ 0) : refineInit p α (lift p u) ≠ 0 := by
  rw [refineInit_apply]
  exact (pair_pos hα (fun _ _ => by split <;> norm_num) hu (by simp)).ne'

/-- Scales after refinement. -/
def fine (p : ℕ) (q : Fin (L+1) → ℕ) : Fin (L+2) → ℕ := Fin.cons 1 fun j => p * q j

theorem lift_inside (hp : 0 < p) (u : Node L) : Inside (p*M) (lift p u) ↔ Inside M u := by
  have : (0 : ℤ) < p := by exact_mod_cast hp
  simp only [Inside,lift,Fin.cons_zero,Nat.cast_mul]
  rw [mul_pos_iff_of_pos_left this,mul_lt_mul_iff_right₀ this]

theorem lift_good (hp : 0 < p) {u : Node L} (h : Good M g u) : Good (p*M) (p*g) (lift p u) := by
  have : (0 : ℝ) < p := by exact_mod_cast hp
  constructor
  · simp only [lift,Fin.cons_zero]
    push_cast
    rw [← mul_sub,abs_mul,abs_of_pos this]
    exact mul_le_mul_of_nonneg_left h.1 this.le
  · intro hn
    simp only [lift,Fin.cons_zero]
    rw [h.2 (mt (lift_inside hp u).mpr hn)]
    push_cast
    rfl

section Corridor
variable {e : Node L × Node L}

theorem move_price (hq : q 0 = 1) (h : IsMove M q e.1.1 e.2.1) :
    (e.2.1 0 = e.1.1 0 + 1 ∨ e.2.1 0 = e.1.1 0 - 1) ∧
      ∀ j, e.2.1 j = if (q j : ℤ) ∣ e.2.1 0 then e.2.1 0 else e.1.1 j := by
  have h₀ (r : ℤ) : nextReferences q e.1.1 r 0 = r := by simp [nextReferences,hq]
  rcases h.2 with h | h <;> rw [h,h₀]
  · exact ⟨.inl rfl,fun j => rfl⟩
  · exact ⟨.inr rfl,fun j => rfl⟩

theorem corr_inside (hp : 0 < p) (hq : q 0 = 1) (h : IsMove M q e.1.1 e.2.1) {i : ℕ} (hi : i < p) :
    Inside (p*M) (corr p e i) := by
  have hm := (move_price hq h).1
  have h₁ := h.1
  have h₂ : (p : ℤ) * 1 ≤ p * e.1.1 0 := by apply mul_le_mul_of_nonneg_left <;> omega
  have h₃ : (p : ℤ) * (e.1.1 0 + 1) ≤ p * M := by apply mul_le_mul_of_nonneg_left <;> omega
  simp only [Inside,corr,Fin.cons_zero,Nat.cast_mul]
  rcases hm with hm | hm <;> rw [hm] <;> constructor <;> ring_nf at * <;> omega

theorem corr_price (i : ℕ) : ((corr p e i).1 0 : ℝ) =
    p * e.1.1 0 + i * ((e.2.1 0 : ℝ) - e.1.1 0) := by
  simp [corr]

theorem corr_good (hp : 0 < p) (hq : q 0 = 1) (h : IsMove M q e.1.1 e.2.1)
    (h₁ : Good M g e.1) (h₂ : Good M g e.2) {i : ℕ} (hi : i ≤ p) :
    Good (p*M) (p*g) (corr p e i) := by
  rcases hi.eq_or_lt with rfl | hi
  · rw [corr_end]
    exact lift_good hp h₂
  refine ⟨?_,fun hn => absurd (corr_inside hp hq h hi) hn⟩
  rw [corr_price]
  simp only [corr]
  have ha := abs_le.mp h₁.1
  have hb := abs_le.mp h₂.1
  have h₃ : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have h₄ : (0 : ℝ) ≤ p - i := by
    have : (i : ℝ) < p := by exact_mod_cast hi
    linarith
  rw [show p * e.1.2 + i * (e.2.2 - e.1.2) - (p * e.1.1 0 + i * ((e.2.1 0 : ℝ) - e.1.1 0)) =
    (p - i) * (e.1.2 - e.1.1 0) + i * (e.2.2 - e.2.1 0) by ring,abs_le]
  constructor <;> nlinarith

theorem corr_step (hp : 0 < p) (hq : q 0 = 1) (hd : ∀ j, (q j : ℤ) ∣ e.1.1 j)
    (hn : ∀ j, |e.1.1 0 - e.1.1 j| < q j) (h : IsMove M q e.1.1 e.2.1) {i : ℕ} (hi : i < p) :
    IsMove (p*M) (fine p q) (corr p e i).1 (corr p e (i+1)).1 ∧
      (i+1 < p → IsMove (p*M) (fine p q) (corr p e (i+1)).1 (corr p e i).1) := by
  obtain ⟨hm,hr⟩ := move_price hq h
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  -- an interior point of the corridor is not on a coarser grid, except at the current reference
  have key (j : Fin (L+1)) (k : ℕ) (hk : k < p)
      (hk' : (((p * q j : ℕ) : ℤ)) ∣ (corr p e k).1 0) : (corr p e k).1 0 = p * e.1.1 j := by
    have hd' : (p : ℤ) ∣ k * (e.2.1 0 - e.1.1 0) := by
      have := dvd_trans (Dvd.intro (q j : ℤ) (by push_cast; rfl) : (p : ℤ) ∣ ((p * q j : ℕ) : ℤ)) hk'
      simp only [corr,Fin.cons_zero] at this
      exact (dvd_add_right (dvd_mul_right _ _)).mp this
    have hk₀ : k = 0 := by
      have : (p : ℤ) ∣ k := by
        rcases hm with hm | hm <;> rw [hm] at hd' <;> ring_nf at hd'
        · exact hd'
        · exact (dvd_neg.mp hd')
      exact Nat.eq_zero_of_dvd_of_lt (by exact_mod_cast this) hk
    subst hk₀
    simp only [corr,Fin.cons_zero,Nat.cast_zero,zero_mul,add_zero,Nat.cast_mul] at hk' ⊢
    have hk' := (mul_dvd_mul_iff_left hp'.ne').mp hk'
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (dvd_sub hk' (hd j)) (by
      have := hn j; rw [abs_eq_max_neg] at this; omega)
    rw [sub_eq_zero.mp this]
  have price (k : ℕ) : (corr p e k).1 0 = p * e.1.1 0 + k * (e.2.1 0 - e.1.1 0) := rfl
  have tail (k : ℕ) (j) : (corr p e k).1 (Fin.succ j) =
    p * if k < p then e.1.1 j else e.2.1 j := rfl
  have fwd : (corr p e (i+1)).1 =
      nextReferences (fine p q) (corr p e i).1 ((corr p e (i+1)).1 0) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [nextReferences,fine]
    · simp only [nextReferences,fine,Fin.cons_succ,tail,ite_eq_left hi]
      by_cases hl : i+1 < p
      · rw [ite_eq_left hl]
        split
        next hv => exact (key j _ hl hv).symm
        next => rfl
      · have he : i+1 = p := by omega
        rw [ite_eq_right hl,he,price,hr j]
        rw [show (p : ℤ) * e.1.1 0 + p * (e.2.1 0 - e.1.1 0) = p * e.2.1 0 by ring,Nat.cast_mul]
        simp only [mul_dvd_mul_iff_left hp'.ne']
        split <;> rfl
  have back (hl : i+1 < p) : (corr p e i).1 =
      nextReferences (fine p q) (corr p e (i+1)).1 ((corr p e i).1 0) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [nextReferences,fine]
    · simp only [nextReferences,fine,Fin.cons_succ,tail,ite_eq_left hi,ite_eq_left hl]
      split
      next hv => exact (key j _ hi hv).symm
      next => rfl
  have hs : (corr p e (i+1)).1 0 = (corr p e i).1 0 + (e.2.1 0 - e.1.1 0) := by
    rw [price,price]; push_cast; ring
  constructor
  · refine ⟨corr_inside hp hq h hi,?_⟩
    rcases hm with hm | hm
    · left; rwa [hs,hm,add_sub_cancel_left] at fwd
    · right; rwa [hs,hm,show e.1.1 0 - 1 - e.1.1 0 = -1 by ring] at fwd
  · intro hl
    refine ⟨corr_inside hp hq h hl,?_⟩
    have hs' : (corr p e i).1 0 = (corr p e (i+1)).1 0 - (e.2.1 0 - e.1.1 0) := by rw [hs]; ring
    have back := back hl
    rcases hm with hm | hm
    · right; rwa [hs',hm,add_sub_cancel_left] at back
    · left; rwa [hs',hm,show e.1.1 0 - 1 - e.1.1 0 = -1 by ring,sub_neg_eq_add] at back

end Corridor

/-- References are multiples of their scales, less than one spacing away from the price. -/
def Valid (q : Fin (L+1) → ℕ) (v : Fin (L+1) → ℤ) : Prop :=
  ∀ j, (q j : ℤ) ∣ v j ∧ |v 0 - v j| < q j

theorem Valid.move {v w : Fin (L+1) → ℤ} (hq : q 0 = 1) (hv : Valid q v) (h : IsMove M q v w) :
    Valid q w := by
  obtain ⟨hm,hr⟩ := move_price (e := ((v,0),(w,0))) hq h
  dsimp only at hm hr
  intro j
  have hn := abs_lt.mp (hv j).2
  have := updated_near (hv j).1 (y := w 0) (z := v 0) ⟨by omega,by omega⟩ hm
  rw [hr j]
  exact ⟨this.1,abs_lt.mpr ⟨by linarith [this.2.1],by linarith [this.2.2]⟩⟩

theorem Reach.valid (hr : Reach F α) (h : IsNet M q g F α) (hq : q 0 = 1)
    (hα : ∀ u, α u ≠ 0 → Valid q u.1) : ∀ e, F e ≠ 0 → Valid q e.1.1 :=
  hr (fun u => Valid q u.1) hα fun e he hv => hv.move hq (h.move e he)

theorem IsNet.refine (h : IsNet M q g F α) (hp : 0 < p) (hq : q 0 = 1)
    (hv : ∀ e, F e ≠ 0 → Valid q e.1.1) :
    IsNet (p*M) (fine p q) (p*g) (refine p F) (refineInit p α) where
  pos a := by rw [refine_apply]; exact pair_nonneg h.pos fun e _ => block_nonneg e a
  src a := by rw [refineInit_apply]; exact pair_nonneg h.src fun e _ => by split <;> norm_num
  move a ha := by
    obtain ⟨e,he,ha⟩ := refine_ne ha
    have hs := fun i hi => corr_step (i := i) hp hq (fun j => (hv e he j).1)
      (fun j => (hv e he j).2) (h.move e he) hi
    rcases block_ne ha with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
    · exact (hs i hi).1
    · exact (hs i (by omega)).2 hi
  good a ha := by
    obtain ⟨e,he,ha⟩ := refine_ne ha
    have hs := fun i hi => corr_good (i := i) hp hq (h.move e he) (h.good e he).1 (h.good e he).2 hi
    rcases block_ne ha with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
    · exact ⟨hs i hi.le,hs _ hi⟩
    · exact ⟨hs _ hi.le,hs i (by omega)⟩
  init a ha := by
    obtain ⟨u,hu,rfl⟩ := refineInit_ne ha
    exact ⟨(lift_inside hp u).mpr (h.init u hu).1,lift_good hp (h.init u hu).2⟩
  bal ψ hψ := by
    rw [pair_refine,pair_refineInit,← h.bal (fun u => ψ (lift p u))
      (fun u hu => hψ _ (mt (lift_inside hp u).mp hu))]
    congr 1
    apply pair_congr
    intro e _
    rw [pair_block,← corr_zero hp,← corr_end,← sum_range_sub (fun i => ψ (corr p e i))]
    exact sum_congr rfl fun i _ => by ring

theorem refine_mass : pair (fun _ => 1) (refineInit p α) = pair (fun _ => 1) α := by
  rw [pair_refineInit]

theorem CostLe.refine (h : CostLe F b) (hp : 0 < p) : CostLe (refine p F) (p*b) := by
  intro σ hσ
  rw [pair_refine]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h (fun u => σ (lift p u))
    (fun u => hσ _)) (Nat.cast_nonneg p))
  rw [← pair_mul]
  apply pair_congr
  intro e _
  have ht := sum_range_sub' (fun i : ℕ => ((p : ℝ) - i) * σ (corr p e i)) p
  rw [pair_block]
  calc _ = (e.2.2 - e.1.2) * ∑ i ∈ range p, (((p : ℝ) - i) * σ (corr p e i) -
        ((p : ℝ) - (i+1 : ℕ)) * σ (corr p e (i+1))) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        simp only [corr]
        push_cast
        ring
    _ = _ := by rw [ht,corr_zero hp]; push_cast; ring

theorem count_refine (hp : 0 < p) (F : Arcs L) (j : Fin (L+1)) :
    count j.succ (Net.refine p F) = count j F := by
  rw [count,pair_refine,count]
  apply pair_congr
  intro e _
  obtain ⟨r,rfl⟩ : ∃ r, p = r+1 := ⟨p-1,by omega⟩
  have hp' : ((r+1 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [pair_block,sum_range_succ,sum_eq_zero]
  · simp only [corr,Fin.cons_succ,lt_irrefl,ite_false,Nat.lt_succ_self,ite_true]
    simp only [ne_eq,mul_right_inj' hp']
    push_cast
    split <;> simp
  · intro i hi
    have := mem_range.mp hi
    simp [corr,this,show i < r+1 by omega]

theorem steps_refine (h : IsNet M q g F α) (hq : q 0 = 1) :
    count 0 (Net.refine p F) = p^2 * count 0 F := by
  rw [count,pair_refine,count,← pair_mul]
  apply pair_congr
  intro e he
  have hm := (move_price hq (h.move e he)).1
  have h₁ : e.1.1 0 ≠ e.2.1 0 := by omega
  have h₂ (i : ℕ) : (corr p e i).1 0 ≠ (corr p e (i+1)).1 0 := by
    simp only [corr,Fin.cons_zero]
    push_cast
    intro h'
    apply h₁
    linarith
  rw [pair_block]
  simp only [h₁,h₂,(h₂ _).symm,ne_eq,not_false_eq_true,ite_true,mul_one]
  have ht := sum_range_sub' (fun i : ℕ => ((p : ℝ) - i)^2) p
  simp only [Nat.cast_zero,sub_zero,sub_self] at ht
  rw [show (p : ℝ)^2 = p^2 - 0^2 by ring,← ht]
  apply sum_congr rfl
  intro i _
  push_cast
  ring

theorem Reach.refine (hr : Reach F α) (hF : ∀ e, 0 ≤ F e) (hα : ∀ u, 0 ≤ α u) (hp : 0 < p) :
    Reach (Net.refine p F) (refineInit p α) := by
  intro P hP hs a ha
  have along (e) (he : F e ≠ 0) (h₀ : P (lift p e.1)) : ∀ i ≤ p, P (corr p e i) := by
    intro i hi
    induction i with
    | zero => rwa [corr_zero hp]
    | succ i ih => exact hs _ (ne_refine hF he (block_forward hi)) (ih (by omega))
  have hall := hr (fun u => P (lift p u)) (fun u hu => hP _ (ne_refineInit hα hu))
    (fun e he h₀ => by
      have := along e he h₀ p le_rfl
      rwa [corr_end] at this)
  obtain ⟨e,he,ha⟩ := refine_ne ha
  have := along e he (hall e he)
  rcases block_ne ha with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · exact this i hi.le
  · exact this _ hi.le

/-- The realization step of Section 4 for an arbitrary finest scale. One refinement of the net
replaces the lift of Section 1. -/
theorem law {N x : ℕ} {d : Fin (L+1) → ℕ} {c : ℝ} (hd : IsGrid N x d) (hc : 0 ≤ c)
    (h : IsNet (N / d 0) (IsGrid.scales d) (c / d 0) F α)
    (hs : ∀ u, α u ≠ 0 → u.1 = fun _ => ((x / d 0 : ℕ) : ℤ)) (h₁ : pair (fun _ => 1) α = 1)
    (hr : Reach F α) (hb : CostLe F b) :
    ∃ Q ∈ lawsWithMeans N x d (fun i => count i F),
      Integrable (fun ω => (settleTime N ω : ℝ)) Q ∧ CapsEveryRule N c Q ((d 0 * b : ℝ) : EReal) := by
  have hp := hd.scale_pos
  have hq : IsGrid.scales d 0 = 1 := Nat.div_self hp
  have hdv (j) : d 0 * IsGrid.scales d j = d j := Nat.mul_div_cancel' (hd.divides (Fin.zero_le j))
  have hN : d 0 * (N / d 0) = N := Nat.mul_div_cancel' (hd.divides_end 0)
  have hx : d 0 * (x / d 0) = x := Nat.mul_div_cancel' (hd.divides_start 0)
  have hv := hr.valid h hq (fun u hu j => by
    rw [hs u hu,sub_self,abs_zero]
    refine ⟨?_,?_⟩
    · have : IsGrid.scales d j ∣ x / d 0 := by
        rw [← Nat.mul_dvd_mul_iff_left hp,hdv,hx]
        exact hd.divides_start j
      exact Int.natCast_dvd_natCast.mpr this
    · have := Nat.pos_of_mul_pos_left ((hdv j).symm ▸ hd.pos j)
      exact_mod_cast this)
  obtain ⟨Q,h₂,h₃,h₄,h₅⟩ := (h.refine hp hq hv).tick_law (x := x) (hr.refine h.pos h.src hp)
    (refine_mass.trans h₁) rfl
    (fun a ha => by
      obtain ⟨u,hu,rfl⟩ := refineInit_ne ha
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp only [lift,Fin.cons_zero,Fin.cons_succ,hs u hu] <;>
        exact_mod_cast hx)
    hd.start_pos (by rw [hN]; exact hd.start_lt)
    (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hc (Nat.cast_nonneg _))) (hb.refine hp)
  rw [hN] at h₂ h₃ h₄ h₅
  rw [mul_div_cancel₀ _ (by exact_mod_cast hp.ne' : (d 0 : ℝ) ≠ 0)] at h₅
  refine ⟨Q,⟨h₂,fun i => ?_⟩,h₄,h₅⟩
  have := h₃ i.succ
  rw [count_refine hp] at this
  simpa only [fine,Fin.cons_succ,hdv] using this

end
end Net

end CoarseMoveCountTradeableVolatilitySynthesis
