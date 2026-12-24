/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Net
public import CoarseMoveCountTradeableVolatilitySynthesis.Shadow

/-!
# Price walks from reachable nets

On the tick grid a reachable net of initial mass one is the vector of expected transitions of a
finite Markov chain. The chain moves along an arc with probability proportional to its weight.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

namespace Net
open scoped Classical
open Occupation
noncomputable section

variable {L M x : ℕ} {q : Fin (L+1) → ℕ} {g b : ℝ} {F : Arcs L} {α : Node L →₀ ℝ}

/-- All nodes used by the net. -/
def nodes (F : Arcs L) (α : Node L →₀ ℝ) : Finset (Node L) :=
  F.support.image Prod.fst ∪ F.support.image Prod.snd ∪ α.support

theorem fst_mem {e} (he : F e ≠ 0) : e.1 ∈ nodes F α :=
  mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (Finsupp.mem_support_iff.mpr he)))

theorem snd_mem {e} (he : F e ≠ 0) : e.2 ∈ nodes F α :=
  mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (Finsupp.mem_support_iff.mpr he)))

theorem init_mem {u} (hu : α u ≠ 0) : u ∈ nodes F α :=
  mem_union_right _ (Finsupp.mem_support_iff.mpr hu)

/-- Total weight leaving a node. -/
def out (F : Arcs L) (u : Node L) : ℝ := pair (fun e => if e.1 = u then 1 else 0) F

/-- Total weight entering a node. -/
def into (F : Arcs L) (u : Node L) : ℝ := pair (fun e => if e.2 = u then 1 else 0) F

theorem sum_pair (F : Arcs L) (α : Node L →₀ ℝ) (K : Node L × Node L → ℝ) :
    ∑ i : nodes F α, ∑ j : nodes F α, F (i.1,j.1) * K (i.1,j.1) = pair K F := by
  rw [pair_on K F (s := nodes F α ×ˢ nodes F α)]
  · rw [sum_product]
    rw [← sum_coe_sort (nodes F α)]
    exact sum_congr rfl fun i _ => sum_coe_sort (nodes F α) (fun j => F (i.1,j) * K (i.1,j))
  · intro e he
    have := Finsupp.mem_support_iff.mp he
    exact mem_product.mpr ⟨fst_mem this,snd_mem this⟩

theorem sum_out (F : Arcs L) (α : Node L →₀ ℝ) (u : nodes F α) :
    ∑ j : nodes F α, F (u.1,j.1) = out F u.1 := by
  rw [out,← sum_pair F α]
  simp only [mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  simp only [Subtype.coe_inj]
  exact sum_congr rfl fun j _ => by rw [sum_ite_eq' univ u]; simp

theorem sum_into (F : Arcs L) (α : Node L →₀ ℝ) (u : nodes F α) :
    ∑ i : nodes F α, F (i.1,u.1) = into F u.1 := by
  rw [into,← sum_pair F α]
  simp only [mul_ite,mul_one,mul_zero,Subtype.coe_inj]
  exact sum_congr rfl fun i _ => by rw [sum_ite_eq' univ u]; simp

theorem IsNet.balance (h : IsNet M q g F α) {u : Node L} (hu : Inside M u) :
    out F u = into F u + α u := by
  have he := h.bal (fun v => if v = u then 1 else 0) (fun v hv => ite_eq_right (by
    rintro rfl; exact hv hu))
  rw [pair_sub] at he
  have ha : pair (fun v => if v = u then (1 : ℝ) else 0) α = α u := by
    rw [pair_on _ α (s := insert u α.support) (subset_insert _ _)]
    simp
  rw [ha] at he
  unfold out into
  linarith

theorem IsNet.out_pos (h : IsNet M q g F α) (u : nodes F α) (hu : Inside M u.1) :
    0 < out F u.1 := by
  have hn (e : Node L × Node L) (_ : F e ≠ 0) (p : Prop) [Decidable p] :
      (0 : ℝ) ≤ if p then 1 else 0 := by split <;> norm_num
  have hin : 0 ≤ into F u.1 := pair_nonneg h.pos fun e he => hn e he _
  obtain ⟨u,hm⟩ := u
  rcases mem_union.mp hm with hm | hm
  · rcases mem_union.mp hm with hm | hm
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hm
      exact pair_pos h.pos (fun e he => hn e he _) (Finsupp.mem_support_iff.mp he) (by simp)
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hm
      rw [h.balance hu]
      exact add_pos_of_pos_of_nonneg
        (pair_pos h.pos (fun e he => hn e he _) (Finsupp.mem_support_iff.mp he) (by simp)) (h.src _)
  · rw [h.balance hu]
    exact add_pos_of_nonneg_of_pos hin ((h.src _).lt_of_ne' (Finsupp.mem_support_iff.mp hm))

/-- Expected visits, with arrivals counted at settlement. -/
def visits (M : ℕ) (F : Arcs L) (u : Node L) : ℝ := if Inside M u then out F u else into F u

theorem IsNet.flow (h : IsNet M q g F α) (i j : nodes F α) :
    visits M F i.1 * (F (i.1,j.1) / out F i.1) = F (i.1,j.1) := by
  by_cases hi : Inside M i.1
  · rw [visits,ite_eq_left hi,mul_div_cancel₀ _ (h.out_pos i hi).ne']
  · have : F (i.1,j.1) = 0 := by
      by_contra hn
      exact hi (h.move _ hn).1
    simp [this]

/-- The Markov chain with the net as its expected transitions. -/
def IsNet.chain (h : IsNet M q g F α) (hr : Reach F α) (h₁ : pair (fun _ => 1) α = 1) :
    Chain (nodes F α) where
  P i j := F (i.1,j.1) / out F i.1
  α i := α i.1
  v i := visits M F i.1
  stop i := if Inside M i.1 then 0 else 1
  balance := by
    have hn (u) : 0 ≤ out F u := pair_nonneg h.pos fun e _ => by split <;> norm_num
    have hn' (u) : 0 ≤ into F u := pair_nonneg h.pos fun e _ => by split <;> norm_num
    refine ⟨fun i j => div_nonneg (h.pos _) (hn _),fun i => h.src _,fun i => ?_,fun j => ?_⟩
    · unfold visits
      split
      · exact hn _
      · exact hn' _
    · simp only [h.flow]
      rw [sum_into,visits]
      split
      · rw [h.balance (by assumption),add_comm]
      · have : α j.1 = 0 := by
          by_contra hn
          have := (h.init _ hn).1
          contradiction
        rw [this,zero_add]
  reach := by
    intro j hj
    let R : nodes F α → nodes F α → Prop := fun a b => 0 < F (a.1,b.1) / out F a.1
    let p : Node L → Prop := fun u => ∀ hu : u ∈ nodes F α,
      ∃ i : nodes F α, 0 < α i.1 ∧ Relation.ReflTransGen R i ⟨u,hu⟩
    have hs (e) (he : F e ≠ 0) (hp : p e.1) : p e.2 := by
      intro hu
      obtain ⟨i,hi,hi'⟩ := hp (fst_mem he)
      exact ⟨i,hi,hi'.tail (div_pos ((h.pos _).lt_of_ne' he)
        (h.out_pos ⟨e.1,fst_mem he⟩ (h.move e he).1))⟩
    have hp : ∀ u, α u ≠ 0 → p u := fun u hu hm => ⟨⟨u,hm⟩,(h.src u).lt_of_ne' hu,.refl⟩
    have hall := hr p hp hs
    suffices hh : p j.1 from hh j.2
    obtain ⟨u,hm⟩ := j
    rcases mem_union.mp hm with hm | hm
    · rcases mem_union.mp hm with hm | hm
      · obtain ⟨e,he,rfl⟩ := mem_image.mp hm
        exact hall e (Finsupp.mem_support_iff.mp he)
      · obtain ⟨e,he,rfl⟩ := mem_image.mp hm
        have he := Finsupp.mem_support_iff.mp he
        exact hs e he (hall e he)
    · exact hp u (Finsupp.mem_support_iff.mp hm)
  stop_nonneg i := by split <;> norm_num
  row i := by
    rw [← sum_div,sum_out]
    split
    next hi => rw [div_self (h.out_pos i hi).ne',zero_add]
    next hn =>
      have : out F i.1 = 0 := by
        refine pair_eq_zero fun e he => ite_eq_right fun h' : e.1 = i.1 => hn ?_
        rw [← h']
        exact (h.move e he).1
      rw [this,div_zero,add_zero]
  start := by
    rw [← h₁,pair_on _ α (s := nodes F α) (fun u hu => init_mem (Finsupp.mem_support_iff.mp hu))]
    simpa using sum_coe_sort (nodes F α) (fun u => α u)

/-- The price walk of a net on the tick grid. -/
def IsNet.walk (h : IsNet M q g F α) (hr : Reach F α) (h₁ : pair (fun _ => 1) α = 1)
    (hq : q 0 = 1) (hx : ∀ u, α u ≠ 0 → u.1 = fun _ => (x : ℤ)) : Walk M x (nodes F α) where
  toChain := h.chain hr h₁
  X i := i.1.1 0
  start_price i hi := by rw [hx i.1 (ne_of_gt hi)]
  step i j hp := by
    have hn : F (i.1,j.1) ≠ 0 := by
      intro hz
      simp [IsNet.chain,hz] at hp
    obtain ⟨hi,hm⟩ := h.move _ hn
    refine ⟨hi,?_⟩
    rcases hm with hm | hm
    · left
      rw [show j.1.1 = _ from hm]
      simp [nextReferences,hq]
    · right
      rw [show j.1.1 = _ from hm]
      simp [nextReferences,hq]
  finish i hi := by
    by_cases hn : Inside M i.1
    · simp [IsNet.chain,hn] at hi
    · have hb : 0 ≤ i.1.1 0 ∧ i.1.1 0 ≤ M := by
        obtain ⟨u,hm⟩ := i
        rcases mem_union.mp hm with hm | hm
        · rcases mem_union.mp hm with hm | hm
          · obtain ⟨e,he,rfl⟩ := mem_image.mp hm
            exact absurd (h.move e (Finsupp.mem_support_iff.mp he)).1 hn
          · obtain ⟨e,he,rfl⟩ := mem_image.mp hm
            obtain ⟨hi,hm⟩ := h.move e (Finsupp.mem_support_iff.mp he)
            dsimp only
            rcases hm with hm | hm <;> rw [hm] <;> simp [nextReferences,hq] <;> omega
        · exact absurd (h.init u (Finsupp.mem_support_iff.mp hm)).1 hn
      unfold Inside at hn
      omega

/-- The realization step of Section 4 when the finest scale is one tick. -/
theorem IsNet.tick_law (h : IsNet M q g F α) (hr : Reach F α) (h₁ : pair (fun _ => 1) α = 1)
    (hq : q 0 = 1) (hx : ∀ u, α u ≠ 0 → u.1 = fun _ => (x : ℤ)) (hx₀ : 0 < x) (hxM : x < M)
    (hg : 0 ≤ g) (hb : CostLe F b) :
    ∃ Q, IsPriceLaw M x Q ∧ (∀ i, HasMeanCount M (q i) (count i F) Q) ∧
      Integrable (fun ω => (settleTime M ω : ℝ)) Q ∧ CapsEveryRule M g Q b := by
  let W := h.walk hr h₁ hq hx
  have mv (i j : nodes F α) (hp : 0 < W.P i j) : F (i.1,j.1) ≠ 0 := by
    intro hz
    change 0 < F (i.1,j.1) / out F i.1 at hp
    simp [hz] at hp
  have total (K : Node L × Node L → ℝ) :
      ∑ i, W.v i * ∑ j, W.P i j * K (i.1,j.1) = pair K F := by
    rw [← sum_pair F α K]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← mul_assoc]
    congr 1
    exact h.flow i j
  refine ⟨W.Q,W.law_ok,fun i => ?_,W.finite_time,?_⟩
  · have ht : W.Tracks (q i) (fun u => u.1.1 i) := by
      refine ⟨fun u hu => by rw [hx u.1 (ne_of_gt hu)],fun u v hp => ?_⟩
      have hm := h.move _ (mv u v hp)
      change v.1.1 i = if (q i : ℤ) ∣ v.1.1 0 then v.1.1 0 else u.1.1 i
      rcases hm.2 with hm | hm <;> rw [show v.1.1 = _ from hm] <;> simp [nextReferences,hq]
    have he := ht.mean
    rw [show ∑ u, W.v u * W.changeReward (fun u => u.1.1 i) u = count i F by
      rw [count,← total]
      simp only [Walk.changeReward,ne_comm]] at he
    exact he
  · have hs : W.Shadow g (fun u => u.1.2) := by
      constructor
      · intro u
        obtain ⟨u,hm⟩ := u
        rcases mem_union.mp hm with hm | hm
        · rcases mem_union.mp hm with hm | hm
          · obtain ⟨e,he,rfl⟩ := mem_image.mp hm
            exact (h.good e (Finsupp.mem_support_iff.mp he)).1.1
          · obtain ⟨e,he,rfl⟩ := mem_image.mp hm
            exact (h.good e (Finsupp.mem_support_iff.mp he)).2.1
        · exact (h.init u (Finsupp.mem_support_iff.mp hm)).2.1
      · intro u hu
        have hn : ¬ Inside M u.1 := by
          intro hn
          change 0 < (if Inside M u.1 then (0 : ℝ) else 1) at hu
          simp [hn] at hu
        obtain ⟨u,hm⟩ := u
        rcases mem_union.mp hm with hm | hm
        · rcases mem_union.mp hm with hm | hm
          · obtain ⟨e,he,rfl⟩ := mem_image.mp hm
            exact (h.good e (Finsupp.mem_support_iff.mp he)).1.2 hn
          · obtain ⟨e,he,rfl⟩ := mem_image.mp hm
            exact (h.good e (Finsupp.mem_support_iff.mp he)).2.2 hn
        · exact (h.init u (Finsupp.mem_support_iff.mp hm)).2.2 hn
    have hc := hs.cap hx₀ hxM hg
    intro H hH
    refine (hc H hH).trans (EReal.coe_le_coe_iff.mpr ?_)
    let σ : Node L → ℝ := fun u => if hu : u ∈ nodes F α then
      SignType.sign (W.drift (fun u => u.1.2) ⟨u,hu⟩) else 0
    have hσ (u) : |σ u| ≤ 1 := by
      unfold σ
      split
      · rcases lt_trichotomy (W.drift (fun u => u.1.2) ⟨u,by assumption⟩) 0 with h | h | h <;> simp [h]
      · simp
    refine le_trans (le_of_eq ?_) (hb σ hσ)
    rw [← total]
    apply sum_congr rfl
    intro i _
    congr 1
    have : σ i.1 = SignType.sign (W.drift (fun u => u.1.2) i) := by
      unfold σ
      rw [dite_eq_left i.2]
    simp only [this,mul_left_comm (W.P i _)]
    rw [← mul_sum]
    exact (sign_mul_self _).symm

end
end Net

end CoarseMoveCountTradeableVolatilitySynthesis
