/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Split
public import CoarseMoveCountTradeableVolatilitySynthesis.Size

/-!
# Feasible points of the program as nets

A flow of the program on the finite graph of copies is a net whose labels come from the price
list. Its counts and its objective are the count and cost functionals of the net.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

namespace Net
open scoped Classical
noncomputable section

variable {L M y : ℕ} {q : Fin (L+1) → ℕ} {g : ℝ}
  {f : Node L × Node L → ℝ} {α : Node L → ℝ}

/-- A function cut off outside a finite set. -/
def cut {A : Type} (s : Finset A) (f : A → ℝ) : A →₀ ℝ :=
  Finsupp.onFinset s (fun a => if a ∈ s then f a else 0) fun a ha => by
    by_contra hn
    exact ha (ite_eq_right hn)

theorem cut_apply {A : Type} (s : Finset A) (f : A → ℝ) (a) :
    cut s f a = if a ∈ s then f a else 0 := rfl

theorem cut_ne {A : Type} {s : Finset A} {f : A → ℝ} {a} (h : cut s f a ≠ 0) :
    a ∈ s ∧ f a ≠ 0 := by
  rw [cut_apply] at h
  by_cases ha : a ∈ s
  · exact ⟨ha,by simpa [ha] using h⟩
  · simp [ha] at h

theorem pair_cut {A : Type} (φ : A → ℝ) (s : Finset A) (f : A → ℝ) :
    pair φ (cut s f) = ∑ a ∈ s, f a * φ a := by
  rw [pair_on φ _ (s := s) (fun a ha => (cut_ne (Finsupp.mem_support_iff.mp ha)).1)]
  exact sum_congr rfl fun a ha => by rw [cut_apply,ite_eq_left ha]

theorem edge_mem {e : Node L × Node L} (he : e ∈ edges M y q g) :
    e.1 ∈ copies M y q g ∧ e.2 ∈ copies M y q g ∧ IsMove M q e.1.1 e.2.1 := by
  obtain ⟨h,hm⟩ := mem_filter.mp he
  exact ⟨(mem_product.mp h).1,(mem_product.mp h).2,hm⟩

theorem copy_vertex {u : Node L} (hu : u ∈ copies M y q g) :
    u.1 ∈ vertices M y q ∧ u.2 ∈ labels M g u.1 := by
  obtain ⟨v,hv,h⟩ := mem_biUnion.mp hu
  obtain ⟨s,hs,rfl⟩ := mem_image.mp h
  exact ⟨hv,hs⟩

theorem copy_good (hg : 0 ≤ g) {u : Node L} (hu : u ∈ copies M y q g) : Good M g u := by
  have hs := (copy_vertex hu).2
  unfold labels at hs
  unfold Good Inside
  split at hs
  next hi =>
    have := (mem_filter.mp hs).2
    exact ⟨abs_le.mpr ⟨by linarith [this.1],by linarith [this.2]⟩,fun hn => absurd hi hn⟩
  next =>
    rw [mem_singleton.mp hs,sub_self,abs_zero]
    exact ⟨hg,fun _ => rfl⟩

theorem copy_valid (hq : q 0 = 1) (hp : ∀ i, 0 < q i) (hy : ∀ i, q i ∣ y) {u : Node L}
    (hu : u ∈ copies M y q g) : Valid q u.1 := by
  intro i
  obtain ⟨h₁,h₂,h₃⟩ := vertex_near hq hp hy (copy_vertex hu).1 i
  exact ⟨h₁,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

theorem sum_starts (F ψ : Node L × Node L → ℝ) (k : Node L × Node L → Node L)
    (hk : ∀ e ∈ edges M y q g, k e ∈ copies M y q g) :
    ∑ e ∈ edges M y q g, F e * ψ e =
      ∑ u ∈ copies M y q g, ∑ e ∈ edges M y q g with k e = u, F e * ψ e :=
  (sum_fiberwise_of_maps_to hk _).symm

theorem flow_net (hg : 0 ≤ g) (hy : 0 < y) (hyM : y < M) (h : IsFlow M y q g f α) :
    IsNet M q g (cut (edges M y q g) f) (cut (copies M y q g) α) := by
  obtain ⟨hf,hα,ho,_,hb⟩ := h
  refine ⟨fun e => ?_,fun u => ?_,fun e he => (edge_mem (cut_ne he).1).2.2,fun e he => ?_,
    fun u hu => ?_,fun ψ hψ => ?_⟩
  · rw [cut_apply]; split; exacts [hf e (by assumption),le_rfl]
  · rw [cut_apply]; split; exacts [hα u (by assumption),le_rfl]
  · have := edge_mem (cut_ne he).1
    exact ⟨copy_good hg this.1,copy_good hg this.2.1⟩
  · obtain ⟨hu,hne⟩ := cut_ne hu
    refine ⟨?_,copy_good hg hu⟩
    have : u.1 = fun _ => (y : ℤ) := by
      by_contra hn
      exact hne (ho u hu hn)
    unfold Inside
    rw [this]
    change 0 < (y : ℤ) ∧ (y : ℤ) < M
    exact_mod_cast And.intro hy hyM
  · rw [pair_cut,pair_cut]
    simp only [mul_sub,sum_sub_distrib]
    rw [sum_starts f (fun e => ψ e.2) Prod.snd fun e he => (edge_mem he).2.1,
      sum_starts f (fun e => ψ e.1) Prod.fst fun e he => (edge_mem he).1,
      ← sum_sub_distrib,← sum_add_distrib]
    apply sum_eq_zero
    intro u hu
    have h₁ : ∑ e ∈ edges M y q g with e.2 = u, f e * ψ e.2 =
        (∑ e ∈ edges M y q g with e.2 = u, f e) * ψ u := by
      rw [sum_mul]
      exact sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]
    have h₂ : ∑ e ∈ edges M y q g with e.1 = u, f e * ψ e.1 =
        (∑ e ∈ edges M y q g with e.1 = u, f e) * ψ u := by
      rw [sum_mul]
      exact sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]
    rw [h₁,h₂]
    by_cases hi : Inside M u
    · rw [← hb u hu hi.1 hi.2]
      ring
    · rw [hψ u hi]
      ring

theorem flow_mass (h : IsFlow M y q g f α) : pair (fun _ => 1) (cut (copies M y q g) α) = 1 := by
  rw [pair_cut]
  simpa using h.2.2.2.1

theorem flow_starts (h : IsFlow M y q g f α) {u} (hu : cut (copies M y q g) α u ≠ 0) :
    u.1 = fun _ => (y : ℤ) := by
  obtain ⟨hu,hne⟩ := cut_ne hu
  by_contra hn
  exact hne (h.2.2.1 u hu hn)

theorem flow_count (i) : count i (cut (edges M y q g) f) = flowCount M y q g f i := by
  rw [count,pair_cut,flowCount,sum_filter]
  exact sum_congr rfl fun e _ => by split <;> simp

theorem flow_cost : CostLe (cut (edges M y q g) f) (flowCost M y q g f) := by
  intro σ hσ
  rw [pair_cut,sum_starts f _ Prod.fst fun e he => (edge_mem he).1,flowCost,sum_filter]
  apply sum_le_sum
  intro u _
  split
  · have : ∑ e ∈ edges M y q g with e.1 = u, f e * (σ e.1 * (e.2.2 - e.1.2)) =
        σ u * ∑ e ∈ edges M y q g with e.1 = u, (e.2.2 - e.1.2) * f e := by
      rw [mul_sum]
      exact sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]; ring
    rw [this]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hσ u)
  next hn =>
    refine (sum_eq_zero fun e he => ?_).le
    obtain ⟨hm,hu⟩ := mem_filter.mp he
    have hi := (edge_mem hm).2.2.1
    rw [hu] at hi
    exact (hn hi).elim

theorem flow_reach (hf : ∀ e ∈ edges M y q g, 0 ≤ f e)
    (h : IsReachableFlow M y q g f α) :
    Reach (cut (edges M y q g) f) (cut (copies M y q g) α) := by
  intro p hp hs e he
  obtain ⟨hm,hne⟩ := cut_ne he
  obtain ⟨u,hu,hu',hr⟩ := h e hm ((hf e hm).lt_of_ne' hne)
  have h₀ : p u := hp u (by rw [cut_apply,ite_eq_left hu]; exact hu'.ne')
  generalize e.1 = w at hr
  induction hr with
  | refl => exact h₀
  | tail _ hab ih => exact hs (_,_) (by rw [cut_apply,ite_eq_left hab.1]; exact hab.2.ne') ih

end
end Net

end CoarseMoveCountTradeableVolatilitySynthesis
