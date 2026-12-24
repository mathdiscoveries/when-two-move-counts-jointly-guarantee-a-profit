/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Bands
public import CoarseMoveCountTradeableVolatilitySynthesis.Spread
public import CoarseMoveCountTradeableVolatilitySynthesis.TreeSums
public import CoarseMoveCountTradeableVolatilitySynthesis.ProgramValue

/-!
# From one price law to a reachable flow

The shadow prices of a price law are moved to listed labels at every list of moves. Adding the
resulting masses over all lists with the same reference vector gives a flow of the program with
the means of the law, whose positive edges are all reached from the start, and whose objective is
at most the total absolute drift.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

open Net IsGrid
open scoped Classical

variable {L M y : ℕ} {q : Fin (L+1) → ℕ} {g : ℝ}

/-- Applied to the price list, in which both ends of every band occur. -/
theorem neighbours (A : Finset ℝ) {l h s : ℝ} (hl : l ∈ A) (hh : h ∈ A) (hls : l ≤ s) (hsh : s ≤ h) :
    ∃ a ∈ A, ∃ b ∈ A, l ≤ a ∧ a ≤ s ∧ s ≤ b ∧ b ≤ h ∧ ∀ t ∈ A, t ≤ a ∨ b ≤ t := by
  obtain ⟨a,ha,hmax⟩ := exists_max_image (A.filter (· ≤ s)) id ⟨l,mem_filter.mpr ⟨hl,hls⟩⟩
  obtain ⟨b,hb,hmin⟩ := exists_min_image (A.filter (s ≤ ·)) id ⟨h,mem_filter.mpr ⟨hh,hsh⟩⟩
  obtain ⟨ha,has⟩ := mem_filter.mp ha
  obtain ⟨hb,hsb⟩ := mem_filter.mp hb
  refine ⟨a,ha,b,hb,hmax l (mem_filter.mpr ⟨hl,hls⟩),has,hsb,hmin h (mem_filter.mpr ⟨hh,hsh⟩),?_⟩
  intro t ht
  rcases le_total t s with h | h
  · exact .inl (hmax t (mem_filter.mpr ⟨ht,h⟩))
  · exact .inr (hmin t (mem_filter.mpr ⟨ht,h⟩))

theorem next_vertex {v w : Fin (L+1) → ℤ} (hv : v ∈ vertices M y q) (hm : IsMove M q v w) :
    w ∈ vertices M y q := by
  refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_,(mem_filter.mp hv).2.tail hm⟩
  have hb := mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hv).1 i)
  have h₀ := hm.1
  apply mem_Icc.mpr
  rcases hm.2 with he | he <;> rw [he,nextReferences] <;> split <;> omega

/-- The masses, shadow prices and listed labels on the tree of move lists. -/
structure Tree (M y : ℕ) (q : Fin (L+1) → ℕ) (g : ℝ) (P S a b : List Bool → ℝ) : Prop where
  pos : ∀ σ, 0 ≤ P σ
  root : P [] = 1
  sum : Summable P
  balance : ∀ σ, (0 < after q y σ 0 ∧ after q y σ 0 < M) → P σ = P (true :: σ) + P (false :: σ)
  stop : ∀ σ, ¬ (0 < after q y σ 0 ∧ after q y σ 0 < M) → ∀ b, P (b :: σ) = 0
  left : ∀ σ, a σ ≤ S σ
  right : ∀ σ, S σ ≤ b σ
  left_mem : ∀ σ, a σ ∈ labels M g (after q y σ)
  right_mem : ∀ σ, b σ ∈ labels M g (after q y σ)
  gap : ∀ σ, (0 < after q y σ 0 ∧ after q y σ 0 < M) → ∀ t ∈ priceList M g, t ≤ a σ ∨ b σ ≤ t
  free : ∀ σ, (0 < after q y σ 0 ∧ after q y σ 0 < M) →
    (S σ = a σ ∨ S σ = b σ) ∨ treeDrift P S σ = 0

variable {P S a b : List Bool → ℝ}

/-- The mass of one list of moves on its two labels. -/
noncomputable def mass (q : Fin (L+1) → ℕ) (y : ℕ) (P S a b : List Bool → ℝ) (σ : List Bool) :
    Node L →₀ ℝ := share (after q y σ) (a σ) (b σ) (S σ) (P σ)

namespace Tree

theorem mass_nonneg (h : Tree M y q g P S a b) (σ u) : 0 ≤ mass q y P S a b σ u :=
  share_nonneg (h.left σ) (h.right σ) (h.pos σ) u

theorem mass_zero {σ} (hσ : P σ = 0) : mass q y P S a b σ = 0 := by
  simp [mass,share,hσ]

theorem mass_node {σ u} (hu : mass q y P S a b σ u ≠ 0) : P σ ≠ 0 ∧ u.1 = after q y σ ∧
    (u.2 = a σ ∨ u.2 = b σ) :=
  ⟨fun h => hu (by rw [mass_zero h]; rfl),share_ne hu⟩

theorem parent (h : Tree M y q g P S a b) {c σ} (hP : P (c :: σ) ≠ 0) :
    (0 < after q y σ 0 ∧ after q y σ 0 < M) ∧ P σ ≠ 0 := by
  have hi : 0 < after q y σ 0 ∧ after q y σ 0 < M := by
    by_contra hn
    exact hP (h.stop σ hn c)
  refine ⟨hi,fun h' => hP ?_⟩
  have := h.balance σ hi
  cases c <;> linarith [h.pos (true :: σ),h.pos (false :: σ)]

theorem vertex (h : Tree M y q g P S a b) (hy : y ≤ M) {σ} (hP : P σ ≠ 0) :
    after q y σ ∈ vertices M y q := by
  induction σ with
  | nil =>
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      mem_Icc.mpr ⟨Int.natCast_nonneg _,by change (y : ℤ) ≤ M; exact_mod_cast hy⟩,.refl⟩
  | cons c σ ih =>
    obtain ⟨hi,hP⟩ := h.parent hP
    exact next_vertex (ih hP) (move_jump hi c)

theorem mass_copy (h : Tree M y q g P S a b) (hy : y ≤ M) {σ u}
    (hu : mass q y P S a b σ u ≠ 0) : u ∈ copies M y q g := by
  obtain ⟨hP,hv,hs⟩ := mass_node hu
  have : u.2 ∈ labels M g (after q y σ) := by
    rcases hs with hs | hs <;> rw [hs]
    · exact h.left_mem σ
    · exact h.right_mem σ
  have hc := LP.copy_mem (g := g) (h.vertex hy hP) this
  rwa [← hv] at hc

theorem mass_vector (φ : (Fin (L+1) → ℤ) → ℝ) (σ) :
    pair (fun u => φ u.1) (mass q y P S a b σ) = P σ * φ (after q y σ) := by
  rw [mass,pair_share]
  ring

/-- Applies `spread` at one list of moves. The later mass sits on the labels of the two successors.
-/
theorem step (h : Tree M y q g P S a b) (hy : y ≤ M) (σ : List Bool) :
    ∃ J : Arcs L, (∀ e, 0 ≤ J e) ∧
      (∀ e, J e ≠ 0 → e ∈ edges M y q g ∧ mass q y P S a b σ e.1 ≠ 0) ∧
      (∀ ψ : Node L → ℝ, pair (fun e => ψ e.2) J = pair ψ (mass q y P S a b (true :: σ)) +
        pair ψ (mass q y P S a b (false :: σ))) ∧
      ((0 < after q y σ 0 ∧ after q y σ 0 < M) →
        (∀ ψ : Node L → ℝ, pair (fun e => ψ e.1) J = pair ψ (mass q y P S a b σ)) ∧
        CostLe J |treeDrift P S σ|) ∧
      (¬ (0 < after q y σ 0 ∧ after q y σ 0 < M) → J = 0) := by
  by_cases hi : 0 < after q y σ 0 ∧ after q y σ 0 < M
  · set η := mass q y P S a b (true :: σ) + mass q y P S a b (false :: σ) with hη
    have hpos (u) : 0 ≤ η u := add_nonneg (h.mass_nonneg _ _) (h.mass_nonneg _ _)
    have hne {u} (hu : η u ≠ 0) : ∃ c, mass q y P S a b (c :: σ) u ≠ 0 := by
      rcases add_ne hu with hu | hu
      · exact ⟨_,hu⟩
      · exact ⟨_,hu⟩
    have hm : pair Prod.snd η - P σ * S σ = treeDrift P S σ := by
      rw [hη,map_add,mass,mass,share_mean (h.left _) (h.right _),share_mean (h.left _) (h.right _)]
      rfl
    obtain ⟨J,hJ,h₁,h₂,h₃⟩ := spread (after q y σ) hpos (h.left σ) (h.right σ) (p := P σ)
      (by rw [hη,map_add,mass,mass,share_mass,share_mass,h.balance σ hi])
      (fun u hu => by
        obtain ⟨c,hu⟩ := hne hu
        have := copy_vertex (h.mass_copy hy hu)
        exact h.gap σ hi _ (LP.label_list this.1 this.2))
      ((h.free σ hi).imp id fun h' => by linarith)
    refine ⟨J,hJ,fun e he => ?_,fun ψ => by rw [h₂,hη,map_add],
      fun _ => ⟨h₁,by rwa [hm] at h₃⟩,fun hn => absurd hi hn⟩
    have e₁ : mass q y P S a b σ e.1 ≠ 0 := marginal_ne hJ h₁ he
    obtain ⟨c,e₂⟩ := hne (marginal_ne hJ h₂ he)
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h.mass_copy hy e₁,h.mass_copy hy e₂⟩,?_⟩,e₁⟩
    rw [(mass_node e₁).2.1,(mass_node e₂).2.1]
    exact move_jump hi c
  · refine ⟨0,fun _ => le_rfl,fun e he => absurd rfl he,fun ψ => ?_,fun h' => absurd h' hi,
      fun _ => rfl⟩
    rw [mass_zero (h.stop σ hi _),mass_zero (h.stop σ hi _)]
    simp

/-- The merging step of Section 5. The series over all lists of moves converge because the masses
are summable. -/
theorem flow (h : Tree M y q g P S a b) (hy : y < M) {C : ℝ}
    (hC : HasSum (fun σ => if 0 < after q y σ 0 ∧ after q y σ 0 < M then |treeDrift P S σ| else 0) C) :
    ∃ f α, IsFlow M y q g f α ∧ IsReachableFlow M y q g f α ∧ flowCost M y q g f ≤ C ∧
      ∀ i, HasSum (fun p : Bool × List Bool => P (p.1 :: p.2) *
        if after q y p.2 i ≠ after q y (p.1 :: p.2) i then 1 else 0) (flowCount M y q g f i) := by
  choose J hJ hE hin hout hoff using h.step hy.le
  let μ := mass q y P S a b
  let f := fun e => ∑' σ, J σ e
  have hsupp (σ) : (J σ).support ⊆ edges M y q g := fun e he =>
    (hE σ e (Finsupp.mem_support_iff.mp he)).1
  have hpair (φ : Node L × Node L → ℝ) (σ) : pair φ (J σ) = ∑ e ∈ edges M y q g, J σ e * φ e :=
    pair_on φ _ (hsupp σ)
  have hcons : Summable fun σ => P (true :: σ) + P (false :: σ) := by
    obtain ⟨s,hs⟩ := h.sum
    exact (hasSum_pairs (hasSum_list.mpr (show HasSum P ((s - P []) + P []) by simpa using hs))).summable
  have hle (σ e) : J σ e ≤ P (true :: σ) + P (false :: σ) := by
    by_cases he : J σ e = 0
    · rw [he]; exact add_nonneg (h.pos _) (h.pos _)
    have h₁ := hin σ fun _ => 1
    rw [mass_vector (fun _ => 1),mass_vector (fun _ => 1),mul_one,mul_one,hpair] at h₁
    rw [← h₁]
    simp only [mul_one]
    exact single_le_sum (f := fun e => J σ e) (fun e _ => hJ σ e) (hE σ e he).1
  have hsum (e) : HasSum (fun σ => J σ e) (f e) :=
    (Summable.of_nonneg_of_le (fun σ => hJ σ e) (fun σ => hle σ e) hcons).hasSum
  have key (φ : Node L × Node L → ℝ) :
      HasSum (fun σ => pair φ (J σ)) (∑ e ∈ edges M y q g, f e * φ e) := by
    simp only [hpair]
    exact hasSum_sum fun e _ => (hsum e).mul_right _
  have hpos {σ e} (he : J σ e ≠ 0) : 0 < f e :=
    (hsum e).summable.tsum_pos (fun σ => hJ σ e) σ ((hJ σ e).lt_of_ne' he)
  have hμ (σ u) : 0 ≤ μ σ u := h.mass_nonneg σ u
  have hpick (κ : Node L →₀ ℝ) (u : Node L) : pair (fun w => if w = u then (1 : ℝ) else 0) κ = κ u := by
    rw [pair_eq]
    simp only [mul_ite,mul_one,mul_zero,sum_ite_eq']
    split
    · rfl
    · rename_i hn; exact (Finsupp.notMem_support_iff.mp hn).symm
  have hμP (σ u) : μ σ u ≤ P σ := by
    by_cases hu : μ σ u = 0
    · rw [hu]; exact h.pos σ
    have h₁ : pair (fun _ => (1 : ℝ)) (μ σ) = P σ := by
      simpa using mass_vector (q := q) (y := y) (P := P) (S := S) (a := a) (b := b) (fun _ => 1) σ
    rw [← h₁,← hpick (μ σ) u]
    exact pair_mono (hμ σ) fun w _ => by split <;> norm_num
  have hflow : IsFlow M y q g f (μ []) := by
    refine ⟨fun e _ => tsum_nonneg fun σ => hJ σ e,fun u _ => hμ [] u,fun u _ hu => ?_,?_,?_⟩
    · by_contra hn
      exact hu (mass_node hn).2.1
    · have h₁ := mass_vector (q := q) (y := y) (P := P) (S := S) (a := a) (b := b) (fun _ => 1) []
      rw [pair_on _ _ (s := copies M y q g) fun u hu =>
        h.mass_copy hy.le (Finsupp.mem_support_iff.mp hu),h.root] at h₁
      simpa using h₁
    · intro u _ hu₀ hu₁
      have h₁ := key fun e => (if e.1 = u then 1 else 0) - if e.2 = u then 1 else 0
      have h₂ : HasSum (fun σ => μ σ u - (μ (true :: σ) u + μ (false :: σ) u)) (μ [] u) :=
        hasSum_root (F := fun σ => μ σ u)
          (Summable.of_nonneg_of_le (fun σ => hμ σ u) (fun σ => hμP σ u) h.sum)
      have h₃ : (fun σ => pair (fun e : Node L × Node L =>
          (if e.1 = u then (1 : ℝ) else 0) - if e.2 = u then 1 else 0) (J σ)) =
          fun σ => μ σ u - (μ (true :: σ) u + μ (false :: σ) u) := by
        funext σ
        rw [pair_sub,hin σ fun w => if w = u then 1 else 0,hpick,hpick]
        congr 1
        by_cases hi : 0 < after q y σ 0 ∧ after q y σ 0 < M
        · rw [(hout σ hi).1 fun w => if w = u then 1 else 0,hpick]
        · rw [hoff σ hi,map_zero]
          by_contra hn
          have := (mass_node (Ne.symm hn)).2.1
          exact hi (this ▸ ⟨hu₀,hu₁⟩)
      rw [h₃] at h₁
      rw [← h₁.unique h₂]
      simp only [mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,sum_filter]
  refine ⟨f,μ [],hflow,?_,?_,fun i => ?_⟩
  · have reach (σ) : ∀ u, μ σ u ≠ 0 → ∃ o ∈ copies M y q g, 0 < μ [] o ∧
        Relation.ReflTransGen (fun a b => (a,b) ∈ edges M y q g ∧ 0 < f (a,b)) o u := by
      induction σ with
      | nil => exact fun u hu => ⟨u,h.mass_copy hy.le hu,(hμ [] u).lt_of_ne' hu,.refl⟩
      | cons c σ ih =>
        intro u hu
        have h₁ := hin σ fun w => if w = u then 1 else 0
        rw [hpick,hpick] at h₁
        have h₂ : 0 < μ (true :: σ) u + μ (false :: σ) u := by
          have := (hμ _ _).lt_of_ne' hu
          cases c
          · exact add_pos_of_nonneg_of_pos (hμ _ _) this
          · exact add_pos_of_pos_of_nonneg this (hμ _ _)
        obtain ⟨e,he,rfl⟩ : ∃ e, J σ e ≠ 0 ∧ e.2 = u := by
          by_contra! hn
          have h₃ : pair (fun e : Node L × Node L => if e.2 = u then (1 : ℝ) else 0) (J σ) = 0 :=
            pair_eq_zero fun e he => ite_eq_right (hn e he)
          exact h₂.ne' (h₁.symm.trans h₃)
        obtain ⟨o,ho,hp,hr⟩ := ih _ (hE σ e he).2
        exact ⟨o,ho,hp,hr.tail ⟨(hE σ e he).1,hpos he⟩⟩
    intro e _ hf
    obtain ⟨σ,hσ⟩ : ∃ σ, J σ e ≠ 0 := by
      by_contra! hn
      exact hf.ne' (by simp [f,hn])
    exact reach σ _ (hE σ e hσ).2
  · let A := fun u => ∑ e ∈ edges M y q g with e.1 = u, (e.2.2 - e.1.2) * f e
    let ε := fun u => if Inside M u then ((SignType.sign (A u) : SignType) : ℝ) else 0
    have hε (u) : |ε u| ≤ 1 := by
      dsimp only [ε]
      split
      · rcases lt_trichotomy (A u) 0 with h | h | h <;> simp [h]
      · simp
    have h₁ := key fun e => ε e.1 * (e.2.2 - e.1.2)
    have h₂ : ∑ e ∈ edges M y q g, f e * (ε e.1 * (e.2.2 - e.1.2)) = flowCost M y q g f := by
      rw [sum_starts f _ Prod.fst fun e he => (edge_mem he).1,flowCost,sum_filter]
      apply sum_congr rfl
      intro u _
      have : ∑ e ∈ edges M y q g with e.1 = u, f e * (ε e.1 * (e.2.2 - e.1.2)) = ε u * A u := by
        rw [mul_sum]
        apply sum_congr rfl
        intro e he
        rw [(mem_filter.mp he).2]
        ring
      rw [this]
      by_cases hu : Inside M u
      · rw [ite_eq_left (show 0 < u.1 0 ∧ u.1 0 < (M : ℤ) from hu),show ε u = ((SignType.sign (A u) : SignType) : ℝ) from ite_eq_left hu]
        exact sign_mul_self (A u)
      · rw [ite_eq_right (show ¬ (0 < u.1 0 ∧ u.1 0 < (M : ℤ)) from hu),show ε u = 0 from ite_eq_right hu,zero_mul]
    rw [← h₂]
    refine hasSum_le (fun σ => ?_) h₁ hC
    split
    · rename_i hi; exact (hout σ hi).2 ε hε
    · rename_i hi; rw [hoff σ hi,map_zero]
  · have h₁ := key fun e => if e.1.1 i ≠ e.2.1 i then 1 else 0
    have h₂ : ∑ e ∈ edges M y q g, f e * (if e.1.1 i ≠ e.2.1 i then (1 : ℝ) else 0) =
        flowCount M y q g f i := by
      rw [flowCount,sum_filter]
      exact sum_congr rfl fun e _ => by split <;> simp
    rw [h₂] at h₁
    let F := fun p : Bool × List Bool => P (p.1 :: p.2) *
        if after q y p.2 i ≠ after q y (p.1 :: p.2) i then (1 : ℝ) else 0
    have hF : Summable F := by
      obtain ⟨s,hs⟩ := h.sum
      refine Summable.of_nonneg_of_le (fun p => mul_nonneg (h.pos _) (by split <;> norm_num))
        (fun p => mul_le_of_le_one_right (h.pos _) (by split <;> norm_num))
        (hasSum_list.mpr (show HasSum P ((s - P []) + P []) by simpa using hs)).summable
    have h₃ := hasSum_pairs hF.hasSum
    have h₄ : (fun σ => pair (fun e : Node L × Node L =>
        if e.1.1 i ≠ e.2.1 i then (1 : ℝ) else 0) (J σ)) = fun σ => F (true,σ) + F (false,σ) := by
      funext σ
      have : pair (fun e : Node L × Node L => if e.1.1 i ≠ e.2.1 i then (1 : ℝ) else 0) (J σ) =
          pair (fun e : Node L × Node L => if after q y σ i ≠ e.2.1 i then (1 : ℝ) else 0) (J σ) :=
        pair_congr fun e he => by rw [(mass_node (hE σ e he).2).2.1]
      rw [this,hin σ fun w => if after q y σ i ≠ w.1 i then 1 else 0,
        mass_vector (fun v => if after q y σ i ≠ v i then 1 else 0),
        mass_vector (fun v => if after q y σ i ≠ v i then 1 else 0)]
    rw [h₄] at h₁
    rw [h₁.unique h₃]
    exact hF.hasSum

end Tree

end CoarseMoveCountTradeableVolatilitySynthesis
