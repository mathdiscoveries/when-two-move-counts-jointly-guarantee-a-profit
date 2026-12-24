/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Ray

/-!
# When an extra count helps

Dropping the finest count gives a value on the coarser grid. An optimal flow there is refined to the
finer grid at the same cost, so one finest mean leaves the value unchanged. The means that do so form
a closed convex set, which is an interval.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

open Net IsGrid
open scoped Classical

variable {L N x : ℕ} {d : Fin (L+2) → ℕ} {m : Fin (L+1) → ℝ} {c v : ℝ}

/-- The market of the corollary before the finest count is added. -/
theorem IsGrid.tail (hd : IsGrid N x d) : IsGrid N x (fun j : Fin (L+1) => d j.succ) :=
  ⟨hd.start_pos,hd.start_lt,hd.pos _,fun _ _ h => hd.strictMono (Fin.succ_lt_succ_iff.mpr h),
    fun i => hd.dvd_succ i.succ,hd.dvd_start,hd.dvd_end,hd.three_le⟩

theorem cons_first (m₁ : ℝ) :
    gap N x d (Fin.cons m₁ m : Fin (L+2) → ℝ) 0 = m₁ - (d 1 : ℝ) / d 0 * m 0 := by
  unfold gap
  rw [dite_eq_left (show (0 : Fin (L+2)).val < L+1 from Nat.succ_pos L)]
  rfl

theorem cons_later (m₁ : ℝ) (i : Fin (L+1)) : gap N x d (Fin.cons m₁ m : Fin (L+2) → ℝ) i.succ =
    gap N x (fun j : Fin (L+1) => d j.succ) m i := by
  unfold gap
  by_cases h : i.val < L
  · rw [dite_eq_left h,dite_eq_left (show i.succ.val < L+1 from Nat.succ_lt_succ h)]
    rfl
  · rw [dite_eq_right h,
      dite_eq_right (show ¬ i.succ.val < L+1 from fun h' => h (Nat.lt_of_succ_lt_succ h'))]
    rfl

/-- Translates the feasibility condition of the corollary into a lower bound for the added mean. -/
theorem cons_feasible (hm : ∀ i, 0 ≤ gap N x (fun j : Fin (L+1) => d j.succ) m i) (m₁ : ℝ) :
    (∀ i, 0 ≤ gap N x d (Fin.cons m₁ m : Fin (L+2) → ℝ) i) ↔ (d 1 : ℝ) / d 0 * m 0 ≤ m₁ := by
  rw [Fin.forall_fin_succ,cons_first,sub_nonneg]
  exact ⟨fun h => h.1,fun h => ⟨h,fun i => (cons_later m₁ i).symm ▸ hm i⟩⟩

namespace Net

theorem refine_valid {M p : ℕ} {q : Fin (L+1) → ℕ} {g : ℝ} {F : Arcs L} {α : Node L →₀ ℝ}
    (h : IsNet M q g F α) (hp : 0 < p) (hq : q 0 = 1) (hv : ∀ e, F e ≠ 0 → Valid q e.1.1) :
    ∀ e, Net.refine p F e ≠ 0 → Valid (fine p q) e.1.1 := by
  intro a ha
  obtain ⟨e,he,ha⟩ := refine_ne ha
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have h₀ : Valid (fine p q) (lift p e.1).1 := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [lift,fine]
    · obtain ⟨h₁,h₂⟩ := hv e he j
      simp only [lift,fine,Fin.cons_succ,Fin.cons_zero]
      push_cast
      rw [← mul_sub,abs_mul,abs_of_pos hp']
      exact ⟨mul_dvd_mul_left _ h₁,mul_lt_mul_of_pos_left h₂ hp'⟩
  have hall : ∀ i ≤ p, Valid (fine p q) (corr p e i).1 := by
    intro i hi
    induction i with
    | zero => rwa [corr_zero hp]
    | succ i ih =>
      exact (ih (by omega)).move rfl (corr_step hp hq (fun j => (hv e he j).1)
        (fun j => (hv e he j).2) (h.move e he) hi).1
  rcases block_ne ha with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · exact hall i hi.le
  · exact hall _ hi.le

end Net

/-- The refinement step of Section 6. It puts one explicit mean into the interval of the corollary.
-/
theorem refined_value (hd : IsGrid N x d) (hc : 0 ≤ c)
    (hm : ∀ i, 0 ≤ gap N x (fun j : Fin (L+1) => d j.succ) m i)
    (hv : guaranteedValue N c (lawsWithMeans N x (fun j : Fin (L+1) => d j.succ) m) = (v : EReal))
    {ε : ℝ} (hε : 0 < ε) :
    Attain N x d c (Fin.cons (((d 1 : ℝ) / d 0)^2 * m 0) m : Fin (L+2) → ℝ) (v+ε) := by
  obtain ⟨F,A,b,h₁,h₂,h₃,h₄,_,h₆,h₇,hv'⟩ := optimal_net hd.tail hc hm
  rw [hv,EReal.coe_eq_coe_iff] at hv'
  let p := scales d 1
  have hp : 0 < p := hd.normal.pos 1
  have hpd : d 0 * p = d 1 := hd.scale_mul 1
  have h₀ := hd.scale_pos
  have hdiv (r : ℕ) (hr : d 1 ∣ r) : p * (r / d 1) = r / d 0 := by
    obtain ⟨k,rfl⟩ := hr
    rw [Nat.mul_div_cancel_left _ (hd.pos 1),← hpd,mul_assoc,Nat.mul_div_cancel_left _ h₀]
  have hq : scales (fun j : Fin (L+1) => d j.succ) 0 = 1 := hd.tail.scales_zero
  have e₁ : p * (N / d 1) = N / d 0 := hdiv _ (hd.divides_end 1)
  have e₂ : fine p (scales fun j : Fin (L+1) => d j.succ) = scales d := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact (hd.scales_zero).symm
    · exact hdiv _ (hd.divides (Fin.succ_le_succ_iff.mpr (Fin.zero_le j)))
  have hD : (d 0 : ℝ) ≠ 0 := by exact_mod_cast h₀.ne'
  have hP : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hpd' : (d 1 : ℝ) = d 0 * p := by exact_mod_cast hpd.symm
  have e₃ : (p : ℝ) * (c / d 1) = c / d 0 := by rw [hpd']; field_simp
  have h := h₁.refine hp hq h₄
  have hV := refine_valid h₁ hp hq h₄
  have hm₀ := steps_refine (p := p) h₁ hq
  change IsNet (p * (N / d 1)) _ (p * (c / d 1)) _ _ at h
  rw [e₁,e₂,e₃] at h
  rw [e₂] at hV
  have := net_attain hd hc h (fun a ha => by
    obtain ⟨u,hu,rfl⟩ := refineInit_ne ha
    funext j
    have := hdiv _ (hd.divides_start 1)
    refine Fin.cases ?_ (fun j => ?_) j <;>
      simp only [lift,Fin.cons_zero,Fin.cons_succ,h₂ u hu] <;> exact_mod_cast this)
    (refine_mass.trans h₃) hV (h₆.refine hp) hε
  convert this using 1
  · funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [hm₀,h₇,Fin.cons_zero,hpd',mul_div_cancel_left₀ _ hD]
    · rw [count_refine hp,h₇,Fin.cons_succ]
  · rw [hv']
    change (d 1 : ℝ) * b + ε = _
    rw [hpd',mul_assoc]

/-- Identifies the interval of the corollary with a set of means on which the values can be
compared. -/
theorem mem_relaxed (hd : IsGrid N x d) (hc : 0 ≤ c) (m₁ : ℝ) :
    m₁ ∈ relaxedTotals (N / d 0) (x / d 0) (fun i => d i / d 0) (c / d 0) m (v / d 0) ↔
      (∀ i, 0 ≤ gap N x d (Fin.cons m₁ m : Fin (L+2) → ℝ) i) ∧
        guaranteedValue N c (lawsWithMeans N x d (Fin.cons m₁ m : Fin (L+2) → ℝ)) ≤ (v : EReal) := by
  have hD : (0 : ℝ) < d 0 := by exact_mod_cast hd.scale_pos
  have ht (f : Node (L+1) × Node (L+1) → ℝ) :
      ∑ e ∈ edges (N / d 0) (x / d 0) (scales d) (c / d 0), f e =
        flowCount (N / d 0) (x / d 0) (scales d) (c / d 0) f 0 := by
    rw [flowCount,filter_true_of_mem]
    intro e he
    have := (move_price (e := e) hd.scales_zero (edge_mem he).2.2).1
    omega
  constructor
  · rintro ⟨f,α,hf,hcount,hcost,hτ⟩
    have he : (fun i => flowCount (N / d 0) (x / d 0) (scales d) (c / d 0) f i) =
        (Fin.cons m₁ m : Fin (L+2) → ℝ) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact (ht f).symm.trans hτ
      · exact hcount i
    have h (ε : ℝ) (hε : 0 < ε) := flow_attain hd hc hf hε
    rw [he] at h
    refine ⟨(h 1 one_pos).gaps hd,?_⟩
    obtain ⟨r,hr⟩ := Game.value_finite hd hc ((h 1 one_pos).gaps hd)
    rw [hr,EReal.coe_le_coe_iff]
    apply le_of_forall_pos_le_add
    intro ε hε
    have h₁ := (h ε hε).value_le
    rw [hr,EReal.coe_le_coe_iff] at h₁
    rw [le_div_iff₀ hD] at hcost
    change flowCost (N / d 0) (x / d 0) (scales d) (c / d 0) f * d 0 ≤ v at hcost
    linarith
  · rintro ⟨hf,hv⟩
    obtain ⟨w,⟨⟨f,α,hflow,hcount,rfl⟩,_⟩,hw⟩ := value_eq_linear_program hd hc hf
    rw [hw,EReal.coe_le_coe_iff] at hv
    refine ⟨f,α,hflow,fun i => (hcount i.succ).trans (by simp),?_,?_⟩
    · rw [le_div_iff₀ hD]
      linarith
    · exact (ht f).trans ((hcount 0).trans (by simp))

/-- Fix at least two scales and means `m` that are feasible for all scales but the finest. Let `v₀` be
the value for those scales alone, and let `lo` and `hi` be the minimum and the supremum of the total
flow in the full program when the count at the finest scale is free and the objective is at most
`v₀ / d 0`. Then `v₀ / d 0 = v₀ / h` is that bound in units of the finest scale `h = d 0`. For every
feasible mean `m₁` at the finest scale, knowing it strictly raises the value if and only if `m₁` is
outside `[lo, hi]`. Moreover `p m₂ ≤ lo ≤ p² m₂ ≤ hi` with `p = d 1 / d 0` and `m₂ = m 0`, and `hi = ∞`
if and only if `2 c ≥ h`. -/
theorem extra_count_improves_iff {L N x : ℕ} {d : Fin (L + 2) → ℕ} (hd : IsGrid N x d) {c : ℝ}
    (hc : 0 ≤ c) {m : Fin (L + 1) → ℝ}
    (hm : ∀ i, 0 ≤ gap N x (fun j : Fin (L + 1) => d j.succ) m i) :
    ∃ v₀ lo : ℝ, ∃ hi : EReal,
      guaranteedValue N c (lawsWithMeans N x (fun j : Fin (L + 1) => d j.succ) m) = (v₀ : EReal) ∧
      IsLeast (relaxedTotals (N / d 0) (x / d 0) (fun i => d i / d 0) (c / d 0) m (v₀ / d 0)) lo ∧
      IsLUB ((fun τ : ℝ => (τ : EReal)) ''
        relaxedTotals (N / d 0) (x / d 0) (fun i => d i / d 0) (c / d 0) m (v₀ / d 0)) hi ∧
      (∀ m₁ : ℝ, (∀ i, 0 ≤ gap N x d (Fin.cons m₁ m : Fin (L + 2) → ℝ) i) →
        ((v₀ : EReal) <
            guaranteedValue N c (lawsWithMeans N x d (Fin.cons m₁ m : Fin (L + 2) → ℝ)) ↔
          ¬ (lo ≤ m₁ ∧ (m₁ : EReal) ≤ hi))) ∧
      (d 1 : ℝ) / d 0 * m 0 ≤ lo ∧ lo ≤ ((d 1 : ℝ) / d 0) ^ 2 * m 0 ∧
      ((((d 1 : ℝ) / d 0) ^ 2 * m 0 : ℝ) : EReal) ≤ hi ∧
      (hi = ⊤ ↔ (d 0 : ℝ) ≤ 2 * c) := by
  obtain ⟨v₀,hv₀⟩ := Game.value_finite hd.tail hc hm
  let S := relaxedTotals (N / d 0) (x / d 0) (fun i => d i / d 0) (c / d 0) m (v₀ / d 0)
  have hS (m₁) : m₁ ∈ S ↔ (d 1 : ℝ) / d 0 * m 0 ≤ m₁ ∧
      guaranteedValue N c (lawsWithMeans N x d (Fin.cons m₁ m : Fin (L+2) → ℝ)) ≤ (v₀ : EReal) := by
    rw [← cons_feasible hm]
    exact mem_relaxed hd hc m₁
  let r := ((d 1 : ℝ) / d 0) ^ 2 * m 0
  have hrf (ε : ℝ) (hε : 0 < ε) := refined_value hd hc hm hv₀ hε
  have hr : r ∈ S := by
    rw [hS,← cons_feasible hm]
    have hf := (hrf 1 one_pos).gaps hd
    refine ⟨hf,?_⟩
    obtain ⟨w,hw⟩ := Game.value_finite hd hc hf
    rw [hw,EReal.coe_le_coe_iff]
    apply le_of_forall_pos_le_add
    intro ε hε
    have := (hrf ε hε).value_le
    rwa [hw,EReal.coe_le_coe_iff] at this
  obtain ⟨A,hA,hval⟩ := value_max_affine hd hc

  have hSφ : S = {m₁ | (d 1 : ℝ) / d 0 * m 0 ≤ m₁} ∩ {m₁ | ∀ a ∈ A,
      a.1 0 * m₁ + ∑ i, a.1 i.succ * m i + a.2 ≤ v₀} := by
    ext m₁
    rw [hS]
    refine and_congr_right fun h => ?_
    rw [hval _ ((cons_feasible hm m₁).mpr h),EReal.coe_le_coe_iff,sup'_le_iff]
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    rfl
  have hclosed : IsClosed S := by
    rw [hSφ]
    refine isClosed_Ici.inter ?_
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun a _ => isClosed_le (by fun_prop) continuous_const
  have hconv : S.OrdConnected := by
    rw [hSφ]
    refine ⟨fun a ha b hb t ht => ⟨ha.1.trans ht.1,fun i hi => ?_⟩⟩
    have h₁ := ha.2 i hi
    have h₂ := hb.2 i hi
    rcases le_total 0 (i.1 0) with h | h
    · linarith [mul_le_mul_of_nonneg_left ht.2 h]
    · linarith [mul_le_mul_of_nonpos_left ht.1 h]
  have hbdd : BddBelow S := ⟨_,fun a ha => ((hS a).mp ha).1⟩
  let lo := sInf S
  have hlo : lo ∈ S := hclosed.csInf_mem ⟨r,hr⟩ hbdd
  have hloS : ∀ s ∈ S, lo ≤ s := fun s hs => csInf_le hbdd hs
  let hi := sSup ((fun τ : ℝ => (τ : EReal)) '' S)
  have hhi : IsLUB ((fun τ : ℝ => (τ : EReal)) '' S) hi := isLUB_sSup _
  refine ⟨v₀,lo,hi,hv₀,⟨hlo,hloS⟩,hhi,fun m₁ hf => ?_,((hS lo).mp hlo).1,hloS r hr,
    hhi.1 ⟨r,hr,rfl⟩,?_⟩
  · have h₀ : (v₀ : EReal) < guaranteedValue N c (lawsWithMeans N x d (Fin.cons m₁ m : Fin (L+2) → ℝ)) ↔
        m₁ ∉ S := by
      rw [hS,← cons_feasible hm,not_and,not_le]
      exact ⟨fun h _ => h,fun h => h hf⟩
    rw [h₀,not_iff_not]
    refine ⟨fun h => ⟨hloS _ h,hhi.1 ⟨_,h,rfl⟩⟩,fun ⟨h₁,h₂⟩ => ?_⟩
    rcases h₂.eq_or_lt with h₂ | h₂
    · refine (show IsLUB S m₁ from ⟨fun s hs => ?_,fun b hb => ?_⟩).mem_of_isClosed ⟨r,hr⟩ hclosed
      · have := hhi.1 ⟨s,hs,rfl⟩
        rw [← h₂] at this
        exact EReal.coe_le_coe_iff.mp this
      · rw [← EReal.coe_le_coe_iff,h₂]
        refine hhi.2 ?_
        rintro _ ⟨s,hs,rfl⟩
        exact EReal.coe_le_coe_iff.mpr (hb hs)
    · obtain ⟨_,⟨s,hs,rfl⟩,h₃⟩ := (lt_isLUB_iff hhi).mp h₂
      exact hconv.out hlo hs ⟨h₁,(EReal.coe_lt_coe_iff.mp h₃).le⟩
  · constructor
    · intro htop
      by_contra! hcd
      obtain ⟨κ,K,hκ,hg⟩ := value_growth hd hc 0 hcd
      have : hi ≤ (((v₀ + K)/κ : ℝ) : EReal) := by
        refine hhi.2 ?_
        rintro _ ⟨s,hs,rfl⟩
        obtain ⟨h₁,h₂⟩ := (hS s).mp hs
        have h₃ := (hg _ ((cons_feasible hm s).mpr h₁)).trans h₂
        rw [EReal.coe_le_coe_iff,Fin.cons_zero] at h₃
        rw [EReal.coe_le_coe_iff,le_div_iff₀ hκ]
        linarith
      rw [htop] at this
      exact absurd (top_le_iff.mp this) (EReal.coe_ne_top _)
    · intro hcd
      rw [EReal.eq_top_iff_forall_lt]
      intro b
      let t := max 0 (b + 1 - r)
      have ht : 0 ≤ t := le_max_left _ _
      have hmem : r + t ∈ S := by
        obtain ⟨h₁,h₂⟩ := (hS r).mp hr
        rw [hS]
        refine ⟨by linarith,?_⟩
        have he (t : ℝ) : (Fin.cons r m : Fin (L+2) → ℝ) + t • (Fin.cons 1 0 : Fin (L+2) → ℝ) =
            (Fin.cons (r+t) m : Fin (L+2) → ℝ) := by
          funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
        have he₁ : (Fin.cons r m : Fin (L+2) → ℝ) + (Fin.cons 1 0 : Fin (L+2) → ℝ) =
            (Fin.cons (r+1) m : Fin (L+2) → ℝ) := by rw [← he 1,one_smul]
        have hray := ((value_along_gap_ray hd hc (m := (Fin.cons r m : Fin (L+2) → ℝ))
          (w := (Fin.cons 1 0 : Fin (L+2) → ℝ)) ((cons_feasible hm r).mpr h₁) ?_).2.1 ?_).1
            0 t le_rfl ht
        · simp only [he,add_zero] at hray
          exact hray.trans h₂
        · intro i
          rw [he₁]
          refine Fin.cases ?_ (fun i => ?_) i
          · rw [cons_first,cons_first]; linarith
          · rw [cons_later,cons_later]
        · intro i
          rw [he₁]
          refine Fin.cases ?_ (fun i => ?_) i
          · exact fun h => absurd hcd (not_le.mpr h)
          · exact fun _ => by rw [cons_later,cons_later]
      refine lt_of_lt_of_le ?_ (hhi.1 ⟨_,hmem,rfl⟩)
      rw [EReal.coe_lt_coe_iff]
      have : b + 1 - r ≤ t := le_max_right _ _
      linarith

end CoarseMoveCountTradeableVolatilitySynthesis
