/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Circulation
public import CoarseMoveCountTradeableVolatilitySynthesis.ProgramNet
public import CoarseMoveCountTradeableVolatilitySynthesis.Program

/-!
# The value of the finite program

The reachable part of a feasible flow gives a price law. Every other part is a circulation, and
adding it changes the attained bound by at most its cost. So the objective of every feasible point
bounds the value, which together with the trading rule of the program proves formula (1).
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

open Net IsGrid
open scoped Classical

variable {L N x : ℕ} {d : Fin (L+1) → ℕ} {m : Fin (L+1) → ℝ} {c : ℝ}
  {f : Node L × Node L → ℝ} {α : Node L → ℝ}

/-- Splits the net into its reachable part, which gives a law, and circulations, which are attached
to it. -/
theorem net_attain {F : Arcs L} {A : Node L →₀ ℝ} {b : ℝ} (hd : IsGrid N x d) (hc : 0 ≤ c)
    (hF : IsNet (N / d 0) (scales d) (c / d 0) F A)
    (hs : ∀ u, A u ≠ 0 → u.1 = fun _ => ((x / d 0 : ℕ) : ℤ)) (h₀ : pair (fun _ => 1) A = 1)
    (hV : ∀ e, F e ≠ 0 → Valid (scales d) e.1.1) (hb : CostLe F b) {ε : ℝ} (hε : 0 < ε) :
    Attain N x d c (fun i => count i F) (d 0 * b + ε) := by
  let C : Node L → Prop := fun v => ∃ u, A u ≠ 0 ∧ Relation.ReflTransGen (Arc F) u v
  have hα : ∀ u, A u ≠ 0 → C u := fun u hu => ⟨u,hu,.refl⟩
  have hC : ∀ e, F e ≠ 0 → C e.1 → C e.2 := fun e he ⟨u,hu,hr⟩ => ⟨u,hu,hr.tail he⟩
  have hiff : ∀ e, F e ≠ 0 → (C e.1 ↔ C e.2) := fun e he =>
    ⟨hC e he,fun h' => by_contra fun hn => (hF.closed hα hC e he hn).1 h'⟩
  have h₁ := hF.filter C hiff
  have h₂ := hF.filter (fun u => ¬ C u) (fun e he => not_congr (hiff e he))
  have hA : A.filter C = A := Finsupp.filter_eq_self_iff _ _ |>.mpr hα
  have hA' : A.filter (fun u => ¬ C u) = 0 :=
    Finsupp.filter_eq_zero_iff _ _ |>.mpr fun u hu => by_contra fun hn => hu (hα u hn)
  rw [hA] at h₁
  rw [hA'] at h₂
  obtain ⟨b₁,b₂,hb₁,hb₂,hle⟩ := hb.split C
  have hr : Reach (F.filter fun e => C e.1) A := by
    intro p hp hs e he
    obtain ⟨⟨u,hu,hr⟩,_⟩ := filter_ne he
    have aux : ∀ v, Relation.ReflTransGen (Arc F) u v → C v ∧ p v := by
      intro v hv
      induction hv with
      | refl => exact ⟨hα u hu,hp u hu⟩
      | tail _ hab ih =>
        exact ⟨hC _ hab ih.1,hs (_,_) (ne_filter (C := fun e => C e.1) ih.1 hab) ih.2⟩
    exact (aux _ hr).2
  have h₃ := Net.attain hd hc h₁ hs h₀ hr hb₁
  have h₄ := attach hd hc h₃ h₂ (fun e he => hV e (filter_ne he).2) hb₂ hε
  have he (i) : count i F = count i (F.filter fun e => C e.1) +
      count i (F.filter fun e => ¬ C e.1) := by
    rw [← map_add,filter_split (fun e => C e.1) F]
  rw [funext he]
  refine h₄.mono ?_
  have : (d 0 : ℝ) * (b₁+b₂) ≤ d 0 * b :=
    mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
  linarith

theorem flow_attain (hd : IsGrid N x d) (hc : 0 ≤ c)
    (h : IsFlow (N / d 0) (x / d 0) (scales d) (c / d 0) f α) {ε : ℝ} (hε : 0 < ε) :
    Attain N x d c (fun i => flowCount (N / d 0) (x / d 0) (scales d) (c / d 0) f i)
      (d 0 * flowCost (N / d 0) (x / d 0) (scales d) (c / d 0) f + ε) := by
  have hn := hd.normal
  have := net_attain hd hc
    (flow_net (div_nonneg hc (Nat.cast_nonneg _)) hn.start_pos hn.start_lt h)
    (fun u hu => flow_starts h hu) (flow_mass h)
    (fun e he => copy_valid hd.scales_zero hn.pos (fun i => hn.divides_start i)
      (edge_mem (cut_ne he).1).1) flow_cost hε
  simpa only [flow_count] using this

theorem reachable_attain (hd : IsGrid N x d) (hc : 0 ≤ c)
    (h : IsFlow (N / d 0) (x / d 0) (scales d) (c / d 0) f α)
    (hr : IsReachableFlow (N / d 0) (x / d 0) (scales d) (c / d 0) f α) :
    Attain N x d c (fun i => flowCount (N / d 0) (x / d 0) (scales d) (c / d 0) f i)
      (d 0 * flowCost (N / d 0) (x / d 0) (scales d) (c / d 0) f) := by
  have hn := hd.normal
  have := Net.attain hd hc (flow_net (div_nonneg hc (Nat.cast_nonneg _)) hn.start_pos hn.start_lt h)
    (fun u hu => flow_starts h hu) (flow_mass h) (flow_reach h.1 hr) flow_cost
  simpa only [flow_count] using this

/-- Formula (1). For every cost `c ≥ 0` and all means with nonnegative gaps, the linear program in
units of the finest scale `d 0` has a minimum `w`, and the guaranteed value is `d 0 * w`. -/
theorem value_eq_linear_program {L N x : ℕ} {d : Fin (L + 1) → ℕ} (hd : IsGrid N x d) {c : ℝ}
    (hc : 0 ≤ c) {m : Fin (L + 1) → ℝ} (hm : ∀ i, 0 ≤ gap N x d m i) :
    ∃ w : ℝ,
      IsLeast (programCosts (N / d 0) (x / d 0) (fun i => d i / d 0) (c / d 0) m) w ∧
      guaranteedValue N c (lawsWithMeans N x d m) = ((d 0 * w : ℝ) : EReal) := by
  obtain ⟨w,hw,hle⟩ := program_le_value hd hc hm
  refine ⟨w,hw,le_antisymm ?_ hle⟩
  obtain ⟨f,α,hf,hcount,rfl⟩ := hw.1
  obtain ⟨v,hv⟩ := Game.value_finite hd hc hm
  rw [hv,EReal.coe_le_coe_iff]
  apply le_of_forall_pos_le_add
  intro ε hε
  have := (flow_attain hd hc hf hε).value_le
  rw [show (fun i => flowCount (N / d 0) (x / d 0) (scales d) (c / d 0) f i) = m from
    funext hcount,hv,EReal.coe_le_coe_iff] at this
  exact this

/-- Needed for the growth bound, which holds a position linear in a coarse reference. -/
theorem vertex_inside {M y : ℕ} {q : Fin (L+1) → ℕ} (hq : q 0 = 1)
    {v : Fin (L+1) → ℤ} (hv : v ∈ vertices M y q) (hi : 0 < v 0 ∧ v 0 < M) (i) :
    0 < v i ∧ v i < M := by
  have hr := (mem_filter.mp hv).2
  clear hv
  suffices ∀ i, v i = v 0 ∨ (0 < v i ∧ v i < M) by
    rcases this i with h | h
    · rwa [h]
    · exact h
  clear hi i
  · 
    induction hr with
    | refl => exact fun i => .inl rfl
    | tail _ hab ih =>
      intro i
      have hn (r : ℤ) (v : Fin (L+1) → ℤ) : nextReferences q v r i = r ∨
          nextReferences q v r i = v i := by
        unfold nextReferences; split <;> simp
      have h₀ (r : ℤ) (v : Fin (L+1) → ℤ) : nextReferences q v r 0 = r := by
        simp [nextReferences,hq]
      obtain ⟨hi,h | h⟩ := hab <;> rw [h,h₀]
      all_goals
        rcases hn _ _ with h' | h'
        · exact .inl h'
        · rw [h']
          rcases ih i with h | h
          · exact .inr (h ▸ hi)
          · exact .inr h

/-- Used in Sections 6 and 7 to test an optimal flow against explicit positions. -/
theorem optimal_net (hd : IsGrid N x d) (hc : 0 ≤ c) (hm : ∀ i, 0 ≤ gap N x d m i) :
    ∃ (F : Arcs L) (A : Node L →₀ ℝ) (b : ℝ), IsNet (N / d 0) (scales d) (c / d 0) F A ∧
      (∀ u, A u ≠ 0 → u.1 = fun _ => ((x / d 0 : ℕ) : ℤ)) ∧ pair (fun _ => 1) A = 1 ∧
      (∀ e, F e ≠ 0 → Valid (scales d) e.1.1) ∧
      (∀ e, F e ≠ 0 → ∀ i, 0 < e.1.1 i ∧ e.1.1 i < (N / d 0 : ℕ)) ∧ CostLe F b ∧
      (∀ i, count i F = m i) ∧
      guaranteedValue N c (lawsWithMeans N x d m) = ((d 0 * b : ℝ) : EReal) := by
  obtain ⟨w,hw,hv⟩ := value_eq_linear_program hd hc hm
  obtain ⟨f,α,hf,hcount,rfl⟩ := hw.1
  have hn := hd.normal
  refine ⟨_,_,_,flow_net (div_nonneg hc (Nat.cast_nonneg _)) hn.start_pos hn.start_lt hf,
    fun u hu => flow_starts hf hu,flow_mass hf,fun e he => ?_,fun e he i => ?_,flow_cost,
    fun i => (flow_count i).trans (hcount i),hv⟩
  · exact copy_valid hd.scales_zero hn.pos (fun i => hn.divides_start i)
      (edge_mem (cut_ne he).1).1
  · have := edge_mem (cut_ne he).1
    exact vertex_inside hd.scales_zero (copy_vertex this.1).1 this.2.2.1 i

/-- For a fixed grid and cost, the value is the maximum of finitely many affine functions of the means
on the whole feasible region. -/
theorem value_max_affine {L N x : ℕ} {d : Fin (L + 1) → ℕ} (hd : IsGrid N x d) {c : ℝ}
    (hc : 0 ≤ c) :
    ∃ (A : Finset ((Fin (L + 1) → ℝ) × ℝ)) (hA : A.Nonempty), ∀ m : Fin (L + 1) → ℝ,
      (∀ i, 0 ≤ gap N x d m i) →
        guaranteedValue N c (lawsWithMeans N x d m) =
          ((A.sup' hA fun a => ∑ i, a.1 i * m i + a.2 : ℝ) : EReal) := by
  obtain ⟨A,hA,h⟩ := program_min_affine (N / d 0) (x / d 0) (scales d) (c / d 0)
  let S := fun a : (Fin (L+1) → ℝ) × ℝ => ((fun i => (d 0 : ℝ) * a.1 i),(d 0 : ℝ) * a.2)
  refine ⟨A.image S,hA.image S,fun m hm => ?_⟩
  obtain ⟨w,hw,hv⟩ := value_eq_linear_program hd hc hm
  rw [hv,EReal.coe_eq_coe_iff,hw.unique (h m ⟨w,hw.1⟩),sup'_image]
  have hD : (0 : ℝ) ≤ d 0 := Nat.cast_nonneg _
  have he (a : (Fin (L+1) → ℝ) × ℝ) :
      ∑ i, (S a).1 i * m i + (S a).2 = d 0 * (∑ i, a.1 i * m i + a.2) := by
    unfold S
    rw [mul_add,mul_sum]
    simp only [mul_assoc]
  simp only [Function.comp_def,he]
  apply le_antisymm
  · obtain ⟨a,ha,hmax⟩ := exists_mem_eq_sup' hA fun a => ∑ i, a.1 i * m i + a.2
    rw [hmax]
    exact le_sup' (fun a : (Fin (L+1) → ℝ) × ℝ => (d 0 : ℝ) * (∑ i, a.1 i * m i + a.2)) ha
  · exact sup'_le _ _ fun a ha => mul_le_mul_of_nonneg_left
      (le_sup' (fun a : (Fin (L+1) → ℝ) × ℝ => ∑ i, a.1 i * m i + a.2) ha) hD

/-- An optimal rule that needs no seed. It trades only at time `0` and when the finest reference
changes, and its new position is a function `g` of the current references and the position held so far.
Its profit is integrable under every price law with the means `m`, and its expected profit is at least
the value under each of them. -/
theorem optimal_reference_rule {L N x : ℕ} {d : Fin (L + 1) → ℕ} (hd : IsGrid N x d) {c : ℝ}
    (hc : 0 ≤ c) {m : Fin (L + 1) → ℝ} (hm : ∀ i, 0 ≤ gap N x d m i) :
    ∃ (g : (Fin (L + 1) → ℤ) → ℝ → ℝ) (H : Rule), FollowsReferences d g H ∧
      ∀ Q ∈ lawsWithMeans N x d m,
        Integrable (fun a : ℝ × (ℕ → ℤ) => profit N c H a.1 a.2) (H.seedLaw.prod Q) ∧
        guaranteedValue N c (lawsWithMeans N x d m) ≤ expectedProfit N c H Q := by
  obtain ⟨w,hw,g,H,hH,h⟩ := program_guarantee hd hc hm
  obtain ⟨w',hw',hv⟩ := value_eq_linear_program hd hc hm
  rw [hv,hw'.unique hw]
  exact ⟨g,H,hH,h⟩

/-- Requiring integrable profits under every allowed law gives the same value. -/
theorem integrable_value_eq {L N x : ℕ} {d : Fin (L + 1) → ℕ} (hd : IsGrid N x d) {c : ℝ}
    (hc : 0 ≤ c) {m : Fin (L + 1) → ℝ} (hm : ∀ i, 0 ≤ gap N x d m i) :
    (⨆ (H : Rule) (_ : ∀ Q ∈ lawsWithMeans N x d m,
        Integrable (fun a : ℝ × (ℕ → ℤ) => profit N c H a.1 a.2) (H.seedLaw.prod Q)),
      ⨅ Q ∈ lawsWithMeans N x d m, expectedProfit N c H Q) =
      guaranteedValue N c (lawsWithMeans N x d m) := by
  apply le_antisymm
  · exact iSup_le fun H => iSup_le fun hH =>
      le_iSup_of_le H (le_iSup_of_le (fun Q hQ => extended_defined (hH Q hQ)) le_rfl)
  · obtain ⟨_,H,_,h⟩ := optimal_reference_rule hd hc hm
    exact le_iSup_of_le H (le_iSup_of_le (fun Q hQ => (h Q hQ).1)
      (le_iInf fun Q => le_iInf fun hQ => (h Q hQ).2))

end CoarseMoveCountTradeableVolatilitySynthesis
