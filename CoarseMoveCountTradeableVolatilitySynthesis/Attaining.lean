/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Merge

/-!
# Price laws that attain the value

A price law that caps every rule by the value has shadow prices whose total absolute drift is at
most the value. The flow built from them is an optimizer reached from the start. Conversely such
an optimizer is realized by one price law with a finite expected settlement time.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset

open Net IsGrid
open scoped Classical

variable {L N x : ℕ} {d : Fin (L+1) → ℕ} {m : Fin (L+1) → ℝ} {c w : ℝ} {Q : Measure (ℕ → ℤ)}

theorem record_integrable (hd : IsGrid N x d) (hQ : Q ∈ lawsWithMeans N x d m) :
    Integrable (fun ω => ((record N (d 0) ω).length : ℝ)) Q := by
  refine (hQ.2 0).1.congr ?_
  filter_upwards [hQ.1.2] with ω hw
  exact (record_length hd hw).symm

theorem measurable_along (N a : ℕ) (h : Bool × List Bool → ℝ) :
    Measurable fun ω => along h (record N a ω) :=
  fun s _ => measurable_record N a fun τ => along h τ ∈ s

/-- Used at every node of the tree, to move the shadow price onto the labels of the program. -/
theorem list_labels {M : ℕ} {g : ℝ} (hg : 0 ≤ g) {v : Fin (L+1) → ℤ} {s : ℝ} (hs : |s - v 0| ≤ g)
    (he : ¬ (0 < v 0 ∧ v 0 < M) → s = v 0) :
    ∃ a b, a ≤ s ∧ s ≤ b ∧ a ∈ labels M g v ∧ b ∈ labels M g v ∧
      ((0 < v 0 ∧ v 0 < M) → ∀ t ∈ priceList M g, t ≤ a ∨ b ≤ t) := by
  by_cases hi : 0 < v 0 ∧ v 0 < M
  · obtain ⟨h₁,h₂⟩ := LP.endpoints hg hi
    have hs := abs_le.mp hs
    rw [labels,ite_eq_left hi] at h₁ h₂ ⊢
    obtain ⟨a,ha,b,hb,h₃,h₄,h₅,h₆,h₇⟩ := neighbours (priceList M g) (mem_filter.mp h₁).1
      (mem_filter.mp h₂).1 (show (v 0 : ℝ) - g ≤ s by linarith) (by linarith)
    exact ⟨a,b,h₄,h₅,mem_filter.mpr ⟨ha,h₃,by linarith⟩,mem_filter.mpr ⟨hb,by linarith,h₆⟩,
      fun _ => h₇⟩
  · have := he hi
    refine ⟨v 0,v 0,this.ge,this.le,?_,?_,fun h => absurd h hi⟩ <;> simp [labels,hi]

/-- This is the necessity argument of Section 5, with the infinite tree of move lists in place of
truncated trees and a limit. -/
theorem capped_flow (hd : IsGrid N x d) (hc : 0 ≤ c) (hQ : Q ∈ lawsWithMeans N x d m)
    (hcap : CapsEveryRule N c Q ((d 0 * w : ℝ) : EReal)) :
    ∃ f α, IsFlow (N / d 0) (x / d 0) (scales d) (c / d 0) f α ∧
      IsReachableFlow (N / d 0) (x / d 0) (scales d) (c / d 0) f α ∧
      flowCost (N / d 0) (x / d 0) (scales d) (c / d 0) f ≤ w ∧
      ∀ i, flowCount (N / d 0) (x / d 0) (scales d) (c / d 0) f i = m i := by
  have : IsProbabilityMeasure Q := hQ.1.1
  have hn := hd.normal
  have hD : (0 : ℝ) < d 0 := by exact_mod_cast hd.scale_pos
  have hg : 0 ≤ c / d 0 := div_nonneg hc hD.le
  have hlen := record_integrable hd hQ
  let P := chance N (d 0) Q
  let v := fun σ => (after (scales d) (x / d 0) σ 0 : ℝ)
  let I := fun σ => 0 < after (scales d) (x / d 0) σ 0 ∧ after (scales d) (x / d 0) σ 0 < (N / d 0 : ℕ)
  have hbal := fun σ => chance_balance hd hQ.1 σ
  obtain ⟨S,hS⟩ := bands_exist (P := P) (v := v) (I := I) (chance_nonneg _ _ _) hg
    fun σ => (hbal σ).1
  choose a b h₁ h₂ h₃ h₄ h₅ using fun σ => list_labels (M := N / d 0) hg (hS.near σ) (hS.exact σ)
  have hPs : Summable fun p : Bool × List Bool => P (p.1 :: p.2) := chance_summable hlen
  have tree : Tree (N / d 0) (x / d 0) (scales d) (c / d 0) P S a b := by
    refine ⟨chance_nonneg _ _ _,chance_nil _ _,(hasSum_list.mp hPs.hasSum).summable,
      fun σ => (hbal σ).1,fun σ => (hbal σ).2,h₁,h₂,h₃,h₄,h₅,fun σ hi => ?_⟩
    by_cases hz : treeDrift P S σ = 0
    · exact .inr hz
    left
    have hm : S σ ∈ priceList (N / d 0) (c / d 0) := by
      obtain ⟨e₁,e₂⟩ := LP.endpoints hg hi
      rw [labels,ite_eq_left hi] at e₁ e₂
      rcases lt_or_gt_of_ne hz with hz | hz
      · rw [hS.low σ hi hz]; exact (mem_filter.mp e₁).1
      · rw [hS.high σ hi hz]; exact (mem_filter.mp e₂).1
    rcases h₅ σ hi _ hm with h | h
    · exact .inl (le_antisymm h (h₁ σ))
    · exact .inr (le_antisymm (h₂ σ) h)
  let G := follow (treeDrift P S)
  have hG : ∀ σ, |G σ| ≤ 1 := follow_bound _
  let h := fun p : Bool × List Bool => G p.2 * (S (p.1 :: p.2) - S p.2)
  have hh (p) : |h p| ≤ 1 + 2 * (c / d 0) := by
    have e₁ : |v (p.1 :: p.2) - v p.2| = 1 := by
      have : after (scales d) (x / d 0) (p.1 :: p.2) 0 =
          after (scales d) (x / d 0) p.2 0 + jump p.1 := by
        simp [after,nextReferences,hd.scales_zero]
      simp only [v,this]
      push_cast
      rw [add_sub_cancel_left]
      unfold jump
      split <;> simp
    have e₂ := hS.near (p.1 :: p.2)
    have e₃ := hS.near p.2
    have e₄ : |S (p.1 :: p.2) - S p.2| ≤ 1 + 2 * (c / d 0) := by
      rw [abs_le] at e₂ e₃ ⊢
      have := abs_le.mp e₁.le
      constructor <;> linarith
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hG _)).trans e₄
  have hZ : Integrable (fun ω => (d 0 : ℝ) * along h (record N (d 0) ω)) Q := by
    refine Integrable.const_mul ?_ _
    refine (hlen.const_mul (1 + 2 * (c / d 0))).mono' (measurable_along _ _ _).aestronglyMeasurable ?_
    exact .of_forall fun ω => along_abs hh _
  have hpay (H) (hH : H = listRule (d 0) G hG) :
      (fun a : ℝ × (ℕ → ℤ) => (d 0 : ℝ) * along h (record N (d 0) a.2)) =ᵐ[H.seedLaw.prod Q]
        fun a => profit N c H a.1 a.2 := by
    have : IsProbabilityMeasure H.seedLaw := H.isProbability
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hQ.1.2] with p hp
    rw [hH,list_profit hd hp hG]
    congr 1
    exact (hS.gain (fun b σ => record_inside hd hp) (record_end hd hp)).symm
  let H := listRule (d 0) G hG
  have : IsProbabilityMeasure H.seedLaw := H.isProbability
  have hint : Integrable (fun a : ℝ × (ℕ → ℤ) => profit N c H a.1 a.2) (H.seedLaw.prod Q) :=
    (hZ.comp_snd _).congr (hpay H rfl)
  have hF : Summable fun p : Bool × List Bool => P (p.1 :: p.2) * h p := by
    refine Summable.of_norm_bounded (hPs.mul_right (1 + 2 * (c / d 0))) fun p => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (chance_nonneg _ _ _ _)]
    exact mul_le_mul_of_nonneg_left (hh p) (chance_nonneg _ _ _ _)
  have hcost := hcap H (extended_defined hint)
  rw [expectedProfit,extended_integral hint,← integral_congr_ae (hpay H rfl),
    integral_fun_snd fun ω => (d 0 : ℝ) * along h (record N (d 0) ω),probReal_univ,one_smul,
    integral_const_mul,integral_along hlen hh,EReal.coe_le_coe_iff] at hcost
  have hcost := le_of_mul_le_mul_left hcost hD
  have hC : HasSum (fun σ => if I σ then |treeDrift P S σ| else 0)
      (∑' p : Bool × List Bool, P (p.1 :: p.2) * h p) := by
    refine (hasSum_pairs hF.hasSum).congr_fun fun σ => ?_
    split
    · rename_i hi
      rw [← follow_drift]
      change G σ * _ = P (true :: σ) * (G σ * (S (true :: σ) - S σ)) +
        P (false :: σ) * (G σ * (S (false :: σ) - S σ))
      rw [treeDrift,show P σ = _ from (hbal σ).1 hi]
      ring
    · rename_i hi
      rw [show P (true :: σ) = 0 from (hbal σ).2 hi _,show P (false :: σ) = 0 from (hbal σ).2 hi _]
      ring
  obtain ⟨f,α,hf,hr,hle,hcount⟩ := tree.flow hn.start_lt hC
  refine ⟨f,α,hf,hr,hle.trans hcost,fun i => ?_⟩
  rw [← (hQ.2 i).2,integral_congr_ae (hQ.1.2.mono fun ω hw => record_count hd hw i),
    integral_along hlen (C := 1) (fun p => by split <;> simp)]
  exact (hcount i).tsum_eq.symm

/-- One price law with the means `m`, whose expected settlement time may be infinite, bounds every rule
by the value itself if and only if the program has an optimizer in which every edge with positive flow
can be reached along such edges from a copy with positive initial mass. When there is such a law, there
is one with a finite expected settlement time. -/
theorem attaining_law_iff {L N x : ℕ} {d : Fin (L + 1) → ℕ} (hd : IsGrid N x d) {c : ℝ}
    (hc : 0 ≤ c) {m : Fin (L + 1) → ℝ} (hm : ∀ i, 0 ≤ gap N x d m i) :
    ((∃ Q ∈ lawsWithMeans N x d m,
        CapsEveryRule N c Q (guaranteedValue N c (lawsWithMeans N x d m))) ↔
      ∃ f α, IsFlow (N / d 0) (x / d 0) (fun i => d i / d 0) (c / d 0) f α ∧
        (∀ i, flowCount (N / d 0) (x / d 0) (fun i => d i / d 0) (c / d 0) f i = m i) ∧
        IsLeast (programCosts (N / d 0) (x / d 0) (fun i => d i / d 0) (c / d 0) m)
          (flowCost (N / d 0) (x / d 0) (fun i => d i / d 0) (c / d 0) f) ∧
        IsReachableFlow (N / d 0) (x / d 0) (fun i => d i / d 0) (c / d 0) f α) ∧
    ((∃ Q ∈ lawsWithMeans N x d m,
        CapsEveryRule N c Q (guaranteedValue N c (lawsWithMeans N x d m))) →
      ∃ Q ∈ lawsWithMeans N x d m, Integrable (fun ω => (settleTime N ω : ℝ)) Q ∧
        CapsEveryRule N c Q (guaranteedValue N c (lawsWithMeans N x d m))) := by
  obtain ⟨w,hw,hv⟩ := value_eq_linear_program hd hc hm
  rw [hv]
  have h₁ : (∃ Q ∈ lawsWithMeans N x d m, CapsEveryRule N c Q ((d 0 * w : ℝ) : EReal)) →
      ∃ f α, IsFlow (N / d 0) (x / d 0) (fun i => d i / d 0) (c / d 0) f α ∧
        (∀ i, flowCount (N / d 0) (x / d 0) (fun i => d i / d 0) (c / d 0) f i = m i) ∧
        IsLeast (programCosts (N / d 0) (x / d 0) (fun i => d i / d 0) (c / d 0) m)
          (flowCost (N / d 0) (x / d 0) (fun i => d i / d 0) (c / d 0) f) ∧
        IsReachableFlow (N / d 0) (x / d 0) (fun i => d i / d 0) (c / d 0) f α := by
    rintro ⟨Q,hQ,hcap⟩
    obtain ⟨f,α,hf,hr,hle,hcount⟩ := capped_flow hd hc hQ hcap
    have he := le_antisymm hle (hw.2 ⟨f,α,hf,hcount,rfl⟩)
    exact ⟨f,α,hf,hcount,he.symm ▸ hw,hr⟩
  have h₂ : (∃ f α, IsFlow (N / d 0) (x / d 0) (fun i => d i / d 0) (c / d 0) f α ∧
        (∀ i, flowCount (N / d 0) (x / d 0) (fun i => d i / d 0) (c / d 0) f i = m i) ∧
        IsLeast (programCosts (N / d 0) (x / d 0) (fun i => d i / d 0) (c / d 0) m)
          (flowCost (N / d 0) (x / d 0) (fun i => d i / d 0) (c / d 0) f) ∧
        IsReachableFlow (N / d 0) (x / d 0) (fun i => d i / d 0) (c / d 0) f α) →
      Attain N x d c m (d 0 * w) := by
    rintro ⟨f,α,hf,hcount,hl,hr⟩
    have := reachable_attain hd hc hf hr
    rwa [show (fun i => flowCount (N / d 0) (x / d 0) (scales d) (c / d 0) f i) = m from
      funext hcount,show flowCost (N / d 0) (x / d 0) (scales d) (c / d 0) f = w from
      hl.unique hw] at this
  refine ⟨⟨h₁,fun h => ?_⟩,fun h => h₂ (h₁ h)⟩
  obtain ⟨Q,hQ,_,hcap⟩ := h₂ h
  exact ⟨Q,hQ,hcap⟩

end CoarseMoveCountTradeableVolatilitySynthesis
