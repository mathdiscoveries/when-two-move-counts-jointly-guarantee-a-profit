/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.SupportTrade

/-!
# The trading lower bound from the finite program

We maximize over the finite list of normalized supporting inequalities,
including the zero form. Zero cost coefficients cannot obstruct feasibility
at prescribed means. The maximizing support supplies a reference rule.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


namespace LP
open scoped Classical
open IsGrid
variable {L N x : ℕ} {d : Fin (L+1) → ℕ} {m : Fin (L+1) → ℝ} {c : ℝ}

theorem best_support (hd : IsGrid N x d) (hc : 0 ≤ c)
    (hm : ∀ i, 0 ≤ gap N x d m i) :
    ∃ l : Data L →ₗ[ℝ] ℝ, Support (N/d 0) (x/d 0) (scales d) (c/d 0) l ∧
      l (costDir L) ≤ 1 ∧
      IsLeast (programCosts (N/d 0) (x/d 0) (scales d) (c/d 0) m) (-l (rhs m)) := by
  let M := N/d 0
  let y := x/d 0
  let q := scales d
  let g := c/(d 0 : ℝ)
  obtain ⟨S,hS⟩ := described_system M y q g
  have hs (l) (hl : l ∈ S) : Support M y q g l :=
    ⟨fun z hz => (hS z).mp hz l hl⟩
  let F := fun l : Data L →ₗ[ℝ] ℝ => (l (costDir L))⁻¹ • l
  let A := insert (0 : Data L →ₗ[ℝ] ℝ) ((S.filter fun l => 0 < l (costDir L)).image F)
  obtain ⟨k,hk,hmax⟩ := exists_max_image A (fun l => -l (rhs m)) ⟨0,mem_insert_self _ _⟩
  have hnorm : Support M y q g k ∧ k (costDir L) ≤ 1 := by
    rcases mem_insert.mp hk with hk | hk
    · subst k
      exact ⟨⟨by simp⟩,by simp⟩
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
    obtain ⟨hl,hpos⟩ := mem_filter.mp hl
    refine ⟨⟨fun z hz => mul_nonneg (inv_nonneg.mpr hpos.le) ((hs l hl).valid z hz)⟩,?_⟩
    simp [F,hpos.ne']
  have hfeas : system M y q g (rhs m + (-k (rhs m)) • costDir L) := by
    apply (hS _).mpr
    intro l hl
    rw [map_add,map_smul,smul_eq_mul]
    rcases (hs l hl).cost.eq_or_lt with h | h
    · rw [← h,mul_zero,add_zero]
      exact (hs l hl).no_cost hd hc h.symm hm
    have ha : F l ∈ A :=
      mem_insert_of_mem (mem_image.mpr ⟨_,mem_filter.mpr ⟨hl,h⟩,rfl⟩)
    have he := hmax _ ha
    dsimp only [F,LinearMap.smul_apply,smul_eq_mul] at he
    rw [← div_eq_inv_mul, ← neg_div, div_le_iff₀ h] at he
    linarith
  have hmin (w : ℝ) (hw : w ∈ programCosts M y q g m) : -k (rhs m) ≤ w := by
    have he := hnorm.1.valid _ ((system_iff _ _ _ _ _ w).mpr ⟨w,hw,le_rfl⟩)
    rw [map_add,map_smul,smul_eq_mul] at he
    have hw' : 0 ≤ w := by
      obtain ⟨f,α,_,_,rfl⟩ := hw
      exact sum_nonneg fun _ _ => abs_nonneg _
    linarith only [he,mul_le_of_le_one_right hw' hnorm.2]
  obtain ⟨w,hw,hle⟩ := (system_iff M y q g m _).mp hfeas
  exact ⟨k,hnorm.1,hnorm.2,(le_antisymm hle (hmin w hw)) ▸ hw,fun {w} => hmin w⟩

end LP

/-- Combines the best supporting form with the trader built from it in Section 3. -/
theorem program_guarantee {L N x : ℕ} {d : Fin (L+1) → ℕ} (hd : IsGrid N x d)
    {c : ℝ} (hc : 0 ≤ c) {m} (hm : ∀ i, 0 ≤ gap N x d m i) :
    ∃ w : ℝ, IsLeast (programCosts (N / d 0) (x / d 0) (fun i => d i / d 0) (c / d 0) m) w ∧
      ∃ (g : (Fin (L+1) → ℤ) → ℝ → ℝ) (H : Rule), FollowsReferences d g H ∧
        ∀ Q ∈ lawsWithMeans N x d m,
          Integrable (fun a : ℝ × (ℕ → ℤ) => profit N c H a.1 a.2) (H.seedLaw.prod Q) ∧
          ((d 0 * w : ℝ) : EReal) ≤ expectedProfit N c H Q := by
  obtain ⟨l,hl,hc',hw⟩ := LP.best_support hd hc hm
  obtain ⟨g,H,hH,_,he⟩ := hl.expected hd hc hc'
  refine ⟨_,hw,g,H,hH,fun Q hQ => ?_⟩
  obtain ⟨hi,hb⟩ := he m Q hQ
  exact ⟨hi,(EReal.coe_le_coe_iff.mpr hb).trans (extended_integral hi).symm.le⟩

/-- The lower inequality of formula (1). -/
theorem program_le_value {L N x : ℕ} {d : Fin (L+1) → ℕ} (hd : IsGrid N x d)
    {c : ℝ} (hc : 0 ≤ c) {m} (hm : ∀ i, 0 ≤ gap N x d m i) :
    ∃ w : ℝ, IsLeast (programCosts (N / d 0) (x / d 0) (fun i => d i / d 0) (c / d 0) m) w ∧
      ((d 0 * w : ℝ) : EReal) ≤ guaranteedValue N c (lawsWithMeans N x d m) := by
  obtain ⟨w,hw,_,H,_,he⟩ := program_guarantee hd hc hm
  exact ⟨w,hw,le_iSup_of_le H (le_iSup_of_le (fun Q hQ => extended_defined (he Q hQ).1)
    (le_iInf fun Q => le_iInf fun hQ => (he Q hQ).2))⟩

end CoarseMoveCountTradeableVolatilitySynthesis

