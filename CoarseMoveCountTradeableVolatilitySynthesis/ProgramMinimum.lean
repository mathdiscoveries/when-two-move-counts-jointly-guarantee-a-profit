/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.FlowCone

/-!
# Attainment and affine representation of the flow minimum

The same finite set of affine functions works for every vector of counts
admitting a feasible flow. This result concerns the finite program alone.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


namespace LP
open scoped Classical

variable {L : ℕ}

theorem forms (M y : ℕ) (q : Fin (L+1) → ℕ) (g : ℝ) :
    ∃ (S : Finset (Data L →ₗ[ℝ] ℝ)) (hs : S.Nonempty), ∀ m,
      (programCosts M y q g m).Nonempty →
      IsLeast (programCosts M y q g m) (S.sup' hs fun l => l (rhs m)) := by
  obtain ⟨S,hs,h⟩ := minimum_forms (described_system M y q g) _ (system_mono M y q g)
  refine ⟨S,hs,?_⟩
  rintro m ⟨w,hw⟩
  specialize h (rhs m) ⟨w,(system_iff _ _ _ _ _ _).mpr ⟨w,hw,le_rfl⟩⟩ (by
    intro t ht
    obtain ⟨_,⟨f,α,_,_,rfl⟩,hle⟩ := (system_iff _ _ _ _ _ _).mp ht
    exact le_trans (show 0 ≤ flowCost M y q g f from sum_nonneg fun _ _ => abs_nonneg _) hle)
  have hmin (v) (hv : v ∈ programCosts M y q g m) :=
    h.2 ((system_iff M y q g m v).mpr ⟨v,hv,le_rfl⟩)
  obtain ⟨v,hv,hv'⟩ := (system_iff M y q g m _).mp h.1
  exact ⟨(le_antisymm hv' (hmin v hv)) ▸ hv, fun {v} => hmin v⟩

/-- Direction corresponding to changing one count by one unit. -/
noncomputable def countDir (i : Fin (L+1)) : Data L := (0,0,Pi.single i 1,0,0,0)

theorem eval_rhs (l : Data L →ₗ[ℝ] ℝ) (m : Fin (L+1) → ℝ) :
    l (rhs m) = (∑ i, l (countDir i) * m i) + l (rhs 0) := by
  have he : rhs m = (∑ i, m i • countDir i) + rhs 0 := by
    ext <;> simp [rhs,countDir,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
  rw [he,map_add,map_sum]
  simp [mul_comm]

end LP

open LP in
theorem program_min_affine {L : ℕ} (M y : ℕ) (q : Fin (L+1) → ℕ) (g : ℝ) :
    ∃ (A : Finset ((Fin (L+1) → ℝ) × ℝ)) (hA : A.Nonempty), ∀ m,
      (programCosts M y q g m).Nonempty →
      IsLeast (programCosts M y q g m) (A.sup' hA fun a => ∑ i, a.1 i * m i + a.2) := by
  classical
  obtain ⟨S,hs,h⟩ := forms M y q g
  let F := fun l : Data L →ₗ[ℝ] ℝ => (fun i => l (countDir i), l (rhs 0))
  refine ⟨S.image F,hs.image F,fun m hm => ?_⟩
  rw [sup'_image]
  simpa only [Function.comp_def,F,eval_rhs (m := m)] using h m hm

end CoarseMoveCountTradeableVolatilitySynthesis

