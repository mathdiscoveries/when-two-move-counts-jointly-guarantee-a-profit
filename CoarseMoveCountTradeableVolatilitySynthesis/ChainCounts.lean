/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.TickChain

/-!
# Exact mean counts under a stopped chain

Apply the stopped reward inequality to both signs of the cumulative number
of changes. The generation number bounds this count even on unfinished paths.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


namespace Occupation.Walk
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {N x d : ℕ} {W : Walk N x I} {r : I → ℤ}

/-- Number of changes in the first n ticks. -/
def changes (d : ℕ) (ω : ℕ → ℤ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, if reference d ω (i+1) ≠ reference d ω i then 1 else 0

theorem changes_abs (ω : ℕ → ℤ) (n : ℕ) : |changes d ω n| ≤ n := by
  rw [changes,sum_boole,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (card_filter_le _ _).trans (card_range n).le

theorem changes_end (N d : ℕ) (ω : ℕ → ℤ) :
    changes d ω (settleTime N ω) = moveCount N d ω := by rw [changes,sum_boole,moveCount]

theorem integrable_of_time (W : Walk N x I) {f : (ℕ → ℤ) → ℝ} {b : ℝ}
    (hb : ∀ ω, IsPricePath N x ω → |f ω| ≤ b * settleTime N ω) : Integrable f W.Q := by
  have hi := W.finite_time.const_mul b
  rw [Q,Chain.law,integrable_sum_measure_iff] at hi
  apply integrable_sum_measure (fun n => W.integrable_slice W.path n f)
  apply hi.2.of_norm_bounded
  intro n
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  apply integral_mono_ae (W.integrable_slice _ _ _) (W.integrable_slice _ _ _)
  have hw : ∀ᵐ ω ∂W.slice W.path n, IsPricePath N x ω :=
    (W.law_ok.2).filter_mono (ae_mono (Measure.le_sum _ n))
  filter_upwards [hw] with ω h
  exact (hb ω h).trans (le_abs_self _)

/-- Expected changes on departure from state i. -/
def changeReward (W : Walk N x I) (r : I → ℤ) (i : I) : ℝ :=
  ∑ j, W.P i j * if r j ≠ r i then 1 else 0

theorem Tracks.increment (hr : W.Tracks d r) (n i a j) (hw : 0 < W.wt n i a)
    (hp : 0 < W.P i j) :
    changes d (W.path (n+1) j (Fin.cons i a)) (n+1) =
      changes d (W.path n i a) n + if r j ≠ r i then 1 else 0 := by
  have hw' : 0 < W.wt (n+1) j (Fin.cons i a) := by simpa [Chain.wt] using mul_pos hw hp
  have he := W.agree n i a j
  rw [changes,changes,sum_range_succ,hr.correct _ _ _ hw',
    reference_congr (a := d) he,hr.correct _ _ _ hw]
  congr 1
  apply sum_congr rfl
  intro k hk
  have := mem_range.mp hk
  rw [reference_congr (a := d) (t := k+1) (fun t ht => he t (by omega)),
    reference_congr (a := d) (t := k) (fun t ht => he t (by omega))]

theorem Tracks.signed (hr : W.Tracks d r) (b : ℝ) :
    b * (∫ ω, (moveCount N d ω : ℝ) ∂W.Q) ≤ b * ∑ i, W.v i * W.changeReward r i := by
  let A := fun n i a => b * changes d (W.path n i a) n
  let f := fun ω => b * (moveCount N d ω : ℝ)
  let R := fun i => b * W.changeReward r i
  have hf : Integrable f W.Q := by
    apply W.integrable_of_time (b := |b|)
    intro ω _
    unfold f
    rw [abs_mul,← changes_end]
    exact mul_le_mul_of_nonneg_left (changes_abs _ _) (abs_nonneg _)
  have hb (n i a) (_ : 0 < W.wt n i a) : -|b| * n ≤ A n i a := by
    apply le_trans _ (neg_abs_le (A n i a))
    simp only [A,abs_mul,neg_mul,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (changes_abs _ _) (abs_nonneg _)
  have hp : W.Pays W.path f R A := by
    intro n i a hw
    have he : W.stop i * f (W.path n i a) = W.stop i * A n i a := by
      rcases (W.stop_nonneg i).eq_or_lt with hz | hs
      · simp [← hz]
      · unfold f A
        rw [← changes_end,(W.at_stop n i a hw hs).2]
    have hi (j) : W.P i j * A (n+1) j (Fin.cons i a) =
        W.P i j * A n i a + b * (W.P i j * if r j ≠ r i then 1 else 0) := by
      rcases (W.balance.transition i j).eq_or_lt with hz | h
      · simp [← hz]
      · unfold A
        rw [hr.increment n i a j hw h]
        ring
    simp only [he,hi,sum_add_distrib,← sum_mul,← mul_sum,← add_assoc,← add_mul,W.row,one_mul]
    exact le_rfl
  have h₀ : W.avg 0 (A 0) = 0 := by simp [Chain.avg,A,changes]
  have he := W.bound _ hp hf hb
  rw [h₀,zero_add] at he
  unfold f R at he
  rw [integral_const_mul] at he
  rw [mul_sum]
  exact he.trans (le_of_eq (sum_congr rfl (fun _ _ => mul_left_comm _ _ _)))

theorem Tracks.mean (hr : W.Tracks d r) :
    HasMeanCount N d (∑ i, W.v i * W.changeReward r i) W.Q := by
  constructor
  · apply W.integrable_of_time (b := 1)
    intro ω _
    rw [← changes_end,one_mul]
    exact changes_abs _ _
  · linarith only [hr.signed 1,hr.signed (-1)]

end
end Occupation.Walk

end CoarseMoveCountTradeableVolatilitySynthesis

