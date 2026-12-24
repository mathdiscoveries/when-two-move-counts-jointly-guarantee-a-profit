/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Chain

/-!
# Finite histories and the stopped law

The endpoint is kept separately from the previous states, which are indexed
backwards. This makes the sum over histories in the next generation a finite
sum over all successors of each current history.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


namespace Occupation.Chain
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] (C : Chain I)

/-- Weight of a history ending in i, before the stopping test. -/
def wt : (n : ℕ) → I → (Fin n → I) → ℝ
  | 0, i, _ => C.α i
  | n+1, i, a => wt n (a 0) (Fin.tail a) * C.P (a 0) i

theorem wt_nonneg (n i a) : 0 ≤ C.wt n i a := by
  induction n generalizing i with
  | zero => exact C.balance.source _
  | succ n ih => exact mul_nonneg (ih _ _) (C.balance.transition _ _)

/-- Weighted sum over histories of one generation. -/
def avg (n : ℕ) (f : I → (Fin n → I) → ℝ) := ∑ i, ∑ a, C.wt n i a * f i a

theorem sum_hist {n : ℕ} (f : (Fin (n+1) → I) → ℝ) :
    ∑ a, f a = ∑ i, ∑ a : Fin n → I, f (Fin.cons i a) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => I)).sum_comp f,Fintype.sum_prod_type]
  rfl

theorem wt_total (n i) : ∑ a, C.wt n i a = mass C.P C.α n i := by
  induction n generalizing i with
  | zero => simp [wt,mass]
  | succ n ih =>
    rw [sum_hist,mass]
    simp only [wt,Fin.cons_zero,Fin.tail_cons,← sum_mul,ih]

theorem avg_state (n) (f : I → ℝ) :
    C.avg n (fun i _ => f i) = C.reward f n := by
  simp only [avg,reward,← sum_mul,wt_total]

theorem avg_succ (n) (f : I → (Fin (n+1) → I) → ℝ) :
    C.avg (n+1) f = C.avg n (fun i a => ∑ j, C.P i j * f j (Fin.cons i a)) := by
  unfold avg
  simp only [sum_hist,wt,Fin.cons_zero,Fin.tail_cons,mul_assoc,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem avg_mono {n} {f g : I → (Fin n → I) → ℝ}
    (h : ∀ i a, 0 < C.wt n i a → f i a ≤ g i a) : C.avg n f ≤ C.avg n g := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro a _
  rcases (C.wt_nonneg n i a).eq_or_lt with hz | hp
  · simp [← hz]
  · exact mul_le_mul_of_nonneg_left (h i a hp) hp.le

theorem avg_add {n} (f g : I → (Fin n → I) → ℝ) :
    C.avg n (fun i a => f i a + g i a) = C.avg n f + C.avg n g := by
  simp only [avg,mul_add,sum_add_distrib]

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (out : (n : ℕ) → I → (Fin n → I) → Ω)

/-- The measure of outputs produced at generation n. -/
def slice (n : ℕ) : Measure Ω :=
  ∑ i, ∑ a, ENNReal.ofReal (C.wt n i a * C.stop i) • Measure.dirac (out n i a)

/-- Distribution of the output on stopping. -/
def law : Measure Ω := Measure.sum (C.slice out)

omit [MeasurableSingletonClass Ω] in
theorem slice_univ (n) : C.slice out n Set.univ = ENNReal.ofReal (C.reward C.stop n) := by
  rw [← avg_state]
  simp only [slice,avg,Measure.finsetSum_apply,Measure.smul_apply,Measure.dirac_apply_of_mem
    (Set.mem_univ _),smul_eq_mul,mul_one]
  have hn (i a) : 0 ≤ C.wt n i a * C.stop i := mul_nonneg (C.wt_nonneg _ _ _) (C.stop_nonneg i)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sum_nonneg fun a _ => hn i a)]
  exact sum_congr rfl fun i _ => (ENNReal.ofReal_sum_of_nonneg (fun a _ => hn i a)).symm

omit [MeasurableSingletonClass Ω] in
theorem probability : IsProbabilityMeasure (C.law out) := by
  constructor
  rw [law,Measure.sum_apply _ MeasurableSet.univ]
  simp only [slice_univ]
  rw [← ENNReal.ofReal_tsum_of_nonneg (f := C.reward C.stop) (fun n => sum_nonneg fun i _ =>
    mul_nonneg (C.balance.nonneg n i) (C.stop_nonneg i)) C.terminal_sum.summable,
    C.terminal_sum.tsum_eq, ENNReal.ofReal_one]

theorem law_ae {p : Ω → Prop}
    (hp : ∀ n i a, 0 < C.wt n i a → 0 < C.stop i → p (out n i a)) :
    ∀ᵐ x ∂C.law out, p x := by
  rw [ae_iff,law,Measure.sum_apply_of_countable]
  apply ENNReal.tsum_eq_zero.mpr
  intro n
  change ∀ᵐ x ∂C.slice out n, p x
  rw [slice,ae_finsetSum_measure_iff]
  intro i _
  rw [ae_finsetSum_measure_iff]
  intro a _
  rcases (C.wt_nonneg n i a).eq_or_lt with hz | hw
  · simp [← hz]
  rcases (C.stop_nonneg i).eq_or_lt with hz | hs
  · simp [← hz]
  exact Measure.ae_smul_measure (by simpa [ae_dirac_eq] using hp n i a hw hs) _

theorem integrable_slice (n) (f : Ω → ℝ) : Integrable f (C.slice out n) := by
  simp only [slice,integrable_finsetSum_measure]
  exact fun _ _ _ _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem integral_slice (n) (f : Ω → ℝ) :
    ∫ x, f x ∂C.slice out n = C.avg n (fun i a => C.stop i * f (out n i a)) := by
  have hi := C.integrable_slice out n f
  rw [slice,integrable_finsetSum_measure] at hi
  rw [slice,integral_finsetSum_measure hi]
  apply sum_congr rfl
  intro i h
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp (hi i h))]
  apply sum_congr rfl
  intro a _
  rw [integral_smul_measure,integral_dirac,
    ENNReal.toReal_ofReal (mul_nonneg (C.wt_nonneg _ _ _) (C.stop_nonneg _)),smul_eq_mul,mul_assoc]

end
end Occupation.Chain

end CoarseMoveCountTradeableVolatilitySynthesis

