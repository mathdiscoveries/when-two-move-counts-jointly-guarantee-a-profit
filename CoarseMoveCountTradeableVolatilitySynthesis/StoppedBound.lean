/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Histories
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# A reward inequality through stopping

A prefix account can pay for the terminal output and the next account from a
state reward. A linear lower bound on the account makes its negative contribution
vanish in the limit. The generation index has finite expectation.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


namespace Occupation.Chain
open Filter Topology
noncomputable section
variable {I : Type} [Fintype I] (C : Chain I)
  {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  (out : (n : ℕ) → I → (Fin n → I) → Ω)

/-- The local accounting inequality. Only histories of positive weight matter. -/
def Pays (f : Ω → ℝ) (r : I → ℝ) (A : (n : ℕ) → I → (Fin n → I) → ℝ) : Prop :=
  ∀ n i a, 0 < C.wt n i a →
    C.stop i * f (out n i a) + ∑ j, C.P i j * A (n+1) j (Fin.cons i a) ≤ A n i a + r i

theorem partial_bound {f : Ω → ℝ} {r : I → ℝ} {A : (n : ℕ) → I → (Fin n → I) → ℝ}
    (hp : C.Pays out f r A) (n : ℕ) :
    (∑ k ∈ range n, ∫ x, f x ∂C.slice out k) + C.avg n (A n) ≤
      C.avg 0 (A 0) + ∑ k ∈ range n, C.reward r k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (∫ x, f x ∂C.slice out n) + C.avg (n+1) (A (n+1)) ≤
        C.avg n (A n) + C.reward r n := by
      rw [integral_slice,avg_succ,← avg_state,← avg_add,← avg_add]
      exact C.avg_mono (hp n)
    rw [sum_range_succ,sum_range_succ]
    linarith

theorem generation_integrable {T : Ω → ℝ} (ht : ∀ n i a, 0 < C.wt n i a → 0 < C.stop i →
    T (out n i a) = n) : Integrable T (C.law out) := by
  have hp : C.Pays out (fun x => ‖T x‖) (fun _ => 1) (fun n _ _ => n) := by
    intro n i a hw
    have he : C.stop i * ‖T (out n i a)‖ = C.stop i * n := by
      rcases (C.stop_nonneg i).eq_or_lt with hz | h
      · simp [← hz]
      · rw [ht _ _ _ hw h,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    rw [he,← sum_mul,Nat.cast_succ]
    nlinarith [C.row i,C.stop_nonneg i]
  apply integrable_sum_measure (fun n => C.integrable_slice out n T)
  apply summable_of_sum_range_le (c := ∑ i, C.v i)
  · exact fun n => integral_nonneg fun _ => norm_nonneg _
  intro n
  have h := C.partial_bound out hp n
  have h₀ : C.avg 0 (fun _ _ => ((0 : ℕ) : ℝ)) = 0 := by simp [avg]
  have hn : 0 ≤ C.avg n (fun _ _ => (n : ℝ)) :=
    sum_nonneg fun i _ => sum_nonneg fun a _ => mul_nonneg (C.wt_nonneg _ _ _) (Nat.cast_nonneg _)
  rw [h₀,zero_add] at h
  apply le_trans ((le_add_of_nonneg_right hn).trans h)
  have hu := C.total_sum.summable.sum_le_tsum (range n) (fun k _ => C.total_nonneg k)
  rw [C.total_sum.tsum_eq] at hu
  simpa [reward,total] using hu

theorem bound {f : Ω → ℝ} {r : I → ℝ} {A : (n : ℕ) → I → (Fin n → I) → ℝ}
    (hp : C.Pays out f r A) (hf : Integrable f (C.law out))
    {b : ℝ} (hb : ∀ n i a, 0 < C.wt n i a → -b * n ≤ A n i a) :
    ∫ x, f x ∂C.law out ≤ C.avg 0 (A 0) + ∑ i, C.v i * r i := by
  have he (n) : C.avg n (fun _ _ => -b * n) = -b * ((n : ℝ) * C.total n) := by
    rw [avg_state,reward,total,← sum_mul]
    ring
  have ht := (hasSum_integral_measure (μ := C.slice out) hf).tendsto_sum_nat
  have hl := ht.add (C.total_decay.const_mul (-b))
  rw [mul_zero,add_zero] at hl
  apply le_of_tendsto_of_tendsto' hl ((C.sum_reward r).tendsto_sum_nat.const_add _)
  intro n
  have ha := C.avg_mono (f := fun _ _ => -b * n) (g := A n) (hb n)
  rw [he] at ha
  exact (add_le_add le_rfl ha).trans (C.partial_bound out hp n)

end
end Occupation.Chain

end CoarseMoveCountTradeableVolatilitySynthesis

