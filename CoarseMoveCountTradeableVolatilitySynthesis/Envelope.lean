/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.OuterRule

/-!
# The outer envelope and its first zero

The flat strategy and the corridor strategies give a lower bound on the joint value.
Strict positivity of this lower bound is a finite disjunction over the ramp lines.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


theorem value_nonneg (N : ℕ) (c : ℝ) (S : Set (Measure (ℕ → ℤ))) :
    0 ≤ guaranteedValue N c S := by
  let H : Rule := ⟨Measure.dirac 0, inferInstance, fun _ _ _ => 0, fun _ => measurable_const,
    by simp⟩
  have hp (s ω) : profit N c H s ω = 0 := by
    apply sum_eq_zero
    intro t _
    cases t <;> simp [prevHolding, holding, H]
  refine le_iSup_of_le H (le_iSup_of_le (by intro Q _; simp [HasExtendedMean,hp]) ?_)
  exact le_iInf fun Q => le_iInf fun _ => by simp [expectedProfit,extendedMean,hp]

theorem value_le_cap {N : ℕ} {c : ℝ} {S : Set (Measure (ℕ → ℤ))} {Q} {v : EReal}
    (hQ : Q ∈ S) (hc : CapsEveryRule N c Q v) : guaranteedValue N c S ≤ v :=
  iSup_le fun H => iSup_le fun hH =>
    iInf_le_of_le Q (iInf_le_of_le hQ (hc H (hH Q hQ)))

variable {n p k h : ℕ} {c μ ν : ℝ}

theorem ramp_le_joint (hn : 3 ≤ n) (hk : 0 < k) (hkn : k < n) (hh : 1 ≤ h)
    (hc : 0 ≤ c) (p : ℕ) (ν μ : ℝ) :
    (ramp p h (p*h : ℕ) c ((ν - p*μ)/2) : EReal) ≤
      jointValue (n*(p*h)) (k*(p*h)) h (p*h) c ν μ := by
  let V := jointValue (n*(p*h)) (k*(p*h)) h (p*h) c ν μ
  have hz : 0 ≤ V := value_nonneg _ _ _
  obtain h | ⟨j,hj,hline⟩ := (le_fold_max _).mp
    (le_refl (ramp p h (p*h : ℕ) c ((ν-p*μ)/2)))
  · exact (EReal.coe_le_coe_iff.mpr h).trans (by simpa)
  obtain ⟨H,_,hH⟩ := outer_rule_guarantee hn hk hkn hh (mem_Ico.mp hj).1 (mem_Ico.mp hj).2 hc
  refine (EReal.coe_le_coe_iff.mpr hline).trans ?_
  unfold jointValue guaranteedValue
  refine le_iSup_of_le H (le_iSup_of_le ?_ ?_)
  · intro Q hQ
    exact extended_defined (hH μ ν Q hQ.1 hQ.2).1
  · exact le_iInf fun Q => le_iInf fun hQ => (hH μ ν Q hQ.1 hQ.2).2

section RealParameters
variable {H D f : ℝ}

theorem ramp_nonneg (p : ℕ) (H D c f : ℝ) : 0 ≤ ramp p H D c f :=
  (le_fold_max _).mpr (Or.inl le_rfl)

theorem cutoff_nonneg (p : ℕ) (H D c : ℝ) : 0 ≤ cutoff p H D c :=
  (le_fold_max _).mpr (Or.inl le_rfl)

theorem ramp_pos_iff (hC : 0 < H + 2*c) (hf : 0 ≤ f) :
    0 < ramp p H D c f ↔ f < cutoff p H D c := by
  rw [ramp, cutoff, lt_fold_max, lt_fold_max, or_iff_right (lt_irrefl _),
    or_iff_right (not_lt.mpr hf)]
  apply exists_congr
  intro j
  apply and_congr_right
  intro hj
  have hj' : (0 : ℝ) < j := by exact_mod_cast (mem_Ico.mp hj).1
  rw [sub_pos, div_lt_iff₀ hj', lt_div_iff₀ hC]
  simp only [mul_comm]

theorem ramp_eq_zero (hC : 0 < H + 2*c) (hf : cutoff p H D c ≤ f) :
    ramp p H D c f = 0 :=
  le_antisymm (not_lt.mp (mt (ramp_pos_iff hC ((cutoff_nonneg _ _ _ _).trans hf)).mp
    (not_lt.mpr hf))) (ramp_nonneg _ _ _ _ _)

theorem cutoff_pos_iff (hp : 2 ≤ p) (hh : 0 < H) (hc : 0 ≤ c) :
    0 < cutoff p H D c ↔ c < D-H := by
  have hC : 0 < H + 2*c := by positivity
  rw [cutoff, lt_fold_max, or_iff_right (lt_irrefl _)]
  constructor
  · rintro ⟨j,hj,he⟩
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
    rw [lt_div_iff₀ hC, zero_mul, mul_pos_iff_of_pos_left (by linarith : (0 : ℝ) < j)] at he
    nlinarith
  · intro h
    refine ⟨1,mem_Ico.mpr ⟨le_rfl,hp⟩,?_⟩
    simp only [Nat.cast_one, sub_self, zero_mul, zero_div, sub_zero, one_mul]
    exact div_pos (sub_pos.mpr h) hC

theorem boundary_upper {n k : ℝ} (hn : 2 ≤ n) (hk : 0 ≤ k) (hkn : k ≤ n)
    (hh : 0 < H) (hc : D ≤ 2*c) (hb : c ≤ D-H) (hD : 0 ≤ D) (p : ℕ) (f : ℝ) :
    coarseBoundary p n k H D c f ≤ D * (k*(n-k)) / (2*H) := by
  have h₁ : 2*H ≤ D - 2*(D-H-c) := by linarith
  have h₂ : 0 < 2*H := by positivity
  have h₃ : 0 ≤ c := by linarith
  have h₄ : 0 ≤ n-k := sub_nonneg.mpr hkn
  unfold coarseBoundary
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) h₂ h₁)
  apply div_le_div_of_nonneg_right _ (h₂.le.trans h₁)
  have := mul_nonneg (sub_nonneg.mpr hn) (ramp_nonneg p H D c f)
  linarith [mul_nonneg h₃ (abs_nonneg (n-2*k))]

end RealParameters

theorem positive_joint (hn : 3 ≤ n) (hk : 0 < k) (hkn : k < n) (hh : 1 ≤ h)
    (hc : 0 ≤ c) (hν : (p : ℝ)*μ ≤ ν)
    (hf : (ν-p*μ)/2 < cutoff p h (p*h : ℕ) c) :
    0 < jointValue (n*(p*h)) (k*(p*h)) h (p*h) c ν μ := by
  have h₁ : (0 : ℝ) < h := by exact_mod_cast hh
  apply lt_of_lt_of_le _ (ramp_le_joint hn hk hkn hh hc p ν μ)
  exact EReal.coe_pos.mpr ((ramp_pos_iff (by positivity) (by linarith)).mpr hf)

end CoarseMoveCountTradeableVolatilitySynthesis

