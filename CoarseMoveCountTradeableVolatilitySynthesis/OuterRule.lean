/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.TickProfit
public import CoarseMoveCountTradeableVolatilitySynthesis.Expectation
public import Mathlib.Tactic.FieldSimp

/-!
# The outer rule and its expected guarantee

The deterministic position reads only the latest fine reference. The pathwise
bounds give integrability and the line guarantee even for laws of infinite
expected tick duration.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory Finset


namespace Outer

variable {N x h d J : ℕ}

/-- Read the fine reference from the finite history, padding unseen ticks by zero. -/
noncomputable def Market.rule (m : Market N x h d J) : Rule where
  seedLaw := Measure.dirac 0
  isProbability := inferInstance
  position := fun t _ η =>
    (weight N d J (reference h (fun i => if hi : i < t+1 then η ⟨i,hi⟩ else 0) t) : ℝ) / J
  measurable_position := fun _ => measurable_from_prod_countable_left fun _ => by dsimp only; exact measurable_const
  abs_position_le := by
    intro t s η
    have hJ : (0 : ℝ) < J := by exact_mod_cast m.hJ
    rw [abs_div, abs_of_pos hJ, div_le_iff₀ hJ, one_mul]
    exact_mod_cast weight_bound (Int.natCast_nonneg J)

theorem Market.holding_rule (m : Market N x h d J) (s : ℝ) (ω : ℕ → ℤ) (t : ℕ) :
    holding m.rule s ω t = (weight N d J (reference h ω t) : ℝ) / J := by
  unfold holding Market.rule
  dsimp only
  congr 3
  apply reference_congr
  intro i hi
  simp [hi]

theorem Market.guarantee (m : Market N x h d J) {c μ ν : ℝ} (hc : 0 ≤ c)
    {Q} (hQ : Q ∈ lawsWithMean N x d μ) (hf : HasMeanCount N h ν Q) :
    Integrable (fun a : ℝ × (ℕ → ℤ) => profit N c m.rule a.1 a.2) (m.rule.seedLaw.prod Q) ∧
      (((d : ℝ) - (J + (h : ℝ))/2 - c -
        (h + 2*c) * (h * ν - d * μ) / (2*J) : ℝ) : EReal) ≤ expectedProfit N c m.rule Q := by
  have : IsProbabilityMeasure Q := hQ.1.1
  have : IsProbabilityMeasure m.rule.seedLaw := m.rule.isProbability
  have hJ : (0 : ℝ) < J := by exact_mod_cast m.hJ
  let A := (d : ℝ) - (J + (h : ℝ))/2 - c
  let P := m.rule.seedLaw.prod Q
  let f := fun ω => (h : ℝ) * moveCount N h ω
  let g := fun ω => (d : ℝ) * moveCount N d ω
  let b := fun ω => A - (h+2*c) * (f ω - g ω) / (2*J)
  let π := fun a : ℝ × (ℕ → ℤ) => profit N c m.rule a.1 a.2
  have hi : Integrable f Q := hf.1.const_mul _
  have hj : Integrable g Q := hQ.2.1.const_mul _
  have hk : Integrable (fun ω => (h+2*c) * (f ω - g ω) / (2*J)) Q := ((hi.sub hj).const_mul (h+2*c)).div_const (2*J)
  have hb : Integrable b Q := (integrable_const A).sub hk
  have hp : ∀ᵐ a ∂P, b a.2 ≤ π a ∧ π a ≤ A := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hQ.1.2] with a ha
    exact m.profit_bounds (s := a.1) (H := m.rule) ha (fun i => by
      rw [m.holding_rule, mul_div_cancel₀ _ hJ.ne']) hc
  have hπ : Integrable π P := integrable_of_le_of_le
    (measurable_profit _ _ _).aestronglyMeasurable (hp.mono fun _ h => h.1)
    (hp.mono fun _ h => h.2) (hb.comp_snd m.rule.seedLaw) (integrable_const _)
  refine ⟨hπ,?_⟩
  have he := integral_mono_ae (hb.comp_snd m.rule.seedLaw) hπ (hp.mono fun _ h => h.1)
  rw [integral_fun_snd, probReal_univ, one_smul] at he
  unfold b at he
  rw [integral_sub (integrable_const _) hk, integral_const, probReal_univ, one_smul,
    integral_div, integral_const_mul, integral_sub hi hj] at he
  unfold f g at he
  rw [integral_const_mul, integral_const_mul, hf.2, hQ.2.2] at he
  exact (EReal.coe_le_coe_iff.mpr he).trans (extended_integral hπ).symm.le

end Outer

/-- The outer rule with index `1 ≤ j < p` is an admissible rule for every cost `c ≥ 0`. Under every
price law with `E K_d = μ` and `E K_h = ν` its profit is integrable and its expected profit is at least
`b - (j - 1) h / 2 - C f / j`, where `b = d - h - c`, `C = h + 2 c` and `f = (ν - p μ) / 2`. So when
`j` attains a positive maximum in `R(f)`, this rule guarantees `R(f)`. -/
theorem outer_rule_guarantee {n p k h j : ℕ} {c : ℝ} (hn : 3 ≤ n) (hk : 0 < k) (hkn : k < n)
    (hh : 1 ≤ h) (hj : 1 ≤ j) (hjp : j < p) (hc : 0 ≤ c) :
    ∃ H : Rule,
      (∀ s ω t, holding H s ω t =
        outerPosition (n * (p * h)) h (p * h) j (reference h ω t)) ∧
      ∀ (μ ν : ℝ), ∀ Q ∈ lawsWithMean (n * (p * h)) (k * (p * h)) (p * h) μ,
        HasMeanCount (n * (p * h)) h ν Q →
          Integrable (fun a : ℝ × (ℕ → ℤ) => profit (n * (p * h)) c H a.1 a.2)
            (H.seedLaw.prod Q) ∧
          (((p * h : ℕ) - h - c - ((j : ℝ) - 1) * h / 2 -
              (h + 2 * c) * ((ν - p * μ) / 2) / j : ℝ) : EReal) ≤
            expectedProfit (n * (p * h)) c H Q := by
  have hd : 0 < p*h := Nat.mul_pos (by omega) hh
  have hJ := Nat.mul_pos hj hh
  have hN := Nat.mul_le_mul_right (p*h) (by omega : 2 ≤ n)
  let m : Outer.Market (n * (p*h)) (k * (p*h)) h (p*h) (j*h) :=
    ⟨Nat.mul_pos hk hd, Nat.mul_lt_mul_of_pos_right hkn hd, hh, hJ,
      Nat.mul_lt_mul_of_pos_right hjp hh, hN, dvd_mul_left _ _, dvd_mul_left _ _,
      dvd_mul_left _ _, dvd_mul_left _ _⟩
  refine ⟨m.rule, ?_, ?_⟩
  · intro s ω t
    rw [m.holding_rule, Outer.weight_eq hN hJ]
  · intro μ ν Q hQ hf
    obtain ⟨hi,he⟩ := m.guarantee hc hQ hf
    refine ⟨hi, le_trans (le_of_eq ?_) he⟩
    congr 1
    push_cast
    have h₁ : (0 : ℝ) < h := by exact_mod_cast hh
    have h₂ : (0 : ℝ) < j := by exact_mod_cast hj
    field_simp
    ring

end CoarseMoveCountTradeableVolatilitySynthesis

