/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Main
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Tests for trading with mean move counts

The walk from two straight down to zero gives a price law and a flow for the same pair of
means. We test the market, the finite program and the two-scale formulas, then exhibit inputs
for the theorem statements.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis.Sanity

open MeasureTheory

noncomputable section

/-- Two nested scales, in ticks. -/
def scales (i : Fin 2) : ℕ := i.val + 1

/-- The walk 2, 1, 0, 0, … -/
def walk (t : ℕ) : ℤ := (2 - t : ℕ)

/-- The point mass on the walk. -/
def law : Measure (ℕ → ℤ) := Measure.dirac walk

/-- Counts on the walk in increasing order of scale. -/
def means (i : Fin 2) : ℝ := if i = 0 then 2 else 1

theorem grid_ok : IsGrid 6 2 scales := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, by decide, by decide, by decide⟩
  · exact fun _ _ hij => Nat.succ_lt_succ hij
  · intro i
    fin_cases i
    decide

theorem grid_bad : ¬ IsGrid 6 1 scales :=
  fun h => (by decide : ¬ scales (Fin.last 1) ∣ 1) h.dvd_start

theorem path_ok : IsPricePath 6 2 walk := by
  refine ⟨rfl, ?_, ?_, 2, Or.inl rfl⟩
  · intro t ht _
    right
    unfold walk at *
    omega
  · intro t ht
    unfold walk at *
    omega

theorem path_bad : ¬ IsPricePath 6 2 (fun _ => 2) := by
  rintro ⟨_, _, _, t, ht⟩
  norm_num at ht

theorem settlement_ok : settleTime 6 walk = 2 := by
  let A := {t | walk t = 0 ∨ walk t = (6 : ℕ)}
  have h : 2 ∈ A := Or.inl rfl
  refine le_antisymm (Nat.sInf_le h) ?_
  have ht : walk (sInf A) = 0 ∨ walk (sInf A) = (6 : ℕ) := Nat.sInf_mem ⟨2, h⟩
  change 2 ≤ sInf A
  unfold walk at ht
  omega

theorem settlement_bad : settleTime 6 walk ≠ 1 := by simp [settlement_ok]

theorem reference_ok : reference 2 walk 1 = 2 := by decide

theorem reference_bad : reference 2 walk 1 ≠ 1 := by decide

theorem count_ok : moveCount 6 2 walk = 1 := by
  rw [moveCount, settlement_ok]
  decide

theorem count_bad : moveCount 6 2 walk ≠ 2 := by simp [count_ok]

theorem fine_count : moveCount 6 1 walk = 2 := by
  rw [moveCount, settlement_ok]
  decide

theorem law_ok : IsPriceLaw 6 2 law := by
  refine ⟨inferInstanceAs (IsProbabilityMeasure (Measure.dirac walk)), ?_⟩
  simpa [law, ae_dirac_eq] using path_ok

theorem law_bad : ¬ IsPriceLaw 6 1 law := by
  intro h
  have h' : IsPricePath 6 1 walk := by simpa [law, ae_dirac_eq] using h.2
  exact (by decide : walk 0 ≠ (1 : ℕ)) h'.1

theorem mean_ok : HasMeanCount 6 2 1 law := by
  exact ⟨integrable_dirac (by simp), by simp [law, count_ok]⟩

theorem mean_bad : ¬ HasMeanCount 6 2 2 law := by
  intro h
  have h2 := h.2
  norm_num [law, count_ok] at h2

theorem one_ok : law ∈ lawsWithMean 6 2 2 1 := ⟨law_ok, mean_ok⟩

theorem one_bad : law ∉ lawsWithMean 6 2 2 2 := fun h => mean_bad h.2

theorem fine_mean : HasMeanCount 6 1 2 law :=
  ⟨integrable_dirac (by simp), by simp [law, fine_count]⟩

theorem many_ok : law ∈ lawsWithMeans 6 2 scales means := by
  refine ⟨law_ok, ?_⟩
  intro i
  fin_cases i
  · exact fine_mean
  · exact mean_ok

theorem many_bad : law ∉ lawsWithMeans 6 2 scales (fun _ => 2) :=
  fun h => mean_bad (h.2 1)

theorem gap_ok : ∀ i, gap 6 2 scales means i = 0 := by
  intro i
  fin_cases i <;> norm_num [gap, scales, means, Fin.ext_iff]

theorem gap_bad : ¬ 0 ≤ gap 6 2 scales (fun _ => 1) 0 := by
  norm_num [gap, scales]

/-- The constant unit long position, including at inception. -/
def long : Rule where
  seedLaw := Measure.dirac 0
  isProbability := inferInstance
  position := fun _ _ _ => 1
  measurable_position := fun _ => measurable_const
  abs_position_le := fun _ _ _ => by simp

/-- Staying flat regardless of seed or path. -/
def flat : Rule where
  seedLaw := Measure.dirac 0
  isProbability := inferInstance
  position := fun _ _ _ => 0
  measurable_position := fun _ => measurable_const
  abs_position_le := fun _ _ _ => by simp

theorem rule_ok : ∃ H : Rule, H.position 0 0 (fun _ => 2) = 1 := ⟨long, rfl⟩

theorem rule_bad : ¬ ∃ H : Rule, H.position 0 0 (fun _ => 2) = 2 := by
  rintro ⟨H, h⟩
  have h' := H.abs_position_le 0 0 (fun _ => 2)
  norm_num [h] at h'

theorem holding_ok : holding long 0 walk 0 = 1 := rfl

theorem holding_bad : holding long 0 walk 0 ≠ 0 := one_ne_zero

theorem previous_ok : prevHolding long 0 walk 0 = 0 := rfl

theorem previous_bad : prevHolding long 0 walk 1 ≠ 0 := one_ne_zero

theorem follows_ok : FollowsReferences scales (fun _ _ => 1) long := by
  intro s ω
  simp [holding, long]

theorem follows_bad : ¬ FollowsReferences scales (fun _ _ => 0) long :=
  fun h => one_ne_zero (h 0 walk).1

theorem profit_ok : profit 6 2 long 0 walk = -4 := by
  norm_num [profit, settlement_ok, Finset.sum_range_succ, holding, long, prevHolding, walk]

theorem profit_bad : profit 6 2 long 0 walk ≠ -2 := by norm_num [profit_ok]

theorem extended_ok : extendedMean (Measure.dirac (0 : ℝ)) (fun x => x) = 0 := by
  simp [extendedMean]

theorem extended_bad : extendedMean (Measure.dirac (0 : ℝ)) (fun x => x) ≠ 1 := by
  simp [extended_ok]

theorem defined_ok : HasExtendedMean (Measure.dirac (0 : ℝ)) (fun x => x) := by
  simp [HasExtendedMean]

theorem defined_bad : ¬ HasExtendedMean
    ((⊤ : ENNReal) • Measure.dirac (1 : ℝ) + (⊤ : ENNReal) • Measure.dirac (-1 : ℝ))
    (fun x => x) := by
  simp [HasExtendedMean, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]

theorem flat_profit (N : ℕ) (c s : ℝ) (ω : ℕ → ℤ) : profit N c flat s ω = 0 := by
  apply Finset.sum_eq_zero
  intro t _
  cases t <;> simp [prevHolding, holding, flat]

theorem expected_ok (N : ℕ) (c : ℝ) (Q : Measure (ℕ → ℤ)) :
    expectedProfit N c flat Q = 0 := by
  simp [expectedProfit, extendedMean, flat_profit]

theorem expected_bad : expectedProfit 6 2 flat law ≠ 1 := by simp [expected_ok]

theorem flat_defined (N : ℕ) (c : ℝ) (Q : Measure (ℕ → ℤ)) :
    HasExtendedMean (flat.seedLaw.prod Q) (fun a => profit N c flat a.1 a.2) := by
  simp [HasExtendedMean, flat_profit]

theorem cap_ok : CapsEveryRule 6 2 law 0 := by
  intro H _
  have hp (s : ℝ) : profit 6 2 H s walk ≤ 0 := by
    norm_num [profit, settlement_ok, Finset.sum_range_succ, prevHolding, walk]
    linarith [neg_le_abs (holding H s walk 0),
      neg_le_abs (holding H s walk 1 - holding H s walk 0),
      abs_nonneg (holding H s walk 1 - holding H s walk 0)]
  have hw : ∀ᵐ a ∂H.seedLaw.prod law, a.2 = walk :=
    Measure.quasiMeasurePreserving_snd.ae (show ∀ᵐ ω ∂law, ω = walk by simp [law, ae_dirac_eq])
  have hz : (fun a : ℝ × (ℕ → ℤ) => ENNReal.ofReal (profit 6 2 H a.1 a.2))
      =ᵐ[H.seedLaw.prod law] fun _ => 0 := by
    filter_upwards [hw] with a ha
    rw [ha, ENNReal.ofReal_eq_zero.mpr (hp _)]
  unfold expectedProfit extendedMean
  rw [lintegral_congr_ae hz, lintegral_zero, EReal.coe_ennreal_zero, EReal.sub_nonpos]
  exact EReal.coe_ennreal_nonneg _

theorem cap_bad : ¬ CapsEveryRule 6 2 law ⊥ := by
  intro h
  have h' := h flat (flat_defined _ _ _)
  simp [expected_ok] at h'

/-- Both value tests use the same worst-case law and flat rule. -/
theorem zero_value (S : Set (Measure (ℕ → ℤ))) (h : law ∈ S) :
    guaranteedValue 6 2 S = 0 := by
  apply le_antisymm
  · refine iSup_le fun H => iSup_le fun hH => ?_
    exact iInf_le_of_le law (iInf_le_of_le h (cap_ok H (hH law h)))
  · refine le_iSup_of_le flat (le_iSup_of_le (fun Q _ => flat_defined 6 2 Q) ?_)
    exact le_iInf fun Q => le_iInf fun _ => (expected_ok _ _ _).ge

theorem value_ok : guaranteedValue 6 2 (lawsWithMean 6 2 2 1) = 0 := zero_value _ one_ok

theorem value_bad : guaranteedValue 6 2 (lawsWithMean 6 2 2 1) ≠ 1 := by simp [value_ok]

theorem joint_ok : jointValue 6 2 1 2 2 2 1 = 0 := zero_value _ ⟨one_ok, fine_mean⟩

theorem joint_bad : jointValue 6 2 1 2 2 2 1 ≠ 1 := by simp [joint_ok]


/-! ## A flow on the two edges of the walk, with cost parameter zero -/

/-- A copy in the graph with two references. -/
abbrev Node := (Fin (1 + 1) → ℤ) × ℝ

/-- The starting copy. -/
def start : Node := (fun _ => 2, 2)

/-- The first tick updates only the fine reference. -/
def mid : Node := (fun i => if i = 0 then 1 else 2, 1)

/-- Both references change at settlement. -/
def stop : Node := (fun _ => 0, 0)

theorem next_ok : nextReferences scales start.1 1 = mid.1 := by
  funext i
  fin_cases i <;> decide

theorem next_bad : nextReferences scales start.1 1 ≠ stop.1 := by
  intro h
  exact (by decide : nextReferences scales start.1 1 0 ≠ stop.1 0) (congrFun h 0)

theorem move_ok : IsMove 6 scales start.1 mid.1 :=
  ⟨by decide, Or.inr next_ok.symm⟩

theorem last_move : IsMove 6 scales mid.1 stop.1 := by
  refine ⟨by decide, Or.inr ?_⟩
  funext i
  fin_cases i <;> decide

theorem move_bad : ¬ IsMove 6 scales stop.1 mid.1 :=
  fun h => (by decide : ¬ 0 < stop.1 0) h.1.1

open scoped Classical

theorem initial_vertex : start.1 ∈ vertices 6 2 scales := by
  apply Finset.mem_filter.mpr
  exact ⟨Fintype.mem_piFinset.mpr fun _ => Finset.mem_Icc.mpr (by norm_num [start]), .refl⟩

theorem vertices_ok : mid.1 ∈ vertices 6 2 scales := by
  apply Finset.mem_filter.mpr
  refine ⟨Fintype.mem_piFinset.mpr ?_, .single move_ok⟩
  intro i
  fin_cases i <;> exact Finset.mem_Icc.mpr (by decide)

theorem terminal_vertex : stop.1 ∈ vertices 6 2 scales := by
  apply Finset.mem_filter.mpr
  exact ⟨Fintype.mem_piFinset.mpr fun _ => Finset.mem_Icc.mpr (by norm_num [stop]),
    (Relation.ReflTransGen.single move_ok).tail last_move⟩

theorem vertices_bad : (fun _ => (7 : ℤ)) ∉ vertices 6 2 scales := by
  intro h
  have h' := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp h).1 0)
  norm_num at h'

theorem list_ok : (1 : ℝ) ∈ priceList 6 0 := by
  apply Finset.mem_union.mpr
  exact Or.inr (Finset.mem_image.mpr ⟨1, Finset.mem_Ioo.mpr (by decide), by simp⟩)

theorem list_bad : (-1 : ℝ) ∉ priceList 6 0 := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · rcases Finset.mem_union.mp h with h | h
    · norm_num at h
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
      linarith [Nat.cast_nonneg (α := ℝ) j]
  · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    linarith [Nat.cast_nonneg (α := ℝ) j]

theorem labels_ok : (1 : ℝ) ∈ labels 6 0 mid.1 := by
  norm_num [labels, mid, list_ok]

theorem labels_bad : (2 : ℝ) ∉ labels 6 0 mid.1 := by
  norm_num [labels, mid]

theorem start_copy : start ∈ copies 6 2 scales 0 := by
  have hl : (2 : ℝ) ∈ priceList 6 0 := Finset.mem_union.mpr
    (Or.inr (Finset.mem_image.mpr ⟨2, Finset.mem_Ioo.mpr (by decide), by simp⟩))
  exact Finset.mem_biUnion.mpr ⟨_, initial_vertex, Finset.mem_image.mpr
    ⟨2, by norm_num [labels, start, hl], rfl⟩⟩

theorem copies_ok : mid ∈ copies 6 2 scales 0 :=
  Finset.mem_biUnion.mpr ⟨_, vertices_ok, Finset.mem_image.mpr ⟨1, labels_ok, rfl⟩⟩

theorem stop_copy : stop ∈ copies 6 2 scales 0 :=
  Finset.mem_biUnion.mpr ⟨_, terminal_vertex, Finset.mem_image.mpr
    ⟨0, by norm_num [labels, stop], rfl⟩⟩

theorem copies_bad : (mid.1, (2 : ℝ)) ∉ copies 6 2 scales 0 := by
  intro h
  obtain ⟨v, _, h'⟩ := Finset.mem_biUnion.mp h
  obtain ⟨s, hs, he⟩ := Finset.mem_image.mp h'
  cases Prod.mk.inj he with
  | intro hv ht => exact labels_bad (hv ▸ ht ▸ hs)

theorem edges_ok : (start, mid) ∈ edges 6 2 scales 0 :=
  Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨start_copy, copies_ok⟩, move_ok⟩

theorem final_edge : (mid, stop) ∈ edges 6 2 scales 0 :=
  Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨copies_ok, stop_copy⟩, last_move⟩

theorem edges_bad : (stop, mid) ∉ edges 6 2 scales 0 :=
  fun h => move_bad (Finset.mem_filter.mp h).2

/-- One unit passes down each edge. -/
def flow (e : Node × Node) : ℝ :=
  (if e = (start, mid) then 1 else 0) + (if e = (mid, stop) then 1 else 0)

/-- All mass starts at the initial copy. -/
def mass (u : Node) : ℝ := if u = start then 1 else 0

private theorem distinct : start ≠ mid :=
  fun h => (by decide : start.1 0 ≠ mid.1 0) (congrArg (fun u : Node => u.1 0) h)

/-- Reduce the global sums without enumerating other reachable states. -/
private theorem sum_flow (s : Finset (Node × Node)) :
    ∑ e ∈ s, flow e =
      (if (start, mid) ∈ s then 1 else 0) + (if (mid, stop) ∈ s then 1 else 0) := by
  simp only [flow, Finset.sum_add_distrib, Finset.sum_ite_eq']

theorem flow_ok : IsFlow 6 2 scales 0 flow mass := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e _
    unfold flow
    split_ifs <;> norm_num
  · intro u _
    unfold mass
    split <;> norm_num
  · intro u _ h
    exact ite_eq_right (fun hu => h (congrArg Prod.fst hu))
  · simp [mass, Finset.sum_ite_eq', start_copy]
  · intro u _ hu _
    have hs : stop ≠ u := fun h => (by decide : ¬ 0 < stop.1 0) (h.symm ▸ hu)
    rw [sum_flow, sum_flow]
    simp only [Finset.mem_filter, edges_ok, final_edge, true_and, hs, ite_false, mass]
    by_cases h : start = u
    · subst u
      simp
    · simp [h, Ne.symm h]

theorem flow_bad : ¬ IsFlow 6 2 scales 0 flow (fun _ => 0) := by
  intro h
  simpa using h.2.2.2.1

theorem reachable_ok : IsReachableFlow 6 2 scales 0 flow mass := by
  intro e _ he
  refine ⟨start, start_copy, by simp [mass], ?_⟩
  by_cases h : e = (start, mid)
  · subst e
    exact .refl
  by_cases h' : e = (mid, stop)
  · subst e
    exact .single ⟨edges_ok, by simp [flow, distinct]⟩
  simp [flow, h, h'] at he

theorem reachable_bad : ¬ IsReachableFlow 6 2 scales 0 flow (fun _ => 0) := by
  intro h
  obtain ⟨_, _, h', _⟩ := h _ edges_ok (by simp [flow, distinct])
  exact lt_irrefl _ h'

theorem flow_count_ok : ∀ i, flowCount 6 2 scales 0 flow i = means i := by
  intro i
  rw [flowCount, sum_flow]
  simp only [Finset.mem_filter, edges_ok, final_edge, true_and]
  fin_cases i <;> norm_num [start, mid, stop, means]

theorem flow_count_bad : flowCount 6 2 scales 0 flow 1 ≠ 2 := by
  norm_num [flow_count_ok, means]

theorem flow_cost_ok : flowCost 6 2 scales 0 flow = 2 := by
  have drift (u : Node) : (∑ e ∈ edges 6 2 scales 0 with e.1 = u,
      (e.2.2 - e.1.2) * flow e) =
      (if start = u then -1 else 0) + (if mid = u then -1 else 0) := by
    simp only [flow, mul_add, mul_ite, mul_zero, mul_one, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_filter, edges_ok, final_edge, true_and]
    congr 1 <;> apply ite_congr rfl <;> norm_num [mid, start, stop]
  have point (u : Node) :
      |(if start = u then (-1 : ℝ) else 0) + (if mid = u then -1 else 0)| =
      (if start = u then (1 : ℝ) else 0) + (if mid = u then 1 else 0) := by
    split_ifs <;> norm_num
  unfold flowCost
  simp only [drift, point, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_filter,
    start_copy, copies_ok, true_and]
  norm_num [start, mid]

theorem flow_cost_bad : flowCost 6 2 scales 0 flow ≠ 0 := by norm_num [flow_cost_ok]

theorem costs_ok : 2 ∈ programCosts 6 2 scales 0 means :=
  ⟨flow, mass, flow_ok, flow_count_ok, flow_cost_ok⟩

theorem costs_bad : -1 ∉ programCosts 6 2 scales 0 means := by
  rintro ⟨f, _, _, _, hf⟩
  have h : 0 ≤ flowCost 6 2 scales 0 f := Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

theorem totals_ok : 2 ∈ relaxedTotals 6 2 scales 0 (fun _ => 1) 2 := by
  refine ⟨flow, mass, flow_ok, ?_, flow_cost_ok.le, ?_⟩
  · intro i
    fin_cases i
    exact flow_count_ok 1
  · rw [sum_flow]
    norm_num [edges_ok, final_edge]

theorem totals_bad : -1 ∉ relaxedTotals 6 2 scales 0 (fun _ => 1) 2 := by
  rintro ⟨f, _, hf, _, _, he⟩
  have h := Finset.sum_nonneg hf.1
  linarith


/-! ## The envelope and boundary for the eight-tick example -/

private theorem indices : Finset.Ico 1 (8 : ℕ) = {1, 2, 3, 4, 5, 6, 7} := by decide

theorem ramp_ok : ramp 8 1 8 4 0 = 3 := by
  rw [ramp, indices]
  norm_num [Finset.fold_insert, Finset.fold_singleton, max_def]

theorem ramp_half : ramp 8 1 8 4 (1 / 2) = 1 / 2 := by
  rw [ramp, indices]
  norm_num [Finset.fold_insert, Finset.fold_singleton, max_def]

theorem ramp_bad : ramp 8 1 8 4 (1 / 2) ≠ 0 := by norm_num [ramp_half]

theorem cutoff_ok : cutoff 8 1 8 4 = 2 / 3 := by
  rw [cutoff, indices]
  norm_num [Finset.fold_insert, Finset.fold_singleton, max_def]

theorem cutoff_bad : cutoff 8 1 8 4 ≠ 1 / 2 := by norm_num [cutoff_ok]

theorem boundary_ok : coarseBoundary 8 3 1 1 8 4 0 = 3 / 2 := by
  norm_num [coarseBoundary, ramp_ok]

theorem boundary_bad : coarseBoundary 8 3 1 1 8 4 0 ≠ 1 := by norm_num [boundary_ok]

theorem outer_ok : outerPosition 24 1 8 3 7 = -(1 / 3) := by
  norm_num [outerPosition, min_def]

theorem outer_right : outerPosition 24 1 8 3 19 = 1 := by
  norm_num [outerPosition]

theorem outer_bad : outerPosition 24 1 8 3 12 ≠ 1 := by
  norm_num [outerPosition]


/-! ## Witnesses in theorem binder order -/

theorem nonnegative_gaps : ∀ i, 0 ≤ gap 6 2 scales means i :=
  fun i => (gap_ok i).ge

theorem feasible_means_iff_nonvacuous :
    ∃ (L N x : ℕ) (d : Fin (L + 1) → ℕ), ∃ _ : IsGrid N x d,
    ∃ _ : Fin (L + 1) → ℝ, True :=
  ⟨1, 6, 2, scales, grid_ok, means, trivial⟩

theorem value_eq_linear_program_nonvacuous :
    ∃ (L N x : ℕ) (d : Fin (L + 1) → ℕ), ∃ _ : IsGrid N x d,
    ∃ c : ℝ, ∃ _ : 0 ≤ c, ∃ m : Fin (L + 1) → ℝ, ∃ _ : ∀ i, 0 ≤ gap N x d m i, True :=
  ⟨1, 6, 2, scales, grid_ok, 2, by norm_num, means, nonnegative_gaps, trivial⟩

theorem program_size_nonvacuous :
    ∃ (L N x : ℕ) (d : Fin (L + 1) → ℕ) (c : ℝ),
    ∃ _ : IsGrid N x d, ∃ _ : 0 ≤ c, True :=
  ⟨1, 6, 2, scales, 0, grid_ok, le_rfl, trivial⟩

theorem value_max_affine_nonvacuous :
    ∃ (L N x : ℕ) (d : Fin (L + 1) → ℕ), ∃ _ : IsGrid N x d,
    ∃ c : ℝ, ∃ _ : 0 ≤ c, True :=
  ⟨1, 6, 2, scales, grid_ok, 2, by norm_num, trivial⟩

theorem optimal_reference_rule_nonvacuous :
    ∃ (L N x : ℕ) (d : Fin (L + 1) → ℕ), ∃ _ : IsGrid N x d,
    ∃ c : ℝ, ∃ _ : 0 ≤ c, ∃ m : Fin (L + 1) → ℝ, ∃ _ : ∀ i, 0 ≤ gap N x d m i, True :=
  value_eq_linear_program_nonvacuous

theorem integrable_value_eq_nonvacuous :
    ∃ (L N x : ℕ) (d : Fin (L + 1) → ℕ), ∃ _ : IsGrid N x d,
    ∃ c : ℝ, ∃ _ : 0 ≤ c, ∃ m : Fin (L + 1) → ℝ, ∃ _ : ∀ i, 0 ≤ gap N x d m i, True :=
  value_eq_linear_program_nonvacuous

theorem attaining_law_iff_nonvacuous :
    ∃ (L N x : ℕ) (d : Fin (L + 1) → ℕ), ∃ _ : IsGrid N x d,
    ∃ c : ℝ, ∃ _ : 0 ≤ c, ∃ m : Fin (L + 1) → ℝ, ∃ _ : ∀ i, 0 ≤ gap N x d m i, True :=
  value_eq_linear_program_nonvacuous

theorem nearly_attaining_law_nonvacuous :
    ∃ (L N x : ℕ) (d : Fin (L + 1) → ℕ), ∃ _ : IsGrid N x d,
    ∃ c : ℝ, ∃ _ : 0 ≤ c, ∃ m : Fin (L + 1) → ℝ, ∃ _ : ∀ i, 0 ≤ gap N x d m i,
    ∃ ε : ℝ, ∃ _ : 0 < ε, True :=
  ⟨1, 6, 2, scales, grid_ok, 2, by norm_num, means, nonnegative_gaps, 1, one_pos, trivial⟩

theorem value_along_gap_ray_nonvacuous :
    ∃ (L N x : ℕ) (d : Fin (L + 1) → ℕ), ∃ _ : IsGrid N x d,
    ∃ c : ℝ, ∃ _ : 0 ≤ c, ∃ m w : Fin (L + 1) → ℝ, ∃ _ : ∀ i, 0 ≤ gap N x d m i,
    ∃ _ : ∀ i, gap N x d m i ≤ gap N x d (m + w) i, True := by
  refine ⟨1, 6, 2, scales, grid_ok, 0, le_rfl, means, means, nonnegative_gaps, ?_, trivial⟩
  intro i
  rw [gap_ok]
  fin_cases i <;> norm_num [gap, means, scales, Fin.ext_iff]

theorem extra_count_improves_iff_nonvacuous :
    ∃ (L N x : ℕ) (d : Fin (L + 2) → ℕ), ∃ _ : IsGrid N x d,
    ∃ c : ℝ, ∃ _ : 0 ≤ c, ∃ m : Fin (L + 1) → ℝ,
    ∃ _ : ∀ i, 0 ≤ gap N x (fun j : Fin (L + 1) => d j.succ) m i, True := by
  refine ⟨0, 6, 2, scales, grid_ok, 0, le_rfl, fun _ => 1, ?_, trivial⟩
  intro i
  fin_cases i
  norm_num [gap, scales]

theorem joint_move_count_threshold_nonvacuous :
    ∃ (n p k h : ℕ) (c μ ν : ℝ), ∃ _ : 3 ≤ n, ∃ _ : 2 ≤ p, ∃ _ : 0 < k,
    ∃ _ : k < n, ∃ _ : 1 ≤ h, ∃ _ : ((p * h : ℕ) : ℝ) ≤ 2 * c,
    ∃ _ : ((min k (n - k) : ℕ) : ℝ) ≤ μ, ∃ _ : (p : ℝ) * μ ≤ ν,
    ∃ _ : (p : ℝ) * (k * ((n : ℝ) - k)) ≤ μ, True := by
  refine ⟨3, 8, 1, 1, 4, 16, 128, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> norm_num

theorem example_tail_nonvacuous : ∃ ν : ℝ, ∃ _ : 388 / 3 ≤ ν, True :=
  ⟨388 / 3, le_rfl, trivial⟩

theorem outer_rule_guarantee_nonvacuous :
    ∃ (n p k h j : ℕ) (c : ℝ), ∃ _ : 3 ≤ n, ∃ _ : 0 < k, ∃ _ : k < n,
    ∃ _ : 1 ≤ h, ∃ _ : 1 ≤ j, ∃ _ : j < p, ∃ _ : 0 ≤ c, True := by
  refine ⟨3, 8, 1, 1, 3, 4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> norm_num

theorem two_scale_attaining_laws_nonvacuous :
    ∃ (n p k h : ℕ) (c μ ν : ℝ), ∃ _ : 3 ≤ n, ∃ _ : 2 ≤ p, ∃ _ : 0 < k,
    ∃ _ : k < n, ∃ _ : 1 ≤ h, ∃ _ : ((p * h : ℕ) : ℝ) ≤ 2 * c,
    ∃ _ : ((min k (n - k) : ℕ) : ℝ) ≤ μ, ∃ _ : (p : ℝ) * μ ≤ ν, True := by
  refine ⟨3, 8, 1, 1, 4, 16, 129, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> norm_num

end

end CoarseMoveCountTradeableVolatilitySynthesis.Sanity
