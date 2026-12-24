/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.EReal.Operations
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Trading against price laws with given mean move counts: the statements

This file imports only Mathlib. Sections 1 to 3 repeat the definitions of the library, and sections 4
to 6 state the results. The proofs here are placeholders.
-/

@[expose] public section

namespace CoarseMoveCountTradeableVolatilitySynthesis

open MeasureTheory

/-! ## 1. The market -/

/-- `ω` is a price path from `x`: it starts at `x`, moves up or down by one tick at each time at which
it is at neither `0` nor `N`, and does reach `0` or `N`. From then on the sequence is constant. That is
only a convention for writing the stopped path as an infinite sequence, since no trade or count uses
later times. -/
def IsPricePath (N x : ℕ) (ω : ℕ → ℤ) : Prop :=
  ω 0 = x ∧
  (∀ t, ω t ≠ 0 → ω t ≠ N → ω (t + 1) = ω t + 1 ∨ ω (t + 1) = ω t - 1) ∧
  (∀ t, (ω t = 0 ∨ ω t = N) → ω (t + 1) = ω t) ∧
  ∃ t, ω t = 0 ∨ ω t = N

/-- The settlement time `T`: the first time at which the price is `0` or `N`. (It is `0` by convention
on a sequence that never gets there. A price path always does.) -/
noncomputable def settleTime (N : ℕ) (ω : ℕ → ℤ) : ℕ :=
  sInf {t | ω t = 0 ∨ ω t = N}

/-- The reference at scale `d` after time `t`. It starts at the starting price, and each visit to a
multiple of `d` replaces it by that multiple. -/
def reference (d : ℕ) (ω : ℕ → ℤ) : ℕ → ℤ
  | 0 => ω 0
  | t + 1 => if (d : ℤ) ∣ ω (t + 1) then ω (t + 1) else reference d ω t

/-- The move count `K_d`: the number of changes of the reference at scale `d` up to and including
settlement. -/
noncomputable def moveCount (N d : ℕ) (ω : ℕ → ℤ) : ℕ :=
  ((Finset.range (settleTime N ω)).filter
    fun t => reference d ω (t + 1) ≠ reference d ω t).card

/-- `Q` is a price law: a probability measure on integer sequences under which almost every sequence
is a price path from `x`. In particular the settlement time is almost surely finite, but its mean may
be infinite. -/
def IsPriceLaw (N x : ℕ) (Q : Measure (ℕ → ℤ)) : Prop :=
  IsProbabilityMeasure Q ∧ ∀ᵐ ω ∂Q, IsPricePath N x ω

/-- The mean of `K_d` under `Q` exists, is finite and equals `m`. -/
def HasMeanCount (N d : ℕ) (m : ℝ) (Q : Measure (ℕ → ℤ)) : Prop :=
  Integrable (fun ω => (moveCount N d ω : ℝ)) Q ∧ ∫ ω, (moveCount N d ω : ℝ) ∂Q = m

/-- The price laws from `x` with `E K_d = m`, for one scale `d`. -/
def lawsWithMean (N x d : ℕ) (m : ℝ) : Set (Measure (ℕ → ℤ)) :=
  {Q | IsPriceLaw N x Q ∧ HasMeanCount N d m Q}

/-- The price laws from `x` with `E K_{d i} = m i` for every scale `d i` of a finite family. -/
def lawsWithMeans {L : ℕ} (N x : ℕ) (d : Fin (L + 1) → ℕ) (m : Fin (L + 1) → ℝ) :
    Set (Measure (ℕ → ℤ)) :=
  {Q | IsPriceLaw N x Q ∧ ∀ i, HasMeanCount N (d i) (m i) Q}

/-- A trading rule. The position `position t s η` at time `t` depends measurably on a random seed `s`
and on the prices `η 0, …, η t` seen so far, and it lies in `[-1, 1]`. The seed is a real number with
any probability law `seedLaw` that the trader picks. It is drawn independently of the price (see
`expectedProfit`). A rule without randomness is one whose position does not depend on `s`. -/
structure Rule where
  /-- The law of the seed. -/
  seedLaw : Measure ℝ
  /-- The law of the seed is a probability measure. -/
  isProbability : IsProbabilityMeasure seedLaw
  /-- The position at a time, given the seed and the prices up to that time. -/
  position : (t : ℕ) → ℝ → (Fin (t + 1) → ℤ) → ℝ
  /-- Each position is measurable in the seed and the prices. -/
  measurable_position : ∀ t, Measurable fun a : ℝ × (Fin (t + 1) → ℤ) => position t a.1 a.2
  /-- The position limits. -/
  abs_position_le : ∀ t s η, |position t s η| ≤ 1

/-- The position `H_t` of the rule `H` at time `t` for the seed `s` along the sequence `ω`. -/
def holding (H : Rule) (s : ℝ) (ω : ℕ → ℤ) (t : ℕ) : ℝ :=
  H.position t s fun i => ω i

/-- The position `H_{t-1}` held just before the trade at time `t`. It is `0` at time `0`, since the
trader starts flat. -/
def prevHolding (H : Rule) (s : ℝ) (ω : ℕ → ℤ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => holding H s ω t

/-- The profit in ticks, `∑_{t < T} (H_t (X_{t+1} - X_t) - c |H_t - H_{t-1}|)`. Every trade before
settlement, the opening trade at time `0` included, costs `c` per unit, and settlement is free. -/
noncomputable def profit (N : ℕ) (c : ℝ) (H : Rule) (s : ℝ) (ω : ℕ → ℤ) : ℝ :=
  ∑ t ∈ Finset.range (settleTime N ω),
    (holding H s ω t * ((ω (t + 1) : ℝ) - ω t) - c * |holding H s ω t - prevHolding H s ω t|)

/-- The extended mean of `f`: the integral of its positive part minus that of its negative part. -/
noncomputable def extendedMean {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ) : EReal :=
  ((∫⁻ a, ENNReal.ofReal (f a) ∂P : ENNReal) : EReal) -
    ((∫⁻ a, ENNReal.ofReal (-f a) ∂P : ENNReal) : EReal)

/-- The extended mean of `f` is defined: the positive part or the negative part has a finite
integral. -/
def HasExtendedMean {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ) : Prop :=
  ∫⁻ a, ENNReal.ofReal (f a) ∂P ≠ ⊤ ∨ ∫⁻ a, ENNReal.ofReal (-f a) ∂P ≠ ⊤

/-- The expected profit of the rule `H` under the price law `Q`. The mean is over the seed and the
price, which are independent. -/
noncomputable def expectedProfit (N : ℕ) (c : ℝ) (H : Rule) (Q : Measure (ℕ → ℤ)) : EReal :=
  extendedMean (H.seedLaw.prod Q) fun a => profit N c H a.1 a.2

/-- The largest expected profit that a rule can guarantee against every law in `𝒬`. The supremum is
over the rules whose expected profit is defined, possibly infinite, under every law in `𝒬`. -/
noncomputable def guaranteedValue (N : ℕ) (c : ℝ) (𝒬 : Set (Measure (ℕ → ℤ))) : EReal :=
  ⨆ (H : Rule) (_ : ∀ Q ∈ 𝒬, HasExtendedMean (H.seedLaw.prod Q) fun a => profit N c H a.1 a.2),
    ⨅ Q ∈ 𝒬, expectedProfit N c H Q

/-- The one law `Q` bounds every rule: no rule with a defined expected profit under `Q` expects more
than `v` under `Q`. -/
def CapsEveryRule (N : ℕ) (c : ℝ) (Q : Measure (ℕ → ℤ)) (v : EReal) : Prop :=
  ∀ H : Rule, HasExtendedMean (H.seedLaw.prod Q) (fun a => profit N c H a.1 a.2) →
    expectedProfit N c H Q ≤ v

/-- The rule `H` trades only at time `0` and when the reference at the finest scale `d 0` changes. Its
new position is then `g v l`, where `v` is the vector of current references and `l` the position held
so far. Such a rule does not use the seed. -/
def FollowsReferences {L : ℕ} (d : Fin (L + 1) → ℕ) (g : (Fin (L + 1) → ℤ) → ℝ → ℝ) (H : Rule) :
    Prop :=
  ∀ s ω, holding H s ω 0 = g (fun i => reference (d i) ω 0) 0 ∧
    ∀ t, holding H s ω (t + 1) =
      if reference (d 0) ω (t + 1) = reference (d 0) ω t then holding H s ω t
      else g (fun i => reference (d i) ω (t + 1)) (holding H s ω t)

/-- The scales `d 0 < d 1 < ⋯ < d L` are positive, each divides the next, the largest divides the
starting price `x` and the upper end `N`, the start is strictly between `0` and `N`, and the coarsest
grid has at least three steps. -/
structure IsGrid {L : ℕ} (N x : ℕ) (d : Fin (L + 1) → ℕ) : Prop where
  start_pos : 0 < x
  start_lt : x < N
  scale_pos : 0 < d 0
  strictMono : StrictMono d
  dvd_succ : ∀ i : Fin L, d i.castSucc ∣ d i.succ
  dvd_start : d (Fin.last L) ∣ x
  dvd_end : d (Fin.last L) ∣ N
  three_le : 3 ≤ N / d (Fin.last L)

/-- The gaps `z`. Below the last scale, `z i = m i - (d (i+1) / d i) m (i+1)`. At the last scale,
`z L = m L - min (k, n - k)` with `k = x / d L` and `n - k = (N - x) / d L`. -/
noncomputable def gap {L : ℕ} (N x : ℕ) (d : Fin (L + 1) → ℕ) (m : Fin (L + 1) → ℝ)
    (i : Fin (L + 1)) : ℝ :=
  if h : i.val < L then
    m i - (d ⟨i.val + 1, Nat.succ_lt_succ h⟩ : ℝ) / d i * m ⟨i.val + 1, Nat.succ_lt_succ h⟩
  else m i - (min (x / d i) ((N - x) / d i) : ℕ)

/-! ## 2. The finite linear program

Prices are counted here in units of the finest scale. The price runs over `0, …, M` and starts at `y`,
the scales are `q i` with `q 0 = 1`, and `g` is the cost. A copy is a pair `(v, s)` of a reference
vector `v`, whose entry `v 0` is the price, and a label `s`. -/

/-- The reference vector after the price moves to `r`: each reference becomes `r` if `r` is a multiple
of its scale, and otherwise stays. -/
def nextReferences {L : ℕ} (q : Fin (L + 1) → ℕ) (v : Fin (L + 1) → ℤ) (r : ℤ) : Fin (L + 1) → ℤ :=
  fun i => if (q i : ℤ) ∣ r then r else v i

/-- The original edges `v → w`: the price `v 0` is strictly between `0` and `M`, and `w` is the vector
after one step up or down. -/
def IsMove {L : ℕ} (M : ℕ) (q : Fin (L + 1) → ℕ) (v w : Fin (L + 1) → ℤ) : Prop :=
  (0 < v 0 ∧ v 0 < M) ∧ (w = nextReferences q v (v 0 + 1) ∨ w = nextReferences q v (v 0 - 1))

open scoped Classical in
/-- The vertices: the reference vectors that can be reached from `(y, …, y)`. For `0 < y < M` all
their entries lie in `[0, M]`, so the box only makes the set visibly finite. -/
noncomputable def vertices {L : ℕ} (M y : ℕ) (q : Fin (L + 1) → ℕ) : Finset (Fin (L + 1) → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (0 : ℤ) M).filter
    fun v => Relation.ReflTransGen (IsMove M q) (fun _ => (y : ℤ)) v

/-- The list of labels `{0, M} ∪ {j - g, j + g : 1 ≤ j < M}`. -/
noncomputable def priceList (M : ℕ) (g : ℝ) : Finset ℝ :=
  {0, (M : ℝ)} ∪ (Finset.Ioo 0 M).image (fun j : ℕ => (j : ℝ) - g) ∪
    (Finset.Ioo 0 M).image (fun j : ℕ => (j : ℝ) + g)

/-- The labels at the vertex `v`. If the price `v 0` is strictly between `0` and `M`, they are the
members of the price list within `g` of it. At a terminal vertex the only label is the price. -/
noncomputable def labels {L : ℕ} (M : ℕ) (g : ℝ) (v : Fin (L + 1) → ℤ) : Finset ℝ :=
  if 0 < v 0 ∧ v 0 < M then
    (priceList M g).filter fun s => (v 0 : ℝ) - g ≤ s ∧ s ≤ (v 0 : ℝ) + g
  else {(v 0 : ℝ)}

/-- The copies `(v, s)`: a vertex with one of its labels. -/
noncomputable def copies {L : ℕ} (M y : ℕ) (q : Fin (L + 1) → ℕ) (g : ℝ) :
    Finset ((Fin (L + 1) → ℤ) × ℝ) :=
  (vertices M y q).biUnion fun v => (labels M g v).image fun s => (v, s)

open scoped Classical in
/-- The directed edges of the program: every copy of `v` is joined to every copy of `w` whenever
`v → w` is an original edge. The two moves from `v` lead to different prices, so a pair of copies has
at most one edge. -/
noncomputable def edges {L : ℕ} (M y : ℕ) (q : Fin (L + 1) → ℕ) (g : ℝ) :
    Finset (((Fin (L + 1) → ℤ) × ℝ) × ((Fin (L + 1) → ℤ) × ℝ)) :=
  (copies M y q g ×ˢ copies M y q g).filter fun e => IsMove M q e.1.1 e.2.1

/-- `f` is a flow from the starting distribution `α`. The flow is nonnegative on the edges, `α` is a
probability vector on the copies of the starting vertex `(y, …, y)`, and at every nonterminal copy the
outflow minus the inflow is `α`. -/
def IsFlow {L : ℕ} (M y : ℕ) (q : Fin (L + 1) → ℕ) (g : ℝ)
    (f : ((Fin (L + 1) → ℤ) × ℝ) × ((Fin (L + 1) → ℤ) × ℝ) → ℝ) (α : (Fin (L + 1) → ℤ) × ℝ → ℝ) :
    Prop :=
  (∀ e ∈ edges M y q g, 0 ≤ f e) ∧
  (∀ u ∈ copies M y q g, 0 ≤ α u) ∧
  (∀ u ∈ copies M y q g, u.1 ≠ (fun _ => (y : ℤ)) → α u = 0) ∧
  ∑ u ∈ copies M y q g, α u = 1 ∧
  ∀ u ∈ copies M y q g, 0 < u.1 0 → u.1 0 < (M : ℤ) →
    ∑ e ∈ edges M y q g with e.1 = u, f e - ∑ e ∈ edges M y q g with e.2 = u, f e = α u

/-- The count of the flow `f` at scale `i`: the total flow on the edges that change the reference
`i`. -/
noncomputable def flowCount {L : ℕ} (M y : ℕ) (q : Fin (L + 1) → ℕ) (g : ℝ)
    (f : ((Fin (L + 1) → ℤ) × ℝ) × ((Fin (L + 1) → ℤ) × ℝ) → ℝ) (i : Fin (L + 1)) : ℝ :=
  ∑ e ∈ edges M y q g with e.1.1 i ≠ e.2.1 i, f e

/-- The objective of the program: the sum over the nonterminal copies `u` of
`|∑ (t - s) f(e)|`, where `e` runs over the edges out of `u = (v, s)` and `t` is the label at the other
end of `e`. -/
noncomputable def flowCost {L : ℕ} (M y : ℕ) (q : Fin (L + 1) → ℕ) (g : ℝ)
    (f : ((Fin (L + 1) → ℤ) × ℝ) × ((Fin (L + 1) → ℤ) × ℝ) → ℝ) : ℝ :=
  ∑ u ∈ copies M y q g with 0 < u.1 0 ∧ u.1 0 < (M : ℤ),
    |∑ e ∈ edges M y q g with e.1 = u, (e.2.2 - e.1.2) * f e|

/-- The objective values of the feasible points of the program with the counts `m`. -/
def programCosts {L : ℕ} (M y : ℕ) (q : Fin (L + 1) → ℕ) (g : ℝ) (m : Fin (L + 1) → ℝ) : Set ℝ :=
  {J | ∃ f α, IsFlow M y q g f α ∧ (∀ i, flowCount M y q g f i = m i) ∧ flowCost M y q g f = J}

/-- Every edge with positive flow starts at a copy that can be reached along edges with positive flow
from a copy with positive initial mass. -/
def IsReachableFlow {L : ℕ} (M y : ℕ) (q : Fin (L + 1) → ℕ) (g : ℝ)
    (f : ((Fin (L + 1) → ℤ) × ℝ) × ((Fin (L + 1) → ℤ) × ℝ) → ℝ) (α : (Fin (L + 1) → ℤ) × ℝ → ℝ) :
    Prop :=
  ∀ e ∈ edges M y q g, 0 < f e → ∃ u ∈ copies M y q g, 0 < α u ∧
    Relation.ReflTransGen (fun a b => (a, b) ∈ edges M y q g ∧ 0 < f (a, b)) u e.1

/-- The total flows `∑ f(e)` of the system used in the corollary: the counts at all scales but the
finest are `m`, the count at the finest scale is free, and the objective is at most `v`. -/
def relaxedTotals {L : ℕ} (M y : ℕ) (q : Fin (L + 2) → ℕ) (g : ℝ) (m : Fin (L + 1) → ℝ) (v : ℝ) :
    Set ℝ :=
  {τ | ∃ f α, IsFlow M y q g f α ∧ (∀ i : Fin (L + 1), flowCount M y q g f i.succ = m i) ∧
    flowCost M y q g f ≤ v ∧ ∑ e ∈ edges M y q g, f e = τ}

/-! ## 3. Closed formulas for two scales -/

/-- The value `V(ν, μ)` for two scales `h` and `d` with `E K_h = ν` and `E K_d = μ`. -/
noncomputable def jointValue (N x h d : ℕ) (c ν μ : ℝ) : EReal :=
  guaranteedValue N c {Q | Q ∈ lawsWithMean N x d μ ∧ HasMeanCount N h ν Q}

/-- `R(f) = max {0, max_{1 ≤ j < p} (b - (j - 1) h / 2 - C f / j)}` with `b = d - h - c` and
`C = h + 2 c`. -/
noncomputable def ramp (p : ℕ) (h d c f : ℝ) : ℝ :=
  (Finset.Ico 1 p).fold max 0 fun j : ℕ =>
    d - h - c - ((j : ℝ) - 1) * h / 2 - (h + 2 * c) * f / j

/-- `f_* = max {0, max_{1 ≤ j < p} (j / C) (b - (j - 1) h / 2)}` with `b = d - h - c` and
`C = h + 2 c`. -/
noncomputable def cutoff (p : ℕ) (h d c : ℝ) : ℝ :=
  (Finset.Ico 1 p).fold max 0 fun j : ℕ =>
    (j : ℝ) * (d - h - c - ((j : ℝ) - 1) * h / 2) / (h + 2 * c)

/-- `B(f) = (d F - c D - 2 b - (n - 2) R(f)) / (d - 2 b)` with `F = k (n - k)`, `D = |n - 2 k|` and
`b = d - h - c`. -/
noncomputable def coarseBoundary (p : ℕ) (n k h d c f : ℝ) : ℝ :=
  (d * (k * (n - k)) - c * |n - 2 * k| - 2 * (d - h - c) - (n - 2) * ramp p h d c f) /
    (d - 2 * (d - h - c))

/-- The position of the outer rule with index `j` at the finest reference `s`. It is
`-min (1, (d - s) / (j h))` for `s ≤ d`, `min (1, (s - N + d) / (j h))` for `s ≥ N - d`, and `0`
elsewhere. (For `N ≥ 3 d` the two ranges are disjoint.) -/
noncomputable def outerPosition (N h d j : ℕ) (s : ℤ) : ℝ :=
  if s ≤ d then -min 1 (((d : ℝ) - s) / (j * h))
  else if (N : ℤ) - d ≤ s then min 1 (((s : ℝ) - N + d) / (j * h))
  else 0

/-! ## 4. Theorem 1: one finite linear program for the whole joint value -/

/-- The feasible region is exactly `z ≥ 0`: some price law has the means `m` if and only if every gap
is nonnegative. -/
theorem feasible_means_iff {L N x : ℕ} {d : Fin (L + 1) → ℕ} (hd : IsGrid N x d)
    (m : Fin (L + 1) → ℝ) :
    (lawsWithMeans N x d m).Nonempty ↔ ∀ i, 0 ≤ gap N x d m i := by
  sorry

/-- Formula (1). For every cost `c ≥ 0` and all means with nonnegative gaps, the linear program in
units of the finest scale `d 0` has a minimum `w`, and the guaranteed value is `d 0 * w`. -/
theorem value_eq_linear_program {L N x : ℕ} {d : Fin (L + 1) → ℕ} (hd : IsGrid N x d) {c : ℝ}
    (hc : 0 ≤ c) {m : Fin (L + 1) → ℝ} (hm : ∀ i, 0 ≤ gap N x d m i) :
    ∃ w : ℝ,
      IsLeast (programCosts (N / d 0) (x / d 0) (fun i => d i / d 0) (c / d 0) m) w ∧
      guaranteedValue N c (lawsWithMeans N x d m) = ((d 0 * w : ℝ) : EReal) := by
  sorry

/-- The program has `O(M ^ 4)` variables and constraints, where `M = N / d 0`, with one constant for
all grids, numbers of scales and costs. The variables are the edge flows, the masses on the starting
copies and one upper bound for the absolute value at each nonterminal copy. The constraints are the
signs of the flows and masses, the total mass, the balance at each nonterminal copy, one count for each
scale and two inequalities for each absolute value. -/
theorem program_size :
    ∃ C : ℕ, ∀ (L N x : ℕ) (d : Fin (L + 1) → ℕ) (c : ℝ), IsGrid N x d → 0 ≤ c →
      let M := N / d 0
      let q : Fin (L + 1) → ℕ := fun i => d i / d 0
      let E := (edges M (x / d 0) q (c / d 0)).card
      let A := ((copies M (x / d 0) q (c / d 0)).filter
        fun u => u.1 = fun _ => ((x / d 0 : ℕ) : ℤ)).card
      let U := ((copies M (x / d 0) q (c / d 0)).filter
        fun u => 0 < u.1 0 ∧ u.1 0 < (M : ℤ)).card
      E + A + U ≤ C * M ^ 4 ∧ (E + A) + 1 + U + (L + 1) + 2 * U ≤ C * M ^ 4 := by
  sorry

/-- For a fixed grid and cost, the value is the maximum of finitely many affine functions of the means
on the whole feasible region. -/
theorem value_max_affine {L N x : ℕ} {d : Fin (L + 1) → ℕ} (hd : IsGrid N x d) {c : ℝ}
    (hc : 0 ≤ c) :
    ∃ (A : Finset ((Fin (L + 1) → ℝ) × ℝ)) (hA : A.Nonempty), ∀ m : Fin (L + 1) → ℝ,
      (∀ i, 0 ≤ gap N x d m i) →
        guaranteedValue N c (lawsWithMeans N x d m) =
          ((A.sup' hA fun a => ∑ i, a.1 i * m i + a.2 : ℝ) : EReal) := by
  sorry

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
  sorry

/-- Requiring integrable profits under every allowed law gives the same value. -/
theorem integrable_value_eq {L N x : ℕ} {d : Fin (L + 1) → ℕ} (hd : IsGrid N x d) {c : ℝ}
    (hc : 0 ≤ c) {m : Fin (L + 1) → ℝ} (hm : ∀ i, 0 ≤ gap N x d m i) :
    (⨆ (H : Rule) (_ : ∀ Q ∈ lawsWithMeans N x d m,
        Integrable (fun a : ℝ × (ℕ → ℤ) => profit N c H a.1 a.2) (H.seedLaw.prod Q)),
      ⨅ Q ∈ lawsWithMeans N x d m, expectedProfit N c H Q) =
      guaranteedValue N c (lawsWithMeans N x d m) := by
  sorry

/-- For each `ε > 0` one price law with exactly the means `m` and a finite expected settlement time
bounds the expected profit of every rule by the value plus `ε`. -/
theorem nearly_attaining_law {L N x : ℕ} {d : Fin (L + 1) → ℕ} (hd : IsGrid N x d) {c : ℝ}
    (hc : 0 ≤ c) {m : Fin (L + 1) → ℝ} (hm : ∀ i, 0 ≤ gap N x d m i) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q ∈ lawsWithMeans N x d m, Integrable (fun ω => (settleTime N ω : ℝ)) Q ∧
      CapsEveryRule N c Q (guaranteedValue N c (lawsWithMeans N x d m) + (ε : EReal)) := by
  sorry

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
  sorry

/-- The value along a ray on which no gap decreases. The means are `m + t w` for `t ≥ 0`, and since the
gaps are affine in the means, they are `z + t u` with `z` the gaps of `m` and `z + u` those of `m + w`.
The value stays bounded if and only if `u i = 0` for every scale `d i > 2 c`. In that case it is
nonincreasing and eventually constant. Otherwise it is eventually affine with a positive slope. -/
theorem value_along_gap_ray {L N x : ℕ} {d : Fin (L + 1) → ℕ} (hd : IsGrid N x d) {c : ℝ}
    (hc : 0 ≤ c) {m w : Fin (L + 1) → ℝ} (hm : ∀ i, 0 ≤ gap N x d m i)
    (hw : ∀ i, gap N x d m i ≤ gap N x d (m + w) i) :
    let V : ℝ → EReal := fun t => guaranteedValue N c (lawsWithMeans N x d (m + t • w))
    ((∃ b : ℝ, ∀ t, 0 ≤ t → V t ≤ (b : EReal)) ↔
      ∀ i, 2 * c < d i → gap N x d (m + w) i = gap N x d m i) ∧
    ((∀ i, 2 * c < d i → gap N x d (m + w) i = gap N x d m i) →
      (∀ s t, 0 ≤ s → s ≤ t → V t ≤ V s) ∧ ∃ t₀, 0 ≤ t₀ ∧ ∀ t, t₀ ≤ t → V t = V t₀) ∧
    ((¬ ∀ i, 2 * c < d i → gap N x d (m + w) i = gap N x d m i) →
      ∃ t₀ a b : ℝ, 0 ≤ t₀ ∧ 0 < a ∧ ∀ t, t₀ ≤ t → V t = ((a * t + b : ℝ) : EReal)) := by
  sorry

/-! ## 5. The corollary: exactly when an extra count helps -/

/-- Fix at least two scales and means `m` that are feasible for all scales but the finest. Let `v₀` be
the value for those scales alone, and let `lo` and `hi` be the minimum and the supremum of the total
flow in the full program when the count at the finest scale is free and the objective is at most
`v₀ / d 0`. Then `v₀ / d 0 = v₀ / h` is that bound in units of the finest scale `h = d 0`. For every
feasible mean `m₁` at the finest scale, knowing it strictly raises the value if and only if `m₁` is
outside `[lo, hi]`. Moreover `p m₂ ≤ lo ≤ p² m₂ ≤ hi` with `p = d 1 / d 0` and `m₂ = m 0`, and `hi = ∞`
if and only if `2 c ≥ h`. -/
theorem extra_count_improves_iff {L N x : ℕ} {d : Fin (L + 2) → ℕ} (hd : IsGrid N x d) {c : ℝ}
    (hc : 0 ≤ c) {m : Fin (L + 1) → ℝ}
    (hm : ∀ i, 0 ≤ gap N x (fun j : Fin (L + 1) => d j.succ) m i) :
    ∃ v₀ lo : ℝ, ∃ hi : EReal,
      guaranteedValue N c (lawsWithMeans N x (fun j : Fin (L + 1) => d j.succ) m) = (v₀ : EReal) ∧
      IsLeast (relaxedTotals (N / d 0) (x / d 0) (fun i => d i / d 0) (c / d 0) m (v₀ / d 0)) lo ∧
      IsLUB ((fun τ : ℝ => (τ : EReal)) ''
        relaxedTotals (N / d 0) (x / d 0) (fun i => d i / d 0) (c / d 0) m (v₀ / d 0)) hi ∧
      (∀ m₁ : ℝ, (∀ i, 0 ≤ gap N x d (Fin.cons m₁ m : Fin (L + 2) → ℝ) i) →
        ((v₀ : EReal) <
            guaranteedValue N c (lawsWithMeans N x d (Fin.cons m₁ m : Fin (L + 2) → ℝ)) ↔
          ¬ (lo ≤ m₁ ∧ (m₁ : EReal) ≤ hi))) ∧
      (d 1 : ℝ) / d 0 * m 0 ≤ lo ∧ lo ≤ ((d 1 : ℝ) / d 0) ^ 2 * m 0 ∧
      ((((d 1 : ℝ) / d 0) ^ 2 * m 0 : ℝ) : EReal) ≤ hi ∧
      (hi = ⊤ ↔ (d 0 : ℝ) ≤ 2 * c) := by
  sorry

/-! ## 6. Theorem 2: sharp joint profit at or above the half-step cost -/

/-- The sharp joint threshold and the worked example. The grid has `n ≥ 3` coarse steps of `d = p h`
ticks with `p ≥ 2` and `h ≥ 1`, the price starts at `x = k d` with `0 < k < n`, the cost is at least
`d / 2`, and the means `μ = E K_d ≥ min (k, n - k)` and `ν = E K_h ≥ p μ` are any feasible ones. Write
`F = k (n - k)`, `f = (ν - p μ) / 2` and `t = f_*`.

* For `μ ≥ p F` the value is `R(f)`. It is positive exactly for `f < t`, and `t > 0` exactly for
  `c < d - h`. Either mean alone gives the value zero.
* For `c ≤ d - h` and `f ≤ t`, the value is `R(f)` if and only if `μ ≥ B(f)`, and for `μ < B(f)` it is
  larger.
* For `c ≤ d - h`, `f ≥ t` and `μ ≥ B(t)` the value is zero.
* For `c ≥ d - h` and `μ ≥ F` the value is zero.

In the example `N = 24`, `x = 8`, `h = 1`, `d = 8`, `c = 4` and `μ = 16`. The value is `3` for
`ν = 128`, it is `1 / 2` for `ν = 129`, and it is `0` for every `ν ≥ 388 / 3`. -/
theorem joint_move_count_threshold :
    (∀ (n p k h : ℕ) (c μ ν : ℝ), 3 ≤ n → 2 ≤ p → 0 < k → k < n → 1 ≤ h →
      let d := p * h
      let N := n * d
      let x := k * d
      let F := (k : ℝ) * ((n : ℝ) - k)
      let f := (ν - (p : ℝ) * μ) / 2
      let t := cutoff p h d c
      let B := coarseBoundary p n k h d c
      let V := jointValue N x h d c ν μ
      let R : EReal := (ramp p h d c f : ℝ)
      (d : ℝ) ≤ 2 * c → ((min k (n - k) : ℕ) : ℝ) ≤ μ → (p : ℝ) * μ ≤ ν →
      ((p : ℝ) * F ≤ μ → V = R ∧ (0 < V ↔ f < t) ∧ (0 < t ↔ c < (d : ℝ) - h) ∧
        guaranteedValue N c (lawsWithMean N x d μ) = 0 ∧
        guaranteedValue N c (lawsWithMean N x h ν) = 0) ∧
      (c ≤ (d : ℝ) - h → f ≤ t → (V = R ↔ B f ≤ μ) ∧ (μ < B f → R < V)) ∧
      (c ≤ (d : ℝ) - h → t ≤ f → B t ≤ μ → V = 0) ∧
      ((d : ℝ) - h ≤ c → F ≤ μ → V = 0)) ∧
    (jointValue 24 8 1 8 4 128 16 = 3 ∧ jointValue 24 8 1 8 4 129 16 = ((1 / 2 : ℝ) : EReal) ∧
      ∀ ν : ℝ, 388 / 3 ≤ ν → jointValue 24 8 1 8 4 ν 16 = 0) := by
  sorry

/-- In the example each of the three means used gives the value zero on its own. -/
theorem example_single_counts :
    guaranteedValue 24 4 (lawsWithMean 24 8 8 16) = 0 ∧
    guaranteedValue 24 4 (lawsWithMean 24 8 1 128) = 0 ∧
    guaranteedValue 24 4 (lawsWithMean 24 8 1 129) = 0 := by
  sorry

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
  sorry

/-- Every equality in Theorem 2 is attained by one price law with a finite expected settlement time,
which bounds the expected profit of every rule by the value. The setting is that of
`joint_move_count_threshold`. The four parts are the value `R(f)` for `μ ≥ p F` or for `c ≤ d - h`,
`f ≤ f_*`, `μ ≥ B(f)`; the value `0` for `c ≤ d - h`, `f ≥ f_*`, `μ ≥ B(f_*)`; the value `0` for
`c ≥ d - h`, `μ ≥ F`; and the value `0` for either mean alone when `μ ≥ p F`. -/
theorem two_scale_attaining_laws {n p k h : ℕ} {c μ ν : ℝ} (hn : 3 ≤ n) (hp : 2 ≤ p) (hk : 0 < k)
    (hkn : k < n) (hh : 1 ≤ h) (hc : ((p * h : ℕ) : ℝ) ≤ 2 * c)
    (hμ : ((min k (n - k) : ℕ) : ℝ) ≤ μ) (hν : (p : ℝ) * μ ≤ ν) :
    let d := p * h
    let N := n * d
    let x := k * d
    let F := (k : ℝ) * ((n : ℝ) - k)
    let f := (ν - (p : ℝ) * μ) / 2
    let t := cutoff p h d c
    let B := coarseBoundary p n k h d c
    ((p : ℝ) * F ≤ μ ∨ (c ≤ (d : ℝ) - h ∧ f ≤ t ∧ B f ≤ μ) →
      ∃ Q ∈ lawsWithMean N x d μ, HasMeanCount N h ν Q ∧
        Integrable (fun ω => (settleTime N ω : ℝ)) Q ∧
        CapsEveryRule N c Q ((ramp p h d c f : ℝ) : EReal)) ∧
    ((c ≤ (d : ℝ) - h ∧ t ≤ f ∧ B t ≤ μ) ∨ ((d : ℝ) - h ≤ c ∧ F ≤ μ) →
      ∃ Q ∈ lawsWithMean N x d μ, HasMeanCount N h ν Q ∧
        Integrable (fun ω => (settleTime N ω : ℝ)) Q ∧ CapsEveryRule N c Q 0) ∧
    ((p : ℝ) * F ≤ μ →
      (∃ Q ∈ lawsWithMean N x d μ,
        Integrable (fun ω => (settleTime N ω : ℝ)) Q ∧ CapsEveryRule N c Q 0) ∧
      ∃ Q ∈ lawsWithMean N x h ν,
        Integrable (fun ω => (settleTime N ω : ℝ)) Q ∧ CapsEveryRule N c Q 0) := by
  sorry

end CoarseMoveCountTradeableVolatilitySynthesis
