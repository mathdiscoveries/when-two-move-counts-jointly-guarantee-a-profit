# Guide to the Lean argument

This page goes through [the written proof](sources/proof.md) in order and names the Lean theorem
for each step. `Replaced` means that Lean reaches the same conclusion in another way, which the
row describes. The library imported by `Solution.lean` proves all 14 statements. The copies in `Challenge.lean` contain placeholders.

The notation is that of [the target](sources/target.md). Lean indexes the scales from zero, so
`d 0` is the finest spacing h. File names are relative to
`CoarseMoveCountTradeableVolatilitySynthesis`.

## Where the compared theorems are proved

| Theorem | File |
|---|---|
| `feasible_means_iff` | Feasibility.lean |
| `program_size` | Size.lean |
| `value_eq_linear_program`, `value_max_affine`, `optimal_reference_rule`, `integrable_value_eq` | ProgramValue.lean |
| `nearly_attaining_law` | Approximation.lean |
| `attaining_law_iff` | Attaining.lean |
| `value_along_gap_ray` | Ray.lean |
| `extra_count_improves_iff` | Extra.lean |
| `outer_rule_guarantee` | OuterRule.lean |
| `example_single_counts` | TwoScale.lean |
| `joint_move_count_threshold`, `two_scale_attaining_laws` | Threshold.lean |

## Nets

Most upper bounds are stated for nets (Net.lean). A net is a finitely supported nonnegative flow on
arcs between labeled reference vectors, with initial masses. Its labels are any real numbers in the
band, exact at settlement, and need not come from the price list. `CostLe F b` says that the total
absolute drift of the net `F` is at most `b`. `Attain N x d c m v` (Attain.lean) says that one price law
with means `m` and finite expected settlement time bounds every rule by `v`.

## §1. Reduction to the finest scale

| Written proof | Lean |
|---|---|
| Projection of tick paths to the reference graph | `IsGrid.vertex`, `IsGrid.changed` and `IsGrid.same_reference` in Projection.lean. `record_count` in Moves.lean recovers every count from the list of moves of the finest reference. |
| A rule on the graph is held between finest moves, and its tick profit is h times the unit-step profit | `list_profit` in Moves.lean, for the rules given by a function of the list of moves. |
| Absolute bound of this profit by h(1 + 2g) times the finest count | Replaced. `FollowsReferences.upper` and `LP.Support.path_lower` bound the profit of the optimal rule from above and below by affine functions of the counts. `LP.Support.expected` concludes that it is integrable. |
| Shadow-price inequality (3), with an independent seed | Replaced for the price laws of finite chains, the only ones for which it is used. `Occupation.Walk.Shadow.cap` bounds every rule with a defined expected profit by the sum, over the states, of the expected visits times the absolute conditional drift of the shadow price. |
| Lift from unit steps to ticks by trials with a fair exit | Replaced. The net is refined before a law is built. `Net.IsNet.refine` puts a corridor of p smaller steps in place of each arc. `Net.CostLe.refine` multiplies the cost bound by p, `Net.count_refine` keeps the old counts, and `Net.steps_refine` gives p² small steps for each old one. `Net.law` uses one such refinement, with p = h. |

## §2. Feasibility and size

| Written proof | Lean |
|---|---|
| Necessity of nonnegative gaps | `Prefix.nested` and `Prefix.displacement` in Paths.lean, then `IsGrid.necessary`. |
| Straight paths and round trips to an interior neighbor | `IsGrid.neighbor`, `IsGrid.trip`, `IsGrid.trips` and `IsGrid.excursion_path` in Trips.lean. |
| Randomizing the numbers of trips between adjacent integers | Replaced. `IsGrid.single_gap` mixes a straight exit with one path that makes sufficiently many trips, and `IsGrid.realize_sum` combines the gaps by averaging laws. `IsGrid.realize` gives a law with integrable settlement time. |
| At most M² interior reference vectors | Replaced. `vertex_near` places each reference less than one spacing from the price, so the price and one bit for each scale determine the vector. `vertex_bound` gives at most 4M² vectors, terminal ones included. |
| Labels, edges and the size O(M⁴) | `labels_bound` (at most 4M labels), `edge_bound` and `program_size`. |
| A path law gives a flow, and the minimum exists by compactness | Replaced. `LP.best_support` in Program.lean gives a feasible point with least objective at all feasible means, by elimination of the variables and without compactness. |
| The total flow is the finest mean | Used inside the proof of `mem_relaxed` in Extra.lean. |

## §3. The trader

| Written proof | Lean |
|---|---|
| Linear programming duality and attainment, system (4) | Replaced. `LP.Described.columns` eliminates the flow variables one at a time, and `LP.system_iff` identifies the remaining system with the epigraph of the program. `LP.Support.start`, `LP.Support.terminal`, `LP.Support.drift` and `LP.Support.edge` read inequalities as in (4) off a supporting form. `LP.best_support` chooses a form that attains the minimum. |
| Inequality (5) by finite minimax and breakpoints | Replaced by `LP.Support.action` in Policy.lean, a case distinction without minimax. If keeping the position fails, some successor label lies outside the band, and the position taken from the label at that end of the band pays for the trade. |
| Choice of the new position, summation along the path, expectation | `LP.Support.select`, `LP.Support.trader`, `LP.Support.accounts`, `LP.Support.path_lower`, `LP.Support.expected` and `program_guarantee`. The rule is a function of the references and the position held. |
| The argument on finite history trees | Not needed, because §5 is replaced. |

## §4. Realizing flow values

| Written proof | Lean |
|---|---|
| A reachable flow is realized by a finite chain, which is absorbed and has the prescribed expected edge counts | `Occupation.Balance.hasSum` identifies the expected visits. `Occupation.Chain.terminal_sum` and `Occupation.Walk.finite_time` give absorption and a finite mean time. `Net.IsNet.tick_law` realizes a reachable net with finest scale 1 and initial mass one at the start, and `Net.law` does so for every finest scale. |
| Separation of the unreachable part and its strong connectivity | `Net.IsNet.closed`, `Net.IsNet.filter` and `Net.CostLe.split` split the net and its cost. `Net.IsNet.back` shows that in a circulation every positive path can be traversed back, and `Net.IsNet.inside` that a circulation does not meet settlement. |
| Local representation of all gaps | Replaced. `Net.local_gap` is one inequality for two nested scales, and `Net.count_nested` sums it around a circulation. |
| Largest changed reference, connector path | `Net.changed` and `Net.unchanged` in LocalGap.lean. One connector serves both cases of the text. `IsGrid.visit` goes straight to a point, back to the start and then straight to a nearer endpoint. |
| Translation of a component | `Net.IsNet.shift`, `Net.CostLe.shift`, `Net.count_shift` and `Net.From.shift` in Shift.lean. |
| Auxiliary law with the same means, and the limit η → 0 | Replaced by adding one component at a time. `attach_connected` treats one component and `attach` all of them by induction. The means stay exact, and the bound rises by the cost of the component plus any chosen ε > 0. |
| Formula (1) | `net_attain` and `flow_attain` give the upper bound up to any ε > 0, `program_le_value` the lower one, and `value_eq_linear_program` both. |
| Simultaneous approximation | Replaced, and proved without the program. `Game.short_alternative` is a minimax alternative over the laws with finite expected settlement time, using compactness of the space of deterministic rules. `Game.lower_integrable` passes to all laws with the given means. `Game.cap_above` and `nearly_attaining_law` follow. |
| Sufficiency of the reachability test | `reachable_attain`. |

## §5. Necessity of the reachability test

The whole section is replaced. Lean works on the infinite tree of move lists at once, without
truncation, artificial payoffs or a diagonal limit.

| Written proof | Lean |
|---|---|
| Projection to the history tree | `record` in Moves.lean lists the moves of the finest reference up to settlement. `chance` in Prefixes.lean is the probability that the record starts with a given list, and `chance_balance` is the balance on the tree. |
| Tree programs, their limit and the tail bounds | Replaced. `bands_exist` in Bands.lean uses the Knaster–Tarski theorem to find shadow prices on the whole tree. They lie in the band and are exact at settlement, and their drift is positive only at the upper end of the band and negative only at the lower end. `Banded.gain` shows, along every record, that the position `follow` earns, after costs, the changes of the shadow price times the position. With `follow_drift` and `integral_along` its expected profit is the sum of the absolute drifts over the tree. |
| Use of the original price list | Replaced. `Net.spread` in Spread.lean moves each shadow price to the two neighboring listed labels without raising the bound on the absolute drift. |
| Merging, optimality and reachability | `Tree.flow` in Merge.lean merges the lists with equal references into a flow of the program with the same counts. All its positive edges are reachable and its objective is at most the total drift. `capped_flow` and `attaining_law_iff` conclude, also for laws of infinite expected settlement time. |

## §6. Geometry of the value and the corollary

| Written proof | Lean |
|---|---|
| Maximum of finitely many affine functions | `LP.minimum_forms` and `program_min_affine` for the program, `value_max_affine` for the value. |
| Change to gap coordinates | `gap_line` and `gap_sum` in Ray.lean. |
| Round trips of zero cost at scales d_j ≤ 2c | `Net.loop_net` in Loop.lean and `Attain.widen` in Ray.lean, for all such scales together. The label may be any number in the band at both ends of the trip. |
| Growth at scales d_j > 2c from an explicit rule | Replaced. `Net.IsNet.growth` proves the corresponding bound for the cost of a net, with a weaker constant, by the same quadratic function of the reference. `value_growth` applies it to an optimal flow. |
| Behavior along a ray | `eventually_affine` and `value_along_gap_ray`. |
| Corollary, lower bound v₀ for the full value | Not needed. `mem_relaxed` identifies the relaxed totals with the feasible means at which the full value is at most v₀. |
| Corollary, equality at p₁²m₂ by refinement | `refined_value`, up to any ε > 0, by one refinement of nets. The value at this mean is therefore at most v₀. |
| Corollary, the interval and its endpoints | `extra_count_improves_iff`. The upper endpoint uses `value_along_gap_ray` for 2c ≥ h and `value_growth` for 2c < h. |

## §7. Two trading bounds

| Written proof | Lean |
|---|---|
| Attempts and identity (6) for the outer rule | Replaced by an inequality. `Outer.Market.budget` in Retreat.lean bounds twice the clipped retreat, in ticks, by the travel at spacing h minus the travel at spacing d. |
| Profit (7) of the outer rule | `Outer.Market.profit_eq` in TickProfit.lean gives the exact profit. `Outer.Market.guarantee`, `outer_rule_guarantee` and `ramp_le_joint` give the guarantees. |
| Inner rule (8) and the combination of both rules | Replaced. No inner rule is built and (8) is not stated. `Net.tilt` in Attempts.lean is the combined position, multiplied by 2j + n − 2. `Net.cash_bound` checks one inequality on each arc of the reference graph by a case distinction over the steps of an attempt. |
| Bound (9) and strictness below B(f) | `combined_bound` in Combined.lean proves (9) at all feasible means for every index 1 ≤ j < p and every c ≥ 0, by summing over an optimal flow. `ramp_lt_joint` gives the strict inequality. |

## §8. Matching laws

The corner laws are replaced by one family of nets with two real parameters, the drift v that is left
on the last step and the offset e of the first shadow price. It covers the corners and the segments
between them. Prices are in units of h here, so g = c/h.

| Written proof | Lean |
|---|---|
| Corners of the envelope and its first zero | `ramp_pos_iff`, `ramp_eq_zero` and `cutoff_pos_iff` in Envelope.lean treat the sign of R. `returns_level`, `ramp_returns` and `cutoff_returns` in Ramp.lean express R and f_* by the expected number of returns in the outer corridors. |
| First steps, inner attempts and outer attempts | Replaced by the nets `Net.split`, `Net.link` and `Net.outer`, which make up `Net.family` in Family.lean. `Net.family_bal` proves the balance. `Net.family_drift` shows that the only drift is −v or v on the last step to settlement. |
| Straight final run from depth j, with an interpolated shadow | Replaced. In `Net.outer` the shadow price has zero drift up to the last step. Labels are given by their offsets from the starting multiple of p, measured outward. At outward depth l < p the larger offset is l + g, or p − v where that is smaller (`Net.deep`). |
| Absorption and finite duration | `Net.Piece.reach` proves reachability. Its hypotheses hold for the family by `Net.family_piece` and `Net.family_drift`. Finite duration then comes from `Net.law`. |
| The means from equality in (7) and (8) | Replaced by direct summation in `Net.family_moves` and `Net.family_steps`. |
| Corner means, last zero corner and mixtures of adjacent corners | Replaced. `returns_continuous` and the intermediate value theorem choose v for each 0 ≤ f ≤ f_*, and `offset_exists` chooses e and a number of round trips for each μ ≥ B(f). `ramp_attain` combines them. |

## §9. Extending the laws, single counts and the example

| Written proof | Lean |
|---|---|
| Round trips that raise the coarse mean, or the fine mean alone | `family_attain` in Matching.lean. The trips are circulations with real weights, so no mixture is needed. |
| Zero value for f ≥ f_* and for c ≥ d − h | `zero_attain` in Threshold.lean, with `Attain.costlier` for the higher cost. |
| B(f) ≤ dF/(2h) ≤ pF | `boundary_upper` in Envelope.lean and `boundary_le` in Threshold.lean. |
| Formula (2) and its attaining laws | `large_attain`, `joint_move_count_threshold` and `two_scale_attaining_laws`. |
| Laws with zero drift at one scale | Replaced. No separate one-scale law is built. For μ ≥ pF, `two_scale_attaining_laws` gets a law with E K_d = μ from the zero value at f = f_*, and a law with E K_h = ν from the zero value at the coarse mean (ν − 2f_*)/p. |
| Numerical example | `example_joint_values` in TwoScale.lean. The lower bounds are `example_guarantees`. The upper bounds come from explicit finite chains, `Three.law`, `HalfTick.law` and `Tail.law`. `example_single_counts` uses a family of chains on 32 states from Ladder.lean. |
