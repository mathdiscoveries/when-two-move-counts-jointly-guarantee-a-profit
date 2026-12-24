# A sharp joint profit threshold for two price movement counts that separately guarantee zero

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

A price starts at an integer strictly between 0 and N and moves by one tick at a time until it first
reaches 0 or N. A trader knows nothing about its law except the average numbers of moves on one or
more nested price grids. How much expected profit can the trader guarantee?

A move on the grid of spacing d is counted each time the price visits a multiple of d other than the
last one it visited. The trader starts flat, may trade at once, holds at most one unit long or short,
pays a cost c ≥ 0 per unit traded and settles for free. The guaranteed value is the largest expected
profit that one trading rule secures against every price law with the given finite means. A rule may
use the price history and an independent random seed.

## Two counts can guarantee a profit when each alone guarantees nothing

Take integers n ≥ 3, p ≥ 2, h ≥ 1 and 0 < k < n, spacings h and d = ph, the start kd and the upper
end N = nd. Let ν and μ be the means of the counts at spacings h and d. Feasible pairs are those with
μ ≥ min(k, n − k) and ν ≥ pμ. Put f = (ν − pμ)/2 and F = k(n − k), and suppose c ≥ d/2.

- For μ ≥ pF the value of the pair is
  R(f) = max(0, max over 1 ≤ j < p of d − h − c − (j − 1)h/2 − (h + 2c)f/j),
  while each mean alone has the value zero.
- In this range the pair has a positive value exactly when f is below an explicit cutoff f_*, and
  f_* > 0 exactly when c < d − h.
- For c ≤ d − h and f ≤ f_*, the value is R(f) exactly when μ ≥ B(f) for an explicit boundary B, and
  it is larger below the boundary.

For example, let N = 24, let the start be 8 and the cost 4 ticks, and use the spacings 1 and 8. With
an average of 16 moves of eight ticks, an average of 128 single ticks guarantees 3 ticks, and 129
guarantee half a tick. At μ = 16 we have f = (ν − 128)/2. For j = 1 through 7 the j-th line
is positive exactly when f < j(7 − j)/18. The largest of these cutoffs is 2/3, at j = 3 and j = 4.
Thus the joint value is zero for every ν ≥ 388/3, including equality. Each of the means 16, 128
and 129 alone guarantees nothing.

## What is proved

`Challenge.lean` states 14 theorems, and the library proves all of them. The first ten concern a
family of one or more spacings, at least two in the tenth, each a proper divisor of the next. The
largest spacing divides the start x and N, and N is at least three times that spacing (`IsGrid`).
Every cost c ≥ 0 is allowed there. The gap at a spacing s with next larger spacing s' is the mean
count at s minus s'/s times the mean count at s'. At the largest spacing D it is the mean count minus
the smaller of x/D and (N − x)/D. Means are called feasible if some price law has them.

The table follows `comparator.json` in order. Prefix each name with
`CoarseMoveCountTradeableVolatilitySynthesis.` to obtain its fully qualified declaration.
This is the namespace specified in `formalization.yaml` under `alignment`.

| Theorem | Result |
|---|---|
| `feasible_means_iff` | The means that some price law has are those with all gaps nonnegative. |
| `value_eq_linear_program` | At feasible means the value is the finest spacing times the minimum of an explicit finite linear program. |
| `program_size` | The program has O(M⁴) variables and constraints, where M is N divided by the finest spacing. One constant serves all grids and costs. |
| `value_max_affine` | For a fixed grid and cost, the value is a maximum of finitely many affine functions of the feasible means. |
| `optimal_reference_rule` | At feasible means some deterministic rule attains the value. Its profit is integrable under every law with these means. It trades only at the start and at moves of the finest grid, and uses the last visited multiples and the position held. |
| `integrable_value_eq` | At feasible means the value does not change if only rules with integrable profit under every allowed law are admitted. |
| `nearly_attaining_law` | For each ε > 0 one price law with exactly the given feasible means and a finite expected settlement time bounds every rule by the value plus ε. |
| `attaining_law_iff` | One price law with the given means bounds every rule by the value itself exactly when the program has an optimal flow in which every positive edge is reachable along positive edges from a state with positive initial mass. If there is such a law, there is one with a finite expected settlement time. |
| `value_along_gap_ray` | Along a ray that starts at feasible means and on which no gap decreases, the value is bounded exactly when the gaps at spacings larger than 2c stay fixed. Then it is nonincreasing and eventually constant. Otherwise it is eventually affine with a positive slope. |
| `extra_count_improves_iff` | Given feasible means at the other spacings, a feasible mean at a new finest spacing h raises the value exactly when it lies outside an interval read off the linear program. For spacing ratio p and second mean m₂, the endpoints satisfy p m₂ ≤ lower ≤ p² m₂ ≤ upper. The upper end is infinite exactly when 2c ≥ h. |
| `joint_move_count_threshold` | The results on two spacings above, the zero values for f ≥ f_*, μ ≥ B(f_*), c ≤ d − h and for c ≥ d − h, μ ≥ F, and the joint values in the example. |
| `example_single_counts` | In the example each of the three means alone has the value zero. |
| `outer_rule_guarantee` | At every cost c ≥ 0, for each 1 ≤ j < p, an explicit rule has an integrable profit and expects at least the j-th line of R under every law with the two means. |
| `two_scale_attaining_laws` | Under the hypotheses for each stated equality to R(f) or zero, a law with finite expected settlement time bounds all rules by that value. Each single-count market has its own law. |

The exact statements are in `Challenge.lean`, and [the result](sources/target.md) states them in
ordinary notation. [The guide](lean-proof.md) follows [the written proof](sources/proof.md) and says
where Lean argues differently.
[The scope note](BARRIERS.md) explains how the objects are represented.

## Files

- `Challenge.lean` holds the definitions and the 14 statements, with placeholder proofs.
- `Solution.lean` imports the library, which proves the same statements.
- `CoarseMoveCountTradeableVolatilitySynthesis/Defs.lean` holds the definitions of the library, and
  `Main.lean` in the same folder gives an overview of its modules.
- `CoarseMoveCountTradeableVolatilitySynthesis/Sanity.lean` tests the definitions on small examples
  and gives inputs that satisfy the hypotheses of the theorems.
- `CoarseMoveCountTradeableVolatilitySynthesis/Verify.lean` prints the axioms of the 14 theorems and
  of the other public theorems of the library. The 847 queries cover the proved library, including 104 tests and witnesses. The 17 audited claims split the worked example into joint and single-count claims. The comparison list contains 14 theorems and no definitions.

## Checking the package

The toolchain in `lean-toolchain` is `leanprover/lean4:v4.35.0`. The Mathlib tag v4.35.0 in
`lakefile.toml` resolves in `lake-manifest.json` to `56a005855ea17e0b0958f73ec801ae140b0a1679`.
The abbreviated revision `56a005855ea1` is the first twelve characters of that same commit.
The local receipt binds the toolchain, Lake configuration and package manifest by SHA-256.
To check the revision and all three files against that receipt from the package root, run

```sh
python3 - <<'PYTHON'
import hashlib, json
from pathlib import Path

receipt = json.loads(Path('CoarseMoveCountTradeableVolatilitySynthesis/receipt.json').read_text())
assert receipt['status'] == 'PASS'
for name in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json'):
    digest = hashlib.sha256(Path(name).read_bytes()).hexdigest()
    assert digest == receipt['config_sha256'][name], name
assert Path('lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.35.0'
packages = json.loads(Path('lake-manifest.json').read_text())['packages']
mathlib = next(p for p in packages if p['name'] == 'mathlib')
assert mathlib['inputRev'] == 'v4.35.0'
assert mathlib['rev'] == '56a005855ea17e0b0958f73ec801ae140b0a1679'
assert mathlib['rev'][:12] == '56a005855ea1'
assert receipt['kernel_audit']['spec_comparator_theorems_checked'] == 14
print(mathlib['inputRev'], mathlib['rev'], '14 local theorem comparisons recorded')
PYTHON
```

Of the 847 axiom reports in `CoarseMoveCountTradeableVolatilitySynthesis/axioms.out`, 825 list
all three permitted axioms (`propext`, `Classical.choice` and `Quot.sound`), 11 list only
`propext` and `Quot.sound`, seven list only `propext` and four list none.
These reports concern the proved library.

The 38 definitions and structures declared in `Challenge.lean` describe the mathematical objects.
The local kernel audit in `CoarseMoveCountTradeableVolatilitySynthesis/receipt.json` records
48 definition comparisons. The list in `comparator.json` selects only the 14 theorems.
No definition receives separate comparison credit.

```sh
lake exe cache get
lake build
lake build CoarseMoveCountTradeableVolatilitySynthesis.Verify
```

## Prior Work and Antecedents

The [literature search](sources/litsearch.md) found the following related work. No theorem of these
papers is used as a hypothesis. Entry C8 in that log uses the PDF address of arXiv:1802.01219.
Entry C10 gives the short title of arXiv:0912.4533. The list below includes the subtitle.

- *[Continuous-time trading and emergence of volatility](https://arxiv.org/abs/0712.1483)* (`arXiv:0712.1483`, first posted 2007). Theorem 1 on the variation exponent of a price path. It has a single vanishing grid and no trading cost.
- *[Robust Hedging with Proportional Transaction Costs](https://arxiv.org/abs/1302.0590)* (`arXiv:1302.0590`, first posted 2013). Theorem 2.1, a duality for superreplication with proportional costs over approximate martingale laws with given option prices.
- *[Belief Movement, Uncertainty Reduction, and Rational Updating](https://doi.org/10.1093/qje/qjaa043)* (`doi:10.1093/qje/qjaa043`). Proposition 1, the identity between expected movement and expected uncertainty reduction for a martingale of beliefs.
- Abernethy, Bartlett, Frongillo and Wibisono (2013), *[How to Hedge an Option Against an Adversary: Black-Scholes Pricing is Minimax Optimal](https://proceedings.neurips.cc/paper_files/paper/2013/hash/ffeed84c7cb1ae7bf4ec4bd78275bb98-Abstract.html)* (NeurIPS 2013). Theorem 1, the limit of a hedging game against price moves with a bounded sum of squares. It has no trading cost.
- *[Multistep Bayesian strategy in coin-tossing games and its application to asset trading games in continuous time](https://arxiv.org/abs/0802.4311)* (`arXiv:0802.4311`, first posted 2008). Lemma 4.1 on upward steps of two nested grids with ratio two, in a game without costs.
- *[Dynamic Grid Trading Strategy: From Zero Expectation to Market Outperformance](https://arxiv.org/abs/2506.11921)* (`arXiv:2506.11921`, first posted 2025). Claim 2, zero expected profit of a grid strategy on a fair walk without fees.
- *[Consistent Price Systems under Model Uncertainty](https://arxiv.org/abs/1408.5510)* (`arXiv:1408.5510`, first posted 2014). Theorem 2.6, an equivalence between a no-arbitrage condition and the existence of consistent price systems.
- *[A game-theoretic derivation of the √dt effect](https://arxiv.org/abs/1802.01219)* (`arXiv:1802.01219`, first posted 2018). Theorems 3 and 4 on game-theoretic probabilities given a bound on the sum of squared increments at one scale.
- *[Model-free Analysis of Dynamic Trading Strategies](https://arxiv.org/abs/2011.02870)* (`arXiv:2011.02870`, first posted 2020). Pathwise formulas for the number of trades and the realized profit of given rules, by excursions of a fixed size.
- *[Truncated Variation, Upward Truncated Variation and Downward Truncated Variation of Brownian Motion with Drift - their Characteristics and Applications](https://arxiv.org/abs/0912.4533)* (`arXiv:0912.4533`, first posted 2009). Upward truncated variation as a bound on the return of any trading with a flat commission, for Brownian motion with drift.
- *[Frictional martingale optimal transport and robust hedging](https://arxiv.org/abs/2510.08182)* (`arXiv:2510.08182`, first posted 2025). Theorem 2.1, a strong duality with frictions under marginal constraints.
- *[Consistent price systems and superhedging under model uncertainty with transaction costs and short-sale constraints](https://arxiv.org/abs/2608.21873)* (`arXiv:2608.21873`, first posted 2026). Superhedging duality on finite trees by separation and linear programming duality.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
