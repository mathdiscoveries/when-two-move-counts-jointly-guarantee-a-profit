# Search log

> This package omits the external script described here.

Claim: A sharp joint profit threshold for two price movement counts that separately guarantee zero
Pod: coarse-move-count-tradeable-volatility-synthesis; role: novelty.
Written with the external script (the literature-search skill).

## Restatements

### Original (mathematical finance)
Nearest-neighbour price path on {0..N} from x, stopped at 0 or N. K_h and K_d count successive changes of the last visited multiple of h and of d=ph (p>=2). Only the exact means E K_h=nu, E K_d=mu are known. Holdings lie in [-1,1], cost c per unit traded, free settlement. V(nu,mu)=sup over rules, inf over laws, of expected profit. Claim: for c>=d/2, mu>=pF, V=R(f) with f=(nu-p mu)/2, and either mean alone gives zero.

### A. Martingale optimal transport / approximate martingales (probability)
By minimax, V is the least "tradeable drift" over laws Q with two prescribed expected upcrossing-type counts. Zero value means that a process within c of the price (a shadow price or consistent price system) is a Q-martingale, or a limit of such laws. The claim gives the exact L1-type distance from this set under two linear moment constraints E K_h=nu, E K_d=mu. Quantifiers: sup over adapted H, inf over all path laws with these exact means; costs in absolute ticks. Uncertain translation: "distance to a consistent price system" is a search lead, not a proved equivalence.

### B. Network flow / repeated zero-sum game with vector constraints (optimisation and game theory)
V is the value of a zero-sum stochastic game on a finite directed graph of reference vectors, with edge labels A_i. Nature chooses a unit flow from the start to the terminal vertices with global side constraints sum A_i f = m_i; the controller holds a position in [-1,1] with switching cost c. By LP duality V is a minimum-cost circulation with total-variation cost |sum Delta_E f_E|. The claim gives the closed-form optimal value and the exact parametric breakpoint f_* for two side constraints. Uncertain translation: "constrained Markov game with switching cost" is a search lead.

### Search outcomes for the restatements

| restatement | source | actual query | outcome |
|---|---|---|---|
| A | Google Scholar (keyed) | martingale optimal transport proportional transaction costs moment constraints number of crossings consistent price system | 10 records; nearest is arXiv:2510.08182, a duality under marginal constraints. No count-mean result. |
| A | arXiv | all:"transaction costs" AND all:"consistent price systems" | 19 total, 15 returned; duality and no-arbitrage theorems only. |
| B | CORE (keyed) | zero-sum stochastic game switching cost network flow side constraints linear programming value | 10 records, off target by title. |
| B | arXiv | all:"switching costs" AND all:"zero-sum" AND all:"stochastic games" | 0 records. |

Specialization check. Dolinsky-Soner and the other duality theorems take option prices or marginals at fixed dates as constraints. The claim constrains two path functionals in mean, over a random unbounded horizon. Even granting an analogous abstract duality, it gives V as an optimisation problem and does not evaluate it as R(f), f_* or B(f). No source read supplies that evaluation.

### Web searches (WebSearch tool, 2026-12-24)

- Title searches for the Augenblick-Rabin and Abernethy et al. papers: both found and read (the first in the authors' November 2020 version).
- Guaranteed profit from grid crossings at two scales with costs: grid-trading papers, no matching theorem.
- Model-free expected profit with expected number of price changes, worst-case law, linear program (extended mode): no match; led to arXiv:2011.02870 and arXiv:2608.00885.
- Directional changes at two thresholds, arxiv.org only: scaling laws and trading systems, no guarantee theorem in the results.
- Frictional martingale optimal transport, arxiv.org only: arXiv:2510.08182.
- Realized variance, crossings and truncated variation, arxiv.org only: variance-swap papers, no match.
- Truncated variation and maximal return with commission: arXiv:0912.4533.

## Budget

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-24T11:14:01Z | hexagon |  |  | robust trading profit transaction costs expected number of price moves nested grids | 0 | 0 | records/20261224T111401Z-hexagon-robust-trading-profit-transaction-costs.json |
| 2026-12-24T11:14:01Z | zbmath |  |  | robust hedging transaction costs volatility trading bounds |  | 0 | error: HTTP 502: <!DOCTYPE HTML PUBLIC "-//W3C//DTD HTML 4.01//EN" "http://www.w3.org/TR/html4/strict.dtd"> <html><head> <title>502 Proxy Error</title> </head><body> <h1>Proxy Error</h1> <p>The proxy server received a |
| 2026-12-24T11:14:01Z | oeis |  |  | gambler's ruin expected duration k*(n-k) | 0 | 0 | records/20261224T111401Z-oeis-gambler-s-ruin-expected-duration-k-n-k.json |
| 2026-12-24T11:14:02Z | arxiv |  |  | abs:"transaction costs" AND abs:"quadratic variation" AND abs:robust AND abs:trading | 0 | 0 | records/20261224T111402Z-arxiv-abs-transaction-costs-and-abs-quadratic.json |
| 2026-12-24T11:14:02Z | scholar | coarse-move-count-tradeable-volatility-synthesis | novelty | martingale optimal transport proportional transaction costs moment constraints number of crossings consistent price system |  | 10 | records/20261224T111401Z-scholar-martingale-optimal-transport-proportiona.json |
| 2026-12-24T11:14:04Z | arxiv |  |  | abs:"price moves" AND abs:grid AND abs:"trading strategy" AND abs:martingale AND abs:volatility | 0 | 0 | records/20261224T111404Z-arxiv-abs-price-moves-and-abs-grid-and-abs-tra.json |
| 2026-12-24T11:14:03Z | hexagon |  |  | model-independent arbitrage from volatility with proportional transaction costs | 0 | 0 | records/20261224T111403Z-hexagon-model-independent-arbitrage-from-volatil.json |
| 2026-12-24T11:14:06Z | core | coarse-move-count-tradeable-volatility-synthesis | novelty | zero-sum stochastic game switching cost network flow side constraints linear programming value | 28105197 | 10 | records/20261224T111406Z-core-zero-sum-stochastic-game-switching-cost.json |
| 2026-12-24T11:14:04Z | oeis |  |  | random walk level crossings expected number transaction cost | 0 | 0 | records/20261224T111404Z-oeis-random-walk-level-crossings-expected-num.json |
| 2026-12-24T11:14:01Z | datacite |  |  | Vovk AND (volatility OR "game-theoretic") | 47 | 10 | records/20261224T111401Z-datacite-vovk-and-volatility-or-game-theoretic.json |
| 2026-12-24T11:14:04Z | zbmath |  |  | approximate martingale consistent price system random walk crossings |  | 0 | error: HTTP 502: <!DOCTYPE HTML PUBLIC "-//W3C//DTD HTML 4.01//EN" "http://www.w3.org/TR/html4/strict.dtd"> <html><head> <title>502 Proxy Error</title> </head><body> <h1>Proxy Error</h1> <p>The proxy server received a |
| 2026-12-24T11:14:11Z | arxiv |  |  | abs:"directional change" AND abs:overshoot AND abs:"scaling law" | 0 | 0 | records/20261224T111411Z-arxiv-abs-directional-change-and-abs-overshoot.json |
| 2026-12-24T11:14:14Z | scholar | coarse-move-count-tradeable-volatility-synthesis | novelty | robust trading profit expected number of price moves two grid scales transaction cost volatility arbitrage |  | 10 | records/20261224T111414Z-scholar-robust-trading-profit-expected-number-of.json |
| 2026-12-24T11:14:17Z | datacite |  |  | Dolinsky AND (hedging OR "transaction costs") | 33 | 10 | records/20261224T111417Z-datacite-dolinsky-and-hedging-or-transaction-cost.json |
| 2026-12-24T11:14:17Z | arxiv |  |  | abs:"martingale optimal transport" AND abs:"transaction costs" | 0 | 0 | records/20261224T111417Z-arxiv-abs-martingale-optimal-transport-and-abs.json |
| 2026-12-24T11:14:14Z | hexagon |  |  | approximate martingale number of crossings expected variation bound | 0 | 0 | records/20261224T111414Z-hexagon-approximate-martingale-number-of-crossin.json |
| 2026-12-24T11:14:24Z | arxiv |  |  | abs:"zero-sum" AND abs:"switching costs" AND abs:"stochastic game" AND abs:value | 0 | 0 | records/20261224T111424Z-arxiv-abs-zero-sum-and-abs-switching-costs-and.json |
| 2026-12-24T11:14:23Z | datacite |  |  | Glattfelder AND ("directional change" OR "scaling laws") | 6 | 6 | records/20261224T111423Z-datacite-glattfelder-and-directional-change-or-sc.json |
| 2026-12-24T11:15:02Z | oeis |  |  | 16,64,128,129 | 0 | 0 | records/20261224T111502Z-oeis-16-64-128-129.json |
| 2026-12-24T11:15:02Z | arxiv |  |  | all:"transaction costs" AND all:"consistent price systems" | 19 | 15 | records/20261224T111502Z-arxiv-all-transaction-costs-and-all-consistent.json |
| 2026-12-24T11:15:02Z | openalex |  |  | model-independent trading profit realized variance two sampling scales transaction costs | 22945 | 10 | records/20261224T111502Z-openalex-model-independent-trading-profit-realize.json |
| 2026-12-24T11:15:02Z | hexagon |  |  | transaction costs | 0 | 0 | records/20261224T111502Z-hexagon-transaction-costs.json |
| 2026-12-24T11:15:02Z | datacite |  |  | "transaction costs" AND "price moves" AND robust | 1 | 1 | records/20261224T111502Z-datacite-transaction-costs-and-price-moves-and-ro.json |
| 2026-12-24T11:15:04Z | arxiv |  |  | grid trading transaction costs martingale | 0 | 0 | records/20261224T111504Z-arxiv-grid-trading-transaction-costs-martingal.json |
| 2026-12-24T11:15:02Z | zbmath |  |  | robust hedging transaction costs | 36 | 10 | records/20261224T111502Z-zbmath-robust-hedging-transaction-costs.json |
| 2026-12-24T11:15:04Z | oeis |  |  | gambler's ruin | 9 | 9 | records/20261224T111504Z-oeis-gambler-s-ruin.json |
| 2026-12-24T11:15:05Z | hexagon |  |  | all:"robust hedging" | 0 | 0 | records/20261224T111505Z-hexagon-all-robust-hedging.json |
| 2026-12-24T11:15:10Z | arxiv |  |  | all:"martingale optimal transport" AND all:friction | 2 | 2 | records/20261224T111510Z-arxiv-all-martingale-optimal-transport-and-all.json |
| 2026-12-24T11:15:14Z | oeis |  |  | random walk crossings | 10+ | 10 | records/20261224T111514Z-oeis-random-walk-crossings.json |
| 2026-12-24T11:15:15Z | hexagon |  |  | grid trading | 2 | 2 | records/20261224T111515Z-hexagon-grid-trading.json |
| 2026-12-24T11:16:15Z | se/math |  |  | expected number of price changes trading profit martingale | 0 | 0 | records/20261224T111615Z-se/math-expected-number-of-price-changes-trading.json |
| 2026-12-24T11:16:15Z | hexagon |  |  | truncated variation | 8 | 8 | records/20261224T111615Z-hexagon-truncated-variation.json |
| 2026-12-24T11:16:16Z | s2 |  |  | truncated variation maximal trading profit transaction costs | 74 | 10 | records/20261224T111616Z-s2-truncated-variation-maximal-trading-prof.json |
| 2026-12-24T11:16:16Z | arxiv |  |  | all:"truncated variation" | 35 | 15 | records/20261224T111616Z-arxiv-all-truncated-variation.json |
| 2026-12-24T11:16:16Z | zbmath |  |  | truncated variation transaction costs |  | 0 | error: HTTP 502: <!DOCTYPE HTML PUBLIC "-//W3C//DTD HTML 4.01//EN" "http://www.w3.org/TR/html4/strict.dtd"> <html><head> <title>502 Proxy Error</title> </head><body> <h1>Proxy Error</h1> <p>The proxy server received a |
| 2026-12-24T11:16:19Z | arxiv |  |  | all:"transaction costs" AND all:"quadratic variation" | 2 | 2 | records/20261224T111619Z-arxiv-all-transaction-costs-and-all-quadratic.json |
| 2026-12-24T11:16:16Z | datacite |  |  | Lochowski AND "truncated variation" | 2 | 2 | records/20261224T111616Z-datacite-lochowski-and-truncated-variation.json |
| 2026-12-24T11:16:17Z | hexagon |  |  | robust trading | 0 | 0 | records/20261224T111617Z-hexagon-robust-trading.json |
| 2026-12-24T11:16:22Z | zbmath |  |  | level crossings trading transaction costs |  | 0 | error: HTTP 404: {'result': None, 'status': {'execution': 'Entry not found!...', 'execution_bool': False, 'internal_code': 'successful access. No results found.', 'last_id': None, 'nr_total_results': None, 'nr_request |
| 2026-12-24T11:16:24Z | arxiv |  |  | all:"grid trading" | 4 | 4 | records/20261224T111624Z-arxiv-all-grid-trading.json |
| 2026-12-24T11:16:31Z | arxiv |  |  | all:"switching costs" AND all:"zero-sum" AND all:"stochastic games" | 0 | 0 | records/20261224T111631Z-arxiv-all-switching-costs-and-all-zero-sum-and.json |
| 2026-12-24T11:16:27Z | hexagon |  |  | price moves | 5 | 5 | records/20261224T111627Z-hexagon-price-moves.json |
| 2026-12-24T11:16:53Z | zbmath |  |  | truncated variation trading commission | 2 | 2 | records/20261224T111653Z-zbmath-truncated-variation-trading-commission.json |
| 2026-12-24T11:16:53Z | hexagon |  |  | volatility trading | 0 | 0 | records/20261224T111653Z-hexagon-volatility-trading.json |
| 2026-12-24T11:16:52Z | datacite |  |  | "price grids" AND (trading OR volatility) | 4 | 4 | records/20261224T111652Z-datacite-price-grids-and-trading-or-volatility.json |
| 2026-12-24T11:16:52Z | arxiv |  |  | all:"price moves" AND all:"transaction costs" AND all:guarantee | 0 | 0 | records/20261224T111652Z-arxiv-all-price-moves-and-all-transaction-cost.json |
| 2026-12-24T11:17:09Z | arxiv |  |  | all:volatility AND all:"worst-case" AND all:"trading" AND all:"number of" AND all:martingale AND all:tick | 0 | 0 | records/20261224T111709Z-arxiv-all-volatility-and-all-worst-case-and-al.json |
| 2026-12-24T11:17:02Z | hexagon |  |  | trading guarantee | 1 | 1 | records/20261224T111702Z-hexagon-trading-guarantee.json |
| 2026-12-24T11:17:22Z | hexagon |  |  | transaction cost | 0 | 0 | records/20261224T111722Z-hexagon-transaction-cost.json |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | arxiv | arXiv:0712.1483 | Continuous-time trading and emergence of volatility | relative | Theorem 1. For almost all ω, vex(ω) = 2 or ω is constant. (Single vanishing grid, frictionless; no transaction cost, no mean counts, no two-scale value.) |
| C2 | arxiv | arXiv:1302.0590 | Robust Hedging with Proportional Transaction Costs | relative | Theorem 2.1: V(G) = sup over Q in M_{κ,P} of E_Q[G(S)], approximate martingale laws with option-price constraints. (General duality for super-replication; no count constraints and no closed form R(f).) |
| C3 | web | doi:10.1093/qje/qjaa043 | Belief Movement, Uncertainty Reduction, and Rational Updating | relative | Proposition 1: the expected movement from period t1 to t2 must equal the expected uncertainty reduction, EM = ER. (Read in the authors' November 2020 version. Martingale identity for one movement measure; no trading value or cost.) |
| C4 | web | NeurIPS 2013 | How to Hedge an Option Against an Adversary: Black-Scholes Pricing is Minimax Optimal | relative | Nature chooses a sequence of price fluctuations under a cumulative quadratic volatility constraint; Theorem 1: lim V(S;c) = U(S,c). (One variance budget, option hedging, no transaction cost or second scale.) |
| C5 | arxiv | arXiv:0802.4311 | Multistep Bayesian strategy in coin-tossing games and its application to asset trading games in continuous time | relative | Lemma 4.1: Consider two nested equi-spaced grids with intervals η_{k-1} and η_k = η_{k-1}/2 ... this upward step corresponds exactly to two consecutive upward steps for the grid with the interval η_k. (Nested-grid counts, but asymptotic capital growth without costs; no minimax value from two mean counts.) |
| C6 | arxiv | arXiv:2506.11921 | Dynamic Grid Trading Strategy: From Zero Expectation to Market Outperformance | relative | Claim 2: the expected value of a grid trading strategy with grid size k and a finite number of grid levels is zero, under 50-50 moves and without fees. (One fair walk and one grid; no worst-case law.) |
| C7 | arxiv | arXiv:1408.5510 | Consistent Price Systems under Model Uncertainty | relative | Theorem 2.6. The conditions NA2(P) and PCE(P) are equivalent. (Qualitative no-arbitrage theorem; no value or threshold in count means.) |
| C8 | arxiv | https://arxiv.org/pdf/1802.01219 | A game-theoretic derivation of the √dt effect | relative | Theorems 3 and 4: bounds ε/δ² and ε on game-theoretic probabilities from Σ(ΔS_i)² ≤ ε or ≥ D²/ε. (One quadratic variation at one scale, frictionless; no joint threshold.) |
| C9 | arxiv | arXiv:2011.02870 | Model-free Analysis of Dynamic Trading Strategies | relative | decomposition into δ-excursions ... leading to simple expressions for the number of trades, realized profit, maximum loss, and drawdown. (Pathwise profit of given rules, not a sup-inf value given two mean counts.) |
| C10 | arxiv | arXiv:0912.4533 | Truncated Variation, Upward Truncated Variation and Downward Truncated Variation of Brownian Motion with Drift | relative | upward truncated variation appears naturally in the expression for the least upper bound for the rate of return from any trading ... in the presence of flat commission. (Best hindsight return under a known Brownian law, not a guarantee over all laws.) |
| C11 | scholar | arXiv:2510.08182 | Frictional martingale optimal transport and robust hedging | relative | Theorem 2.1 (Strong Duality with State-Dependent Frictions) under marginal constraints in convex order. (Marginals and superlinear friction; no move counts.) |
| C12 | arxiv | arXiv:2608.21873 | Consistent price systems and superhedging under model uncertainty with transaction costs and short-sale constraints | relative | The proofs use nodewise solvency cones and finite-dimensional separation and linear-programming duality. (Finite-tree superhedging duality; no global count means and no closed-form threshold.) |
| C13 | web | arXiv:2608.00885 | Optimal Trading of Microstructure Mean Reversion | irrelevant | solve for the trading rule that maximises the long-run average profit rate, net of the bid-ask spread, in one specified order-book model. |
| C14 | web | arXiv:2612.01403 | The critical transaction cost in market impact games | irrelevant | critical quadratic transaction costs in discrete-time market impact games with transient price impact: an equilibrium question between traders. |

## Unavailable

## Not searched

- The journal version of Augenblick and Rabin (QJE 2021) was not opened: the publisher page refused the request. The authors' full November 2020 version was read instead.
- Print monographs, theses and paywalled journal articles were not searched in full text, including the game-theoretic probability books of Shafer and Vovk.
- Unindexed seminar notes and proprietary trading research were not searched.
- Directional-change papers were seen only as search results and abstracts, not read in full.
- Some zbMATH requests failed on the server side; later zbMATH queries on robust hedging and truncated variation returned records.
- Several long arXiv, Hexagon and OEIS queries returned nothing. Shorter control queries returned records, so the long queries are weak evidence of absence.
