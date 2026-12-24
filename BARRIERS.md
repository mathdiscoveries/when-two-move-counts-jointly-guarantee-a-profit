# Scope of the formalization

All 14 theorems of `Challenge.lean` are proved in the library. None of them assumes a published
result or an open problem, and the proofs use only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## How the objects are represented

- A price law is a probability measure on integer sequences. Almost every sequence starts at the
  given price, moves by one tick, reaches 0 or N and is constant from then on. The mean settlement
  time may be infinite.
- A trading rule gives a position in [−1, 1] at each time as a measurable function of the prices seen
  so far and of one real seed. The rule chooses the law of the seed, which is independent of the
  price.
- Expected profits are extended real numbers. The guaranteed value is a supremum over the rules whose
  expected profit is defined, possibly infinite, under every law with the given means. A law bounds
  every rule if this holds for each rule whose expected profit is defined under that law.
- The means of the counts are required to be finite. They are real numbers, and `gap` is defined for
  every vector of them.
- The linear program is stated with its flows, starting masses and absolute values. `program_size`
  counts one more variable and two inequalities for each absolute value.

## Ranges that matter

- The theorems for a family of grids need the largest spacing to divide the start and N, with N at
  least three times that spacing. They hold for every cost c ≥ 0.
- The formula for two spacings h and d = ph needs c ≥ d/2 and p ≥ 2. The boundary B(f) is used only for
  c ≤ d − h. `outer_rule_guarantee` holds for every c ≥ 0.
- `nearly_attaining_law` holds for every ε > 0. With ε = 0 such a law exists only under the condition
  in `attaining_law_iff`.

## What is not claimed

- The package gives no closed formula for two spacings when c < d/2, or for three or more spacings.
  `value_eq_linear_program` covers these cases at all feasible means.
- For feasible means, d/2 ≤ c ≤ d − h, 0 ≤ f ≤ f_* and μ < B(f), the theorem says only that the value is larger than R(f).
- The theorems say nothing about prices that jump by more than one tick, interest on cash or a cost
  at settlement.
