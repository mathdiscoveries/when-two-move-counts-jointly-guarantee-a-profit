/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CoarseMoveCountTradeableVolatilitySynthesis.Feasibility
public import CoarseMoveCountTradeableVolatilitySynthesis.Size
public import CoarseMoveCountTradeableVolatilitySynthesis.ProgramValue
public import CoarseMoveCountTradeableVolatilitySynthesis.Approximation
public import CoarseMoveCountTradeableVolatilitySynthesis.Attaining
public import CoarseMoveCountTradeableVolatilitySynthesis.Ray
public import CoarseMoveCountTradeableVolatilitySynthesis.Extra
public import CoarseMoveCountTradeableVolatilitySynthesis.TwoScale
public import CoarseMoveCountTradeableVolatilitySynthesis.OuterRule
public import CoarseMoveCountTradeableVolatilitySynthesis.Threshold

/-!
# Trading against price laws with given mean move counts

This module collects the theorems of the package. A price moves one tick at a time from an interior
start and stops at the first visit to either endpoint. Its law is known only through the finite
means of the move counts on nested price grids. A trader holds at most one unit in absolute value and
pays a nonnegative cost per unit traded.

* `Feasibility` finds the mean vectors that some price law has.
* `Size` bounds the finite linear program by a constant times the fourth power of the number of fine
  steps.
* `ProgramValue` equates the largest guaranteed expected profit with the minimum of the program, and
  gives an optimal rule, the finite affine representation and the version with integrable profits.
* `Approximation` gives one law that caps every rule up to a positive error, and `Attaining`
  decides when the error can be zero.
* `Ray` describes the value along rays of the gaps, and `Extra` decides when the count of an added
  finest grid raises the value.
* `OuterRule`, `TwoScale` and `Threshold` treat two scales. They contain the outer rule at any
  nonnegative cost, the worked example and, for a cost of at least half the coarse spacing, the closed
  formula with its exact range and attaining laws.
-/
