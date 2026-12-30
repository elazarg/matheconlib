/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.MovingInterval
public import MathEconLib.VanishingSignals.PriceOutcomes
public import MathEconLib.VanishingSignals.RankInformation

/-!
# Vanishing signals and colimits

The sender transmits a uniform draw `U` as `U/n`. Both followers decode
it at every scale. What observations are available at the limit?

* `ShrinkingInterval.five_colimits` and `ShrinkingInterval.observable_rank`
  compute this diagram with six choices of structure and maps.
* `ShrinkingInterval.sequential_entanglement` gives the sequential
  equilibria, their weak limit and the failure of physical implementation.
* `Rescaling.Realization.preserves_iff_exact_matching` and
  `preserves_iff_all_games` characterize preservation for compact rescalings.
* `FullInterval.uniform_decoder` transports the actual equilibrium
  profiles along the legs of the game colimit.
* `FullInterval.equilibrium_colimit` and `ShrinkingInterval.Price.strict`
  compare taking equilibria before and after the game colimit.
* `FullInterval.three_predictions` distinguishes the compatible
  families from sequences of freely chosen continuous plans.

See [the short guide](https://github.com/elazarg/matheconlib/blob/vanishing-signals/docs/VanishingSignals.md)
for the game, proofs and choices of morphisms.
-/
