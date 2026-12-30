/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

import MathEconLib.VanishingSignals

/-! # Checks of the shrinking-signal example -/

set_option linter.privateModule false

open Set MeasureTheory MathEconLib.VanishingSignals

open CategoryTheory CategoryTheory.Limits Filter Topology
open scoped MathEconLib.VanishingSignals.Dynamic

set_option synthInstance.maxSize 1024

section ShrinkingSignals

open unitInterval ShrinkingInterval IntervalPlay Matching

-- The same arrows have different colimits in Top and Met.
example : Nonempty (IsColimit system.topCocone) ∧
    Nonempty (IsColimit projection.metricCocone) ∧
    ¬ PreservesColimit system.diagram (forget₂ MetCat TopCat) :=
  ⟨⟨system.topColimit⟩, ⟨projection.metricColimit⟩, not_preserved⟩

example (n : ℕ) (r : I) :
    response n (action (send n r)) = matchAt r := by
  rw [follows_decoder, decoder_leg, decode_send]

-- Check realized actions, including the negative conclusion after
-- existentially quantifying over every possible physical plan.
example :
    (∀ n, Followers.SequentialLaw (utility 0) followers id (actions uniform (width n)) 0) ∧
    Tendsto (fun n ↦ actions uniform (width n)) atTop (𝓝 (actions uniform 0)) ∧
    Followers.SequentialLaw (utility 0) followers
      (splitSpace.physical (0 : I) (1 : I)) (actions uniform 0) 0 ∧
    ¬ Followers.SequentialLaw (utility 0) followers id (actions uniform 0) 0 :=
  sequential_entanglement.2.2.2

-- An alternative pair of independent lotteries cannot implement the limit.
example : ¬ ∃ α : Profile, actions uniform 0 =
    (diracProba (0 : I)).prod (ProbabilityMeasure.pi α) := by
  rintro h
  obtain ⟨r, hr⟩ := (product_iff _).mp h
  exact uniform_diffuse r hr

-- All Borel tests of the original rank remain available if kept separately.
example : borel system.pseudo = ⊥ ∧
    Nonempty (IsColimit system.observationCocone) :=
  ⟨trivial_borel, observable_rank.1⟩

-- Exact and approximate equilibrium limits diverge on the same diagram.
example :
    actions uniform 0 ∈ FullInterval.realization.exactSequentialLimits (utility 0) followers ∧
    actions uniform 0 ∈ FullInterval.realization.sequentialLimits (utility 1) followers ∧
    actions uniform 0 ∉ FullInterval.realization.exactSequentialLimits (utility 1) followers := by
  refine ⟨FullInterval.exact_free_rank _, FullInterval.approximate_rank zero_le_one _, fun h ↦ ?_⟩
  rcases (FullInterval.exact_rank_iff zero_le_one _).mp h with he | ⟨r, hr⟩
  · exact one_ne_zero he
  exact uniform_diffuse r hr

-- Exercise the general categorical criterion at the full game.
example : FullInterval.realization.exactSequentialLimits (overPayoff I false) (overPayoff I) ≠
    {ν | Followers.SequentialLaw (overPayoff I false) (overPayoff I) id ν 0} := by
  have : CompactSpace Ramp.K := isCompact_iff_compactSpace.mp Ramp.compact
  exact mt FullInterval.realization.preserves_iff_exact_matching.mpr FullInterval.not_preserved

-- Equilibria commute with this game colimit even though observations
-- on the metric quotient cannot support the uniform equilibrium law.
example :
    PreservesColimit FullInterval.costless.games (PublicGame.equilibria 0) ∧
      ¬ PreservesColimit FullInterval.system.diagram (forget₂ MetCat TopCat) :=
  ⟨FullInterval.equilibrium_colimit.2.1, FullInterval.not_preserved⟩

-- Check the class of the original strategies in the equilibrium colimit.
example (n : ℕ) :
    (PublicGame.equilibria 0).map (FullInterval.costless.cocone.ι.app n)
      (FullInterval.decoderAt uniform n) = FullInterval.decoderLimit uniform ∧
    FullInterval.costless.outcome (FullInterval.decoderLimit uniform) = actions uniform 0 :=
  ⟨FullInterval.transport_decoder _ _, FullInterval.decoder_outcome _⟩

-- All positive tolerances work, yet the canonical map misses points at zero.
example :
    (∀ ε > 0, PreservesColimit (Price.decreasing 1).games (PublicGame.equilibria ε)) ∧
      ¬ Function.Surjective
        (colimitLimToLimitColim (PublicGame.regretDiagram (Price.decreasing 1).games 0)) := by
  obtain ⟨_, _, h, _, _, hs⟩ := Price.strict one_pos
  exact ⟨h, hs⟩

-- Substituting a different profile cannot recover the missing outcome.
example : actions uniform 0 ∈ range ((Price.decreasing 1).outcome (ε := 0)) ∧
    ¬ ∃ p : (Price.decreasing 1).cocone.pt.Profile 0,
      PublicGame.Attained (Price.decreasing 1).cocone p ∧
        (Price.decreasing 1).outcome p = actions uniform 0 :=
  Price.missed_uniform one_pos

-- The given arrows can carry a random rank at zero. Choosing a new
-- encoding at each scale works even at the opposite endpoint.
example :
    diagonalAt (0 : I) uniform ∈
      FullInterval.realization.exactSequentialLimits (utility 0) followers ∧
    diagonalAt (1 : I) uniform ∉
      FullInterval.realization.exactSequentialLimits (utility 0) followers ∧
    FullInterval.ContinuousLimit (diagonalAt (1 : I) uniform) :=
  ⟨(FullInterval.three_predictions 0).2.1.mpr rfl,
    mt (FullInterval.three_predictions 1).2.1.mp one_ne_zero,
    (FullInterval.three_predictions 1).2.2⟩

end ShrinkingSignals
