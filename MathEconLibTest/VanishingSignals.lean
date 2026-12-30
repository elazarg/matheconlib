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

end ShrinkingSignals
