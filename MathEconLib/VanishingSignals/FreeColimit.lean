/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.SequentialColimit
public import MathEconLib.VanishingSignals.FullEquilibria

/-!
# The costless game on the complete action intervals

The equilibrium functor preserves this game colimit, even though the
metric-to-topological forgetful functor fails to preserve the underlying
signal colimit. The limiting law of the matching profile lies in the
image of the first comparison and cannot be played on the physical
quotient. Unused deviations are present throughout.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter MeasureTheory

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v w

namespace FullInterval

open unitInterval Ramp splitSpace IntervalPlay Matching
open scoped Rescaling.StageBorel MathEconLib.VanishingSignals.Dynamic

set_option synthInstance.maxSize 1024

local instance : CompactSpace K := isCompact_iff_compactSpace.mp Ramp.compact

theorem costless_independent : (game 0).model.MessageIndependent := by
  apply Followers.message_independent
  · intro x y a
    simp [utility, followers]
  exact fun _ _ _ _ ↦ rfl

/-- No player's incentives change when the physical signal is rescaled. -/
theorem costless : realization.toEvaluation.Decreasing
    (Followers.sender (utility 0) followers).model :=
  Rescaling.Evaluation.of_independent (measurable_physical _ _) costless_independent

/-- The diagram obtained from the games is the original signal diagram
with its ordinary Borel events. -/
theorem observation_diagram :
    costless.games ⋙ PublicGame.observations =
      system.diagram ⋙ forget₂ MetCat TopCat ⋙ Borel := rfl

/-- The comparison of the two iterated limits is an isomorphism. -/
theorem free_interchange (ε : ℝ) :
    IsIso (colimitLimToLimitColim (PublicGame.regretDiagram costless.games ε)) :=
  ((costless.approximable ε).interchange_iff costless.gameColimit).mpr
    (costless.preserves_of_independent costless_independent ε)

/-- Every distribution on the surviving vertical rank is attained in
the colimit of the exact equilibrium sets. -/
theorem free_outcome (μ : ProbabilityMeasure I) :
    ∃ p : costless.cocone.pt.Profile 0,
      PublicGame.Attained costless.cocone p ∧ costless.outcome p = actions μ 0 := by
  have he : actions μ 0 ∈ range (costless.outcome (ε := 0)) := by
    rw [costless.range_outcome]
    exact (vanishing_coordination (κ := 0) le_rfl μ).2.1
  obtain ⟨p, hp⟩ := he
  exact ⟨p, (PublicGame.preserves_iff costless.gameColimit 0).mp
    (costless.preserves_of_independent costless_independent 0) p, hp⟩

/-- Two different preservation questions for the same signals. The
game comparison is onto. Identifying the observations by physical
distance destroys the equilibrium with uniform diagonal actions. -/
theorem equilibrium_colimit :
    Nonempty (IsColimit costless.cocone) ∧
    PreservesColimit costless.games (PublicGame.equilibria 0) ∧
    IsIso (colimitLimToLimitColim (PublicGame.regretDiagram costless.games 0)) ∧
    ¬ PreservesColimit system.diagram (forget₂ MetCat TopCat) ∧
    (∃ p : costless.cocone.pt.Profile 0, PublicGame.Attained costless.cocone p ∧
      costless.outcome p = actions uniform 0) ∧
    ¬ Followers.SequentialLaw (utility 0) followers id (actions uniform 0) 0 :=
  ⟨⟨costless.gameColimit⟩, costless.preserves_of_independent costless_independent 0,
    free_interchange 0, not_preserved, free_outcome uniform,
    fun he ↦ by
      obtain ⟨a, ha⟩ := (ShrinkingInterval.sequential_physical_iff _).mp he
      exact uniform_diffuse a ha⟩

end FullInterval

end MathEconLib.VanishingSignals
