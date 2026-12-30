/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.GameReports
public import MathEconLib.VanishingSignals.DecoderEquilibrium

/-!
# The physical game can be a colimit with different legs

Incentives ignore the signal, so any homeomorphism of the label
space with the interval gives another colimit of games. None of
these cocones report the physical limit. In the other direction
a section of the physical comparison preserves both incentives
and the reported joint laws.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

universe u v w

namespace MathEconLib.VanishingSignals.FullInterval

open MeasureTheory unitInterval Ramp splitSpace IntervalPlay Matching PublicModel PublicGame
open scoped MathEconLib.VanishingSignals.Dynamic

set_option synthInstance.maxSize 1024

/-- The actual public action is the sole observation. -/
def plain : PublicGame I IntervalPlay.Profile := physicalGame (game 0).model

/-- An interval can serve as the observation space of a colimiting
cocone, by an arbitrary continuous renaming of the two arms. -/
def rename (e : K ≃ₜ I) : costless.cocone.pt ≅ plain :=
  renameIso e.toMeasurableEquiv rfl costless_independent

/-- The game with the physical interval as observations, but with
the legs obtained by renaming the labels. -/
def renamedCocone (e : K ≃ₜ I) : Cocone costless.games :=
  costless.cocone.extend (rename e).hom

theorem renamed_leg (e : K ≃ₜ I) (n : ℕ) (z : K) :
    ((renamedCocone e).ι.app n).send (chart n z) = e z :=
  congrArg e ((chart n).symm_apply_apply z)

/-- This renaming really does give a game colimit. -/
def renamedColimit (e : K ≃ₜ I) : IsColimit (renamedCocone e) :=
  IsColimit.extendIso (rename e).hom costless.gameColimit

/-- A cocone reporting the pointwise limit has to retain two
distinct observations with the same physical report. -/
theorem reports_not_injective (c : Cocone costless.games) (h : costless.ReportsLimit c) :
    ¬ Injective c.pt.action := by
  intro hi
  have he := ((costless.reportsLimit_iff c).mp h).injective hi
  have ha : fiber (0 : I) (1 : I) 0 = fiber (0 : I) (1 : I) 1 := he rfl
  exact zero_ne_one (α := I) (congrArg (fun z : K ↦ z.val.2) ha)

theorem renamed_not_reporting (e : K ≃ₜ I) : ¬ costless.ReportsLimit (renamedCocone e) :=
  fun h ↦ reports_not_injective _ h injective_id

/-- The horizontal section gives an action-preserving game arrow
from the physical game to the game with observable labels. -/
def liftPhysical : plain ⟶ costless.cocone.pt :=
  ofSection costless.cocone.pt (base 0 1) (measurable_base _ _) (fun _ ↦ rfl)

theorem lift_reports : PreservesAction liftPhysical := fun _ ↦ rfl

/-- Realized signal and actions in the game observing just the signal. -/
def plainOutcome {ε : ℝ} (p : plain.Profile ε) : ProbabilityMeasure Outcome :=
  Followers.realized (markedLaw (id : I → I) p.lottery p.plan)

theorem lift_outcome {ε : ℝ} (p : plain.Profile ε) :
    costless.outcome (p.transport liftPhysical) = plainOutcome p :=
  congrArg Followers.realized (lift_reports.marked p)

theorem plain_range (ε : ℝ) :
    range (plainOutcome (ε := ε)) =
      {ν | Followers.SequentialLaw (utility 0) followers id ν ε} := by
  ext ν
  change _ ↔ Followers.SequentialLaw (utility 0) followers id ν ε
  rw [Followers.law_iff_profile]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, _, (Followers.profile_iff _ _ measurable_id).mpr p.plays, rfl⟩
  rintro ⟨ρ, s, hp, rfl⟩
  exact ⟨⟨ρ, s, (Followers.profile_iff _ _ measurable_id).mp hp⟩, rfl⟩

private theorem missed : costless.outcome (decoderLimit uniform) ∉
    range (plainOutcome (ε := 0)) := by
  rw [decoder_outcome, plain_range]
  exact equilibrium_colimit.2.2.2.2.2

/-- No game arrow to the physical game can preserve the limiting
law of the uniform decoder, even though game isomorphisms exist. -/
theorem decoder_changes (f : costless.cocone.pt ⟶ plain) :
    plainOutcome ((decoderLimit uniform).transport f) ≠
      costless.outcome (decoderLimit uniform) :=
  fun he ↦ missed ⟨_, he⟩

/-- The section embeds the physical equilibrium laws. The extra
labels give genuinely more joint action laws. -/
theorem strict_laws :
    {ν | Followers.SequentialLaw (utility 0) followers id ν 0} ⊂
    {ν | Followers.SequentialLaw (utility 0) followers (physical (0 : I) (1 : I)) ν 0} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp Ramp.compact
  rw [← plain_range, ← costless.range_outcome]
  refine ⟨?_, fun h ↦ missed (h ⟨decoderLimit uniform, rfl⟩)⟩
  rintro _ ⟨p, rfl⟩
  exact ⟨_, lift_outcome p⟩

end MathEconLib.VanishingSignals.FullInterval
