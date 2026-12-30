/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.FiberSize
public import MathEconLib.VanishingSignals.FreeColimit

/-!
# Matching at a fixed physical observation

Which signals can support a nonconstant common rank? The observation
colimit permits exactly zero, where the rank is still available.
-/

@[expose] public noncomputable section

open Filter Topology MeasureTheory Set Function unitInterval

namespace MathEconLib.VanishingSignals

open scoped Rescaling.StageBorel MathEconLib.VanishingSignals.Dynamic

set_option synthInstance.maxSize 1024

namespace Matching

open IntervalPlay

theorem zero_utility : utility 0 = overPayoff I false := by
  ext w
  simp [utility, overPayoff, followers]

theorem actions_zero (μ : ProbabilityMeasure I) : actions μ 0 = diagonalAt 0 μ := by
  simp [actions, diagonalAt]

variable {K X : Type*} [MeasurableSpace K] [StandardBorelSpace K]
    [TopologicalSpace K] [TopologicalSpace.SeparableSpace K]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- At an unambiguous signal the matching rank must be constant. -/
theorem singleton_iff {q : K → X} (hq : Measurable q) {x : X}
    (ha : (q ⁻¹' {x}).Nonempty) (hu : (q ⁻¹' {x}).Subsingleton) (μ : ProbabilityMeasure I) :
    Followers.SequentialLaw (overPayoff X false) (overPayoff X) q (diagonalAt x μ) 0 ↔
      ∃ r, μ = diracProba r := by
  have : Nonempty ↥(q ⁻¹' {x}) := ha.to_subtype
  have : Subsingleton ↥(q ⁻¹' {x}) := ⟨fun a b ↦ Subtype.ext (hu a.property b.property)⟩
  exact (fiber_size_iff hq).trans (ProbabilityMeasure.fits_subsingleton_iff _)

theorem physical_iff (x : X) (μ : ProbabilityMeasure I) :
    Followers.SequentialLaw (overPayoff X false) (overPayoff X) id (diagonalAt x μ) 0 ↔
      ∃ r, μ = diracProba r :=
  singleton_iff measurable_id ⟨x, rfl⟩ (by simp) μ

end Matching

namespace FullInterval

open Ramp splitSpace IntervalPlay Matching

local instance : CompactSpace K := isCompact_iff_compactSpace.mp Ramp.compact

/-- The only physical signal with more than one observation is zero. -/
theorem split_diagonal_iff (x : I) (μ : ProbabilityMeasure I) :
    Followers.SequentialLaw (utility 0) followers (physical (0 : I) (1 : I)) (diagonalAt x μ) 0 ↔
      x = 0 ∨ ∃ r, μ = diracProba r := by
  rw [zero_utility]
  by_cases hx : x = 0
  · subst x
    simp only [true_or, iff_true]
    exact (vanishing_coordination (le_refl 0) μ).2.1 |>
      fun h ↦ by rwa [zero_utility, actions_zero] at h
  rw [or_iff_right hx]
  refine singleton_iff (measurable_physical _ _) ⟨base 0 1 x, rfl⟩ ?_ μ
  have hv (z : K) (hz : physical 0 1 z = x) : z = base 0 1 x :=
    Subtype.ext (Prod.ext hz (z.property.resolve_left fun h ↦ hx (hz.symm.trans h)))
  exact fun a ha b hb ↦ (hv a ha).trans (hv b hb).symm

end FullInterval

end MathEconLib.VanishingSignals
