/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.PublicSequential
public import MathEconLib.VanishingSignals.UsedSignals

/-!
# Sequential equilibrium on the shrinking intervals

The used signals form a diagram inside the full action diagram. Its
continuous decoders extend to the capped responses on all signals.
At every finite scale those profiles are sequential equilibria. The
limit law is a sequential equilibrium outcome on the observation colimit
of the full diagram, but is unattainable on its metric colimit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v

namespace ShrinkingInterval

open unitInterval

open MeasureTheory IntervalPlay Matching splitSpace
open scoped MathEconLib.VanishingSignals.Dynamic

set_option synthInstance.maxSize 1024

/-- Almost sure convergence holds for every coupling using the same draw,
in fact at every rank. -/
theorem pointwise (r : I) :
    Tendsto (fun n ↦ (action (send n r), r, r)) atTop (𝓝 ((0 : I), r, r)) := by
  have ht : Tendsto width atTop (𝓝 (0 : I)) := tendsto_subtype_rng.mpr width_zero
  have h : Tendsto (fun n ↦ width n * r) atTop (𝓝 (0 : I)) := by
    simpa using ht.mul (tendsto_const_nhds (x := r))
  exact h.prodMk_nhds tendsto_const_nhds

/-- The actual decoder strategies pass all mixed deviations and the full
perturbation test, including at every unused signal. -/
theorem sequential_profile (μ : ProbabilityMeasure I) (n : ℕ) :
    let ρ := μ.map (fun r ↦ action (send n r))
    let β := fun x ↦ ProbabilityMeasure.pi (response n x)
    Continuous (response n) ∧ Followers.Consistent ρ (response n) β ∧
      Followers.Rational (utility 0) followers id 0 ρ β := by
  obtain ⟨hs, he, hl, _⟩ := stage_play μ n
  have hc := Followers.consistent_product (μ.map fun r ↦ action (send n r)) hs.measurable
  exact ⟨hs, hc,
    (Followers.rational_iff (utility 0) followers measurable_id hs.measurable he hc).mpr
      fun y ↦ (hl y).le⟩

/-- The exact sequential law at every positive width. -/
theorem sequential_stage (μ : ProbabilityMeasure I) (n : ℕ) :
    Followers.SequentialLaw (utility 0) followers id (actions μ (width n)) 0 :=
  ⟨_, (Followers.sequential_iff _ _ measurable_id).mpr (stage_play μ n).2.2.2,
    realized_marks _ _⟩

/-- For any law of the rank, the response is observable on the split
interval, with payoffs evaluated via the canonical colimit comparison. -/
theorem sequential_split (μ : ProbabilityMeasure I) :
    Followers.SequentialLaw (utility 0) followers
      (fun z : Ramp.K ↦ (FullInterval.system.topColimit.desc
        ((forget₂ MetCat TopCat).mapCocone FullInterval.projection.metricCocone) z : I))
      (actions μ 0) 0 := by
  have he : (fun z : Ramp.K ↦ (FullInterval.system.topColimit.desc
        ((forget₂ MetCat TopCat).mapCocone FullInterval.projection.metricCocone) z : I)) =
        physical (0 : I) (1 : I) := funext FullInterval.projection.comparison
  rw [he]
  exact ⟨_, (Followers.sequential_iff _ _ (measurable_physical _ _)).mpr
    (split_play μ), realized_marks _ _⟩

/-- Exact criterion for the *realized* limit to be physically feasible. -/
theorem sequential_physical_iff (μ : ProbabilityMeasure I) :
    Followers.SequentialLaw (utility 0) followers id (actions μ 0) 0 ↔
      ∃ r, μ = diracProba r :=
  (Followers.sequential_law_iff _ _).trans (Matching.implements_iff le_rfl _)

/-- The shrinking-signal example in sequential equilibrium terms.
The two colimit calculations are for the same arrows and the game
includes the entire interval of deviations. -/
theorem sequential_entanglement :
    Nonempty (IsColimit system.topCocone) ∧ Nonempty (IsColimit projection.metricCocone) ∧
    ¬ PreservesColimit system.diagram (forget₂ MetCat TopCat) ∧
    (∀ n, Followers.SequentialLaw (utility 0) followers id (actions uniform (width n)) 0) ∧
    Tendsto (fun n ↦ actions uniform (width n)) atTop (𝓝 (actions uniform 0)) ∧
    Followers.SequentialLaw (utility 0) followers (physical (0 : I) (1 : I)) (actions uniform 0) 0 ∧
    ¬ Followers.SequentialLaw (utility 0) followers id (actions uniform 0) 0 := by
  have ht := play_limit uniform
  simp_rw [realized_marks] at ht
  have he := sequential_split uniform
  simp_rw [FullInterval.projection.comparison] at he
  exact ⟨⟨system.topColimit⟩, ⟨projection.metricColimit⟩, not_preserved,
    sequential_stage _, ht, he,
    fun h ↦ by
      obtain ⟨x, hx⟩ := (sequential_physical_iff uniform).mp h
      exact uniform_diffuse x hx⟩

end ShrinkingInterval

end MathEconLib.VanishingSignals
