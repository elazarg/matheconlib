/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.RankPrice

/-!
# Exact equilibrium only uses sender payoffs at credible continuations

If two games have the same zero-regret correspondences and agree on
the sender's payoff there, they admit exactly the same equilibrium
profiles. This applies to the two pricing conventions for matching.
It does not identify their positive-regret tests.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter MeasureTheory

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v w

open PublicModel

namespace Sender

variable {X : Type u} {C : Type w} [MetricSpace X] [MetricSpace C]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C] [BorelSpace C]
    [CompactSpace X] [CompactSpace C]

variable {G H : Sender X C} {Y : Type*} [MeasurableSpace Y] {q : Y → X}
    {ρ : ProbabilityMeasure Y} {s : Y → C}

/-- A comparison on the credible graph suffices for exact play. -/
theorem plays_of_credible (hq : Measurable q)
    (he : ∀ z, G.regret z = 0 → H.regret z = 0 ∧ G.payoff z = H.payoff z)
    (hp : G.model.Plays q ρ s 0) : H.model.Plays q ρ s 0 := by
  have hc (y : Y) := (loss_iff G _ _).mp (hp.2.2 y)
  have hy (y : Y) := he _ (hc y).1
  have hv : G.value (markedLaw q ρ s) = H.value (markedLaw q ρ s) := by
    rw [value, value, markedLaw, ProbabilityMeasure.toMeasure_map,
      integral_map (hq.prodMk hp.1).aemeasurable G.continuous_payoff.aestronglyMeasurable,
      integral_map (hq.prodMk hp.1).aemeasurable H.continuous_payoff.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ (hy y).2)
  refine ⟨hp.1, mem_univ _, fun y ↦ (loss_iff H _ _).mpr ⟨(hy y).1, ?_⟩⟩
  rw [← (hy y).2, ← hv]
  exact (hc y).2

theorem plays_iff_credible (hq : Measurable q)
    (hr : ∀ z, G.regret z = 0 ↔ H.regret z = 0)
    (he : ∀ z, G.regret z = 0 → G.payoff z = H.payoff z) :
    G.model.Plays q ρ s 0 ↔ H.model.Plays q ρ s 0 :=
  ⟨plays_of_credible hq fun z h ↦ ⟨(hr z).mp h, he z h⟩,
    plays_of_credible hq fun z h ↦ ⟨(hr z).mpr h, (he z ((hr z).mpr h)).symm⟩⟩

end Sender

namespace ShrinkingInterval.Price

open unitInterval IntervalPlay Matching TopologicalSpace
open scoped MathEconLib.VanishingSignals.Dynamic

set_option synthInstance.maxSize 1024

/-- Charging the sender also for mismatches leaves exact sequential
profiles unchanged, including behavior off the equilibrium path. -/
theorem sequential_iff {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [TopologicalSpace Y] [SeparableSpace Y] {q : Y → I} (hq : Measurable q) (κ : ℝ)
    (ρ : ProbabilityMeasure Y) (s : Y → Profile) :
    Followers.SequentialProfile (utility κ) followers q ρ s 0 ↔
      Followers.SequentialProfile (charge κ) followers q ρ s 0 := by
  rw [Followers.profile_iff _ _ hq, Followers.profile_iff _ _ hq]
  refine Sender.plays_iff_credible hq ?_ ?_
  · exact fun _ ↦ Iff.rfl
  rintro ⟨x, α⟩ h
  obtain ⟨r, hr⟩ := (regret_zero κ (x, α)).mp h
  change α = matchAt r at hr
  subst α
  exact (payoff_match κ x r).trans (payoff κ x _).symm

end ShrinkingInterval.Price

end MathEconLib.VanishingSignals
