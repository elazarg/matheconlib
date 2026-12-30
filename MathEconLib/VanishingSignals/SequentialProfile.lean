/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.PublicSequential
public import MathEconLib.VanishingSignals.FixedPlay

/-!
# Testing a specified public strategy profile

The exact same sender lottery and Borel continuation strategy must pass
both tests. The equivalence therefore respects compatibility of these
data across scales. When physical actions have no direct payoff effects,
the strategy mark distribution suffices to compute incentives.
-/

@[expose] public section

open Set Function MeasureTheory Topology Filter

noncomputable section

namespace MathEconLib.VanishingSignals

open scoped MathEconLib.VanishingSignals.Dynamic

namespace Followers

open MathEconLib.GameTheory MathEconLib.VanishingSignals.Dynamic
open TopologicalSpace

set_option synthInstance.maxSize 1024

variable {I X Y : Type*} {A : I → Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [MetricSpace X] [∀ i, MetricSpace (A i)]
    [CompactSpace X] [∀ i, CompactSpace (A i)]
    [MeasurableSpace X] [∀ i, MeasurableSpace (A i)]
    [BorelSpace X] [∀ i, BorelSpace (A i)]
    [MeasurableSpace Y] [TopologicalSpace Y]

local notation "W" => Actions X A
local notation "Z" => X × StrategicGame.MixedStrategy A

variable {ρ : ProbabilityMeasure Y} {s : Y → StrategicGame.MixedStrategy A}
    {β : Y → ProbabilityMeasure (∀ i, A i)} {q : Y → X}
    (u : C(Actions X A, ℝ)) (v : I → C(Actions X A, ℝ))

/-- Sequential optimality of a given public strategy profile, including
the existence of a consistent conditional forecast. -/
def SequentialProfile (q : Y → X) (ρ : ProbabilityMeasure Y)
    (s : Y → StrategicGame.MixedStrategy A) (ε : ℝ) :=
  Measurable s ∧ ∃ β, Measurable β ∧ Consistent ρ s β ∧ Rational u v q ε ρ β

theorem profile_iff [MeasurableSingletonClass Y] [SeparableSpace Y] (hq : Measurable q)
    {ε : ℝ} :
    SequentialProfile u v q ρ s ε ↔ (sender u v).model.Plays q ρ s ε := by
  constructor
  · rintro ⟨hs, β, _, hc, hr⟩
    exact ⟨hs, mem_univ _, (rational_iff u v hq hs rfl hc).mp hr⟩
  rintro ⟨hs, _, hp⟩
  have hc := consistent_product ρ hs
  exact ⟨hs, _, ProbabilityMeasure.continuous_pi.measurable.comp hs,
    hc, (rational_iff u v hq hs rfl hc).mpr hp⟩

omit [Nonempty I] [CompactSpace X] [∀ (i : I), CompactSpace (A i)] [BorelSpace X]
  [∀ (i : I), BorelSpace (A i)] in
theorem law_iff_profile {ν : ProbabilityMeasure W} {ε : ℝ} :
    SequentialLaw u v q ν ε ↔ ∃ ρ s, SequentialProfile u v q ρ s ε ∧
      realized (PublicModel.markedLaw q ρ s) = ν := by
  constructor
  · rintro ⟨_, ⟨ρ, s, β, hs, hb, rfl, hc, hr⟩, he⟩
    exact ⟨ρ, s, ⟨hs, β, hb, hc, hr⟩, he⟩
  rintro ⟨ρ, s, ⟨hs, β, hb, hc, hr⟩, he⟩
  exact ⟨_, ⟨ρ, s, β, hs, hb, rfl, hc, hr⟩, he⟩

omit [DecidableEq I] [Nonempty I] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [∀ i, CompactSpace (A i)] [∀ i, BorelSpace (A i)] in
theorem expected_independent (hu : ∀ x y a, u (x, a) = u (y, a)) (x y : X)
    (α : StrategicGame.MixedStrategy A) :
    expected u (x, α) = expected u (y, α) :=
  integral_congr_ae (.of_forall (hu x y))

/-- If all payoffs ignore physical moves, the mark marginal determines
all public incentive comparisons, including the sender's benchmark. -/
theorem message_independent (hu : ∀ x y a, u (x, a) = u (y, a))
    (hv : ∀ i x y a, v i (x, a) = v i (y, a)) :
    (sender u v).model.MessageIndependent := by
  rintro μ ν hm ⟨x, α⟩ ⟨y, b⟩ (he : α = b)
  subst b
  have val (ξ : ProbabilityMeasure Z) : (sender u v).value ξ =
      ∫ a, expected u (x, a) ∂(ξ.map Prod.snd : Measure (StrategicGame.MixedStrategy A)) := by
    have hc : Continuous (fun a ↦ expected u (x, a)) :=
      (continuous_expected u).comp (continuous_const.prodMk continuous_id)
    rw [ProbabilityMeasure.toMeasure_map, integral_map measurable_snd.aemeasurable
      hc.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun z ↦ expected_independent u hu z.1 x _)
  have hg (i : I) : gain v i (x, α) = gain v i (y, α) := by
    funext τ
    exact congrArg₂ (· - ·) (expected_independent (v i) (hv i) x y (update α i τ))
      (expected_independent (v i) (hv i) x y α)
  have hr : regret v (x, α) = regret v (y, α) := by
    simp only [regret, hg]
  change max (regret v (x, α)) (expected u (x, α) - (sender u v).value μ) =
    max (regret v (y, α)) (expected u (y, α) - (sender u v).value ν)
  rw [hr, val, val, hm, expected_independent u hu x y α]

end Followers

end MathEconLib.VanishingSignals
