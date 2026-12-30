/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.MatchingSeparation

/-!
# Matching after an arbitrary public observation

The same quadratic game works over any compact metric space of physical
observations. A common measurable rank prescribes exact best replies after
every signal, including all the alternatives to the sender's chosen support.
A single physical observation permits only a constant common rank.
-/

@[expose] public section

open MeasureTheory Set Topology Filter Function unitInterval MathEconLib.GameTheory
open scoped MathEconLib.VanishingSignals.Dynamic

noncomputable section

namespace MathEconLib.VanishingSignals.Matching

open IntervalPlay

set_option synthInstance.maxSize 512

variable {K X : Type*} [MeasurableSpace K] [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]

local notation "W" => Followers.Actions X Action

/-- Quadratic matching payoffs with no dependence on the physical state. -/
def overPayoff (X : Type*) [MetricSpace X] (i : Bool) : C(Followers.Actions X Action, ℝ) :=
  (followers i).comp ⟨fun z ↦ (0, z.2), continuous_const.prodMk continuous_snd⟩

/-- Sender and followers all want the two followers to match. -/
def over (X : Type*) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] :=
  Followers.sender (overPayoff X false) (overPayoff X)

theorem over_regret (x : X) (α : Profile) :
    (over X).regret (x, α) = 0 ↔ ∃ r, α = matchAt r :=
  (Followers.regret_zero (overPayoff X) (x, α)).trans (nash_iff 0 α)

theorem over_match (x : X) (r : I) : (over X).payoff (x, matchAt r) = 0 := by
  change Followers.expected (overPayoff X false) (x, matchAt r) = 0
  rw [expected_match]
  simp [overPayoff, followers]

/-- The law of the physical signal and the two prescribed lotteries. -/
def ranked (q : K → X) (s : K → I) (ρ : ProbabilityMeasure K) :=
  ρ.map fun a ↦ (q a, (matchAt ∘ s) a)

variable {q : K → X} {s : K → I}

theorem ranked_equilibrium (hq : Measurable q) (hs : Measurable s) (ρ : ProbabilityMeasure K) :
    (over X).model.Implements q (ranked q s ρ) 0 := by
  have hm := continuous_matchAt.measurable.comp hs
  have hv : (over X).value (ranked q s ρ) = 0 := by
    rw [Sender.value, ranked, ProbabilityMeasure.toMeasure_map,
      integral_map (hq.prodMk hm).aemeasurable (over X).continuous_payoff.aestronglyMeasurable]
    simp [over_match]
  refine ⟨mem_univ _, ρ, matchAt ∘ s, hm, rfl, fun a ↦ ?_⟩
  rw [Sender.loss_iff, over_regret, hv, comp_apply, over_match]
  exact ⟨⟨_, rfl⟩, le_refl _⟩

theorem realized_ranked (hq : Measurable q) (hs : Measurable s) (ρ : ProbabilityMeasure K) :
    Followers.realized (ranked q s ρ) = ρ.map (fun a ↦ (q a, fun _ : Bool ↦ s a)) := by
  have hn : Measurable (fun a ↦ fun _ : Bool ↦ s a) := Measurable.of_eval (fun _ ↦ hs)
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  refine (Followers.integral_realized g.toContinuousMap _).trans ?_
  rw [ranked, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    integral_map (hq.prodMk (continuous_matchAt.measurable.comp hs)).aemeasurable
      (Followers.continuous_expected g.toContinuousMap).aestronglyMeasurable,
    integral_map (hq.prodMk hn).aemeasurable
      g.continuous.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun a ↦ expected_match _ _ _)

/-- Even after erasing the prescribed lotteries, conditional independence
at a fixed physical state forces a deterministic common action. -/
theorem ranked_dirac (hq : Measurable q) (hs : Measurable s) {ρ : ProbabilityMeasure K}
    {x : X} (hx : ρ.map q = diracProba x)
    (hi : Followers.ConditionalProduct (Followers.realized (ranked q s ρ))) :
    ∃ r, ρ.map s = diracProba r := by
  have h : (Followers.realized (ranked q s ρ)).map Prod.fst = diracProba x := by
    rw [Followers.realized_signal, ← hx]
    apply ProbabilityMeasure.toMeasure_injective
    rw [ranked, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_fst (hq.prodMk (continuous_matchAt.measurable.comp hs))]
    rfl
  obtain ⟨α, hα⟩ := (Followers.conditionalProduct_fixed h).mp hi
  refine (product_iff _).mp ⟨α, ?_⟩
  let f : W → Outcome := fun z ↦ (0, z.2)
  have hf : Measurable f := measurable_const.prodMk measurable_snd
  refine Eq.trans (b := (Followers.realized (ranked q s ρ)).map f) ?_ ?_
  · rw [realized_ranked hq hs]
    have hm : Measurable (fun r : I ↦ ((0 : I) * r, fun _ : Bool ↦ r)) :=
      ((continuous_const.mul continuous_id).prodMk (continuous_pi fun _ ↦ continuous_id)).measurable
    apply ProbabilityMeasure.toMeasure_injective
    have hn : Measurable (fun a ↦ fun _ : Bool ↦ s a) := Measurable.of_eval (fun _ ↦ hs)
    simp only [actions, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hm hs, Measure.map_map hf (hq.prodMk hn)]
    simp only [comp_def, zero_mul, f]
  rw [hα]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
    ProbabilityMeasure.toMeasure_prod]
  change Measure.map f ((Measure.dirac x).prod _) = (Measure.dirac _).prod _
  rw [Measure.dirac_prod, Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
  rfl

end MathEconLib.VanishingSignals.Matching
