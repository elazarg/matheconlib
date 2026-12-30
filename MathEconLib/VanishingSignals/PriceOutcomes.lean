/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.PriceInterchange
public import MathEconLib.VanishingSignals.RankProfiles

/-!
# The two iterated limits on realized action laws

The rank drawn by the sender and the rank the followers decide to play
may differ. At positive price all the attained exact profiles use the
zero signal but the reply there can be any constant. After erasing the
strategies, the two limit orders therefore give respectively all constant
matches and all diagonal lotteries.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter MeasureTheory

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v w

namespace ShrinkingInterval

open unitInterval IntervalPlay Matching PublicModel
open scoped Rescaling.StageBorel MathEconLib.VanishingSignals.Dynamic

set_option synthInstance.maxSize 1024

namespace Price

open PublicGame

variable {κ : ℝ}

/-- At the apex only matching matters at every signal. -/
theorem apex_iff (κ : ℝ) (μ : ProbabilityMeasure I) (s : I → IntervalPlay.Profile) :
    (charged κ).model.Plays (fun _ : I ↦ (0 : I)) μ s 0 ↔
      ∃ r : I → I, Measurable r ∧ s = matchAt ∘ r := by
  have hr (x : I) (α : IntervalPlay.Profile) :
      (charged κ).regret (x, α) = 0 ↔ ∃ r, α = matchAt r := regret_zero κ (x, α)
  have hu (a r : I) : (charged κ).payoff (0, matchAt r) = (0 : C(I, ℝ)) 0 := by
    simp [payoff]
  rw [rank_profile_iff measurable_const (charged κ) 0 hr hu]
  simp

/-- Realizing a matching plan pushes the sender's rank distribution
through that plan, then duplicates the result. -/
theorem outcome_of_plan (p : (decreasing κ).cocone.pt.Profile 0)
    {r : I → I} (hr : Measurable r) (he : p.plan = matchAt ∘ r) :
    (decreasing κ).outcome p = actions (p.lottery.map r) 0 := by
  let μ : ProbabilityMeasure I := p.lottery
  let s : I → IntervalPlay.Profile := p.plan
  change Followers.realized (markedLaw (fun _ ↦ (0 : I)) μ s) = actions (μ.map r) 0
  rw [show s = matchAt ∘ r from he]
  refine (realized_ranked measurable_const hr μ).trans ?_
  have hm : Measurable (fun t : I ↦ ((0 : I) * t, fun _ : Bool ↦ t)) :=
    ((continuous_const.mul continuous_id).prodMk (continuous_pi fun _ ↦ continuous_id)).measurable
  rw [actions, map_comp hm hr]
  simp only [comp_def, zero_mul]

theorem match_outcome (hk : 0 ≤ κ) (μ : ProbabilityMeasure I) :
    (decreasing κ).outcome (matchProfile hk μ) = actions μ 0 := by
  refine (outcome_of_plan _ measurable_id rfl).trans ?_
  exact congrArg (fun ν ↦ actions ν 0) (PublicGame.map_id μ)

/-- The law image of the target consists of all diagonal lotteries. -/
theorem target_laws (hk : 0 ≤ κ) (ν : ProbabilityMeasure Outcome) :
    (∃ p : (decreasing κ).cocone.pt.Profile 0, (decreasing κ).outcome p = ν) ↔
      ∃ μ : ProbabilityMeasure I, actions μ 0 = ν := by
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨r, hr, he⟩ := (apex_iff κ p.lottery p.plan).mp p.plays
    exact ⟨_, (outcome_of_plan p hr he).symm⟩
  rintro ⟨μ, rfl⟩
  exact ⟨matchProfile hk μ, match_outcome hk μ⟩

/-- At a positive price the source records precisely the constant matches. -/
theorem source_laws (hk : 0 < κ) (ν : ProbabilityMeasure Outcome) :
    (∃ p : (decreasing κ).cocone.pt.Profile 0, Attained (decreasing κ).cocone p ∧
      (decreasing κ).outcome p = ν) ↔
      ∃ a : I, actions (diracProba a) 0 = ν := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hz := ((attained_iff hk.le p).mp hp).resolve_left (lt_irrefl _)
    have e := hz.resolve_left hk.ne'
    obtain ⟨r, hr, he⟩ := (apex_iff κ p.lottery p.plan).mp p.plays
    refine ⟨r 0, Eq.trans ?_ (outcome_of_plan p hr he).symm⟩
    have hm : p.lottery.map r = diracProba (r 0) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [e]
      change Measure.map r (Measure.dirac 0) = _
      exact Measure.map_dirac _
    exact congrArg (fun μ ↦ actions μ 0) hm.symm
  rintro ⟨a, rfl⟩
  let p : (decreasing κ).cocone.pt.Profile 0 :=
    ⟨diracProba (0 : I), fun _ ↦ matchAt a, (apex_iff κ _ _).mpr
      ⟨fun _ ↦ a, measurable_const, rfl⟩⟩
  refine ⟨p, (attained_iff hk.le p).mpr (.inr (.inr rfl)),
    (outcome_of_plan p (r := fun _ ↦ a) measurable_const rfl).trans ?_⟩
  have hm : (diracProba (0 : I)).map (fun _ ↦ a) = diracProba a := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_dirac _
  exact congrArg (fun μ ↦ actions μ 0) hm

/-- Failure persists after recording only realized physical actions.
No alternative attained profile produces the desired uniform law. -/
theorem missed_uniform (hk : 0 < κ) :
    actions uniform 0 ∈ range ((decreasing κ).outcome (ε := 0)) ∧
    ¬ ∃ p : (decreasing κ).cocone.pt.Profile 0, Attained (decreasing κ).cocone p ∧
      (decreasing κ).outcome p = actions uniform 0 := by
  refine ⟨⟨_, match_outcome hk.le uniform⟩, fun h ↦ ?_⟩
  obtain ⟨a, ha⟩ := (source_laws hk _).mp h
  apply uniform_diffuse a
  exact (marginalized uniform 0 false).symm.trans
    ((congrArg (fun μ : ProbabilityMeasure Outcome ↦ μ.map (fun z ↦ z.2 false)) ha.symm).trans
      (marginalized (diracProba a) 0 false))

end Price

end ShrinkingInterval

end MathEconLib.VanishingSignals
