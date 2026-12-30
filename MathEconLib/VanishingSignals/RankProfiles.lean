/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.MatchingObservations
public import MathEconLib.VanishingSignals.SequentialProfile

/-!
# Observable ranks characterize matching profiles and outcomes

On the credible graph every continuation is a pure match. A Borel
continuation therefore comes from one Borel rank. For a sender whose
payoff on that graph depends only on the physical move, the remaining
incentive condition tests this physical payoff against its mean.
-/

@[expose] public section

open MeasureTheory Set Topology Filter Function unitInterval MathEconLib.GameTheory
open scoped MathEconLib.VanishingSignals.Dynamic

noncomputable section

namespace MathEconLib.VanishingSignals.Matching

open IntervalPlay PublicModel TopologicalSpace

set_option synthInstance.maxSize 1024

variable {K X : Type*} [MeasurableSpace K] [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]

lemma continuous_rank_mean : Continuous mean := by
  have h : Continuous (fun μ : ProbabilityMeasure I ↦ ∫ r, (r : ℝ) ∂(μ : Measure I)) :=
    ProbabilityMeasure.continuous_integral_continuousMap
      (⟨Subtype.val, continuous_subtype_val⟩ : C(I, ℝ))
  exact h.subtype_mk _

/-- Recover the rank from one of the two prescribed distributions. -/
theorem rank_plan {s : K → Profile} (hs : Measurable s)
    (hp : ∀ a, ∃ r, s a = matchAt r) :
    ∃ r : K → I, Measurable r ∧ s = matchAt ∘ r := by
  refine ⟨fun a ↦ mean (s a false),
    continuous_rank_mean.measurable.comp ((measurable_pi_apply false).comp hs), ?_⟩
  funext a
  obtain ⟨r, hr⟩ := hp a
  simp only [comp_apply, hr, matchAt, mean_dirac]

variable {q : K → X} {ρ : ProbabilityMeasure K} {s : K → Profile}

/-- A general sender on the matching graph. Payoffs away from the graph
can depend on all coordinates. -/
theorem rank_profile_iff (hq : Measurable q) (G : Sender X Profile) (u : C(X, ℝ))
    (hr : ∀ x α, G.regret (x, α) = 0 ↔ ∃ r, α = matchAt r)
    (hu : ∀ a r, G.payoff (q a, matchAt r) = u (q a)) :
    G.model.Plays q ρ s 0 ↔
      (∃ r : K → I, Measurable r ∧ s = matchAt ∘ r) ∧
        ∀ a, u (q a) ≤ ∫ x, u x ∂(ρ.map q : Measure X) := by
  have val {r : K → I} (h : Measurable r) :
      G.value (markedLaw q ρ (matchAt ∘ r)) = ∫ x, u x ∂(ρ.map q : Measure X) := by
    rw [Sender.value, markedLaw, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      integral_map (hq.prodMk (continuous_matchAt.measurable.comp h)).aemeasurable
        G.continuous_payoff.aestronglyMeasurable,
      integral_map hq.aemeasurable u.continuous.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun a ↦ hu a (r a))
  constructor
  · rintro ⟨hs, _, he⟩
    simp_rw [Sender.loss_iff, hr] at he
    obtain ⟨r, hm, rfl⟩ := rank_plan hs (fun a ↦ (he a).1)
    exact ⟨⟨r, hm, rfl⟩, fun a ↦ (hu a (r a)).symm.trans_le ((he a).2.trans_eq (val hm))⟩
  rintro ⟨⟨r, hm, rfl⟩, hi⟩
  refine ⟨continuous_matchAt.measurable.comp hm, mem_univ _, fun a ↦ ?_⟩
  rw [Sender.loss_iff, hr, val hm, comp_apply, hu]
  exact ⟨⟨r a, rfl⟩, hi a⟩

/-- In the free game all measurable ranks work and they exhaust the
exact profiles. -/
theorem free_profile_iff (hq : Measurable q) :
    (over X).model.Plays q ρ s 0 ↔ ∃ r : K → I, Measurable r ∧ s = matchAt ∘ r := by
  rw [rank_profile_iff hq (over X) 0 over_regret (fun a r ↦ over_match (q a) r)]
  simp

variable [TopologicalSpace K] [MeasurableSingletonClass K] [SeparableSpace K]

/-- A complete description of sequential laws on any observation space. -/
theorem free_law_iff (hq : Measurable q) {ν : ProbabilityMeasure (Followers.Actions X Action)} :
    Followers.SequentialLaw (overPayoff X false) (overPayoff X) q ν 0 ↔
      ∃ (ρ : ProbabilityMeasure K) (r : K → I), Measurable r ∧
        ρ.map (fun a ↦ (q a, fun _ : Bool ↦ r a)) = ν := by
  rw [Followers.law_iff_profile]
  constructor
  · rintro ⟨μ, t, ht, rfl⟩
    obtain ⟨r, h, rfl⟩ := (free_profile_iff hq).mp ((Followers.profile_iff _ _ hq).mp ht)
    exact ⟨μ, r, h, (realized_ranked hq h μ).symm⟩
  rintro ⟨μ, r, h, rfl⟩
  exact ⟨μ, matchAt ∘ r, (Followers.profile_iff _ _ hq).mpr
    ((free_profile_iff hq).mpr ⟨r, h, rfl⟩), realized_ranked hq h μ⟩

end MathEconLib.VanishingSignals.Matching
