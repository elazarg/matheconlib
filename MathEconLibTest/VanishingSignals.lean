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

-- Exact and approximate equilibrium limits diverge on the same diagram.
example :
    actions uniform 0 ∈ FullInterval.realization.exactSequentialLimits (utility 0) followers ∧
    actions uniform 0 ∈ FullInterval.realization.sequentialLimits (utility 1) followers ∧
    actions uniform 0 ∉ FullInterval.realization.exactSequentialLimits (utility 1) followers := by
  refine ⟨FullInterval.exact_free_rank _, FullInterval.approximate_rank zero_le_one _, fun h ↦ ?_⟩
  rcases (FullInterval.exact_rank_iff zero_le_one _).mp h with he | ⟨r, hr⟩
  · exact one_ne_zero he
  exact uniform_diffuse r hr

-- Exercise the general categorical criterion at the full game.
example : FullInterval.realization.exactSequentialLimits (overPayoff I false) (overPayoff I) ≠
    {ν | Followers.SequentialLaw (overPayoff I false) (overPayoff I) id ν 0} := by
  have : CompactSpace Ramp.K := isCompact_iff_compactSpace.mp Ramp.compact
  exact mt FullInterval.realization.preserves_iff_exact_matching.mpr FullInterval.not_preserved

-- Equilibria commute with this game colimit even though observations
-- on the metric quotient cannot support the uniform equilibrium law.
example :
    PreservesColimit FullInterval.costless.games (PublicGame.equilibria 0) ∧
      ¬ PreservesColimit FullInterval.system.diagram (forget₂ MetCat TopCat) :=
  ⟨FullInterval.equilibrium_colimit.2.1, FullInterval.not_preserved⟩

-- Check the class of the original strategies in the equilibrium colimit.
example (n : ℕ) :
    (PublicGame.equilibria 0).map (FullInterval.costless.cocone.ι.app n)
      (FullInterval.decoderAt uniform n) = FullInterval.decoderLimit uniform ∧
    FullInterval.costless.outcome (FullInterval.decoderLimit uniform) = actions uniform 0 :=
  ⟨FullInterval.transport_decoder _ _, FullInterval.decoder_outcome _⟩

-- All positive tolerances work, yet the canonical map misses points at zero.
example :
    (∀ ε > 0, PreservesColimit (Price.decreasing 1).games (PublicGame.equilibria ε)) ∧
      ¬ Function.Surjective
        (colimitLimToLimitColim (PublicGame.regretDiagram (Price.decreasing 1).games 0)) := by
  obtain ⟨_, _, h, _, _, hs⟩ := Price.strict one_pos
  exact ⟨h, hs⟩

-- Substituting a different profile cannot recover the missing outcome.
example : actions uniform 0 ∈ range ((Price.decreasing 1).outcome (ε := 0)) ∧
    ¬ ∃ p : (Price.decreasing 1).cocone.pt.Profile 0,
      PublicGame.Attained (Price.decreasing 1).cocone p ∧
        (Price.decreasing 1).outcome p = actions uniform 0 :=
  Price.missed_uniform one_pos

-- The given arrows can carry a random rank at zero. Choosing a new
-- encoding at each scale works even at the opposite endpoint.
example :
    diagonalAt (0 : I) uniform ∈
      FullInterval.realization.exactSequentialLimits (utility 0) followers ∧
    diagonalAt (1 : I) uniform ∉
      FullInterval.realization.exactSequentialLimits (utility 0) followers ∧
    FullInterval.ContinuousLimit (diagonalAt (1 : I) uniform) :=
  ⟨(FullInterval.three_predictions 0).2.1.mpr rfl,
    mt (FullInterval.three_predictions 1).2.1.mp one_ne_zero,
    (FullInterval.three_predictions 1).2.2⟩

end ShrinkingSignals

section Comparison

open unitInterval IntervalPlay Matching
open scoped Rescaling.StageBorel

open ShrinkingInterval in
-- The literal endpoints at the first scale give the general obstruction.
example : Observation.VanishingPair system.diagram := by
  let s := Observation.responses system.topCocone (ContinuousMap.id I)
  refine ⟨s, 0, send 0 0, send 0 1, decode_send 0 0, decode_send 0 1, ?_⟩
  exact (MetCat.colimit_eq_iff projection.metricColimit _ _).mp (show () = () from rfl)

open ShrinkingInterval in
-- The stage test sees the failure without supplying a plan on the Top colimit.
example : ¬ ∀ (s : Observation.Decoder system.diagram) (i : ℕ) (a b : system.diagram.obj i),
    Followers.SequentialLaw (overPayoff projection.metricCocone.pt false)
      (overPayoff projection.metricCocone.pt) id
      (s.report (Observation.metricLeg projection.metricCocone i) (pairLaw a b)) 0 := by
  have : CompactSpace system.topCocone.pt := inferInstanceAs (CompactSpace I)
  have : T2Space system.topCocone.pt := inferInstanceAs (T2Space I)
  exact mt (Observation.preserves_iff_stage_pairs system.topColimit
    projection.metricColimit).mpr not_preserved

open FullInterval in
example : IsPullback usedLabels collapseUsed collapseAll usedPoint ∧
    IsPushout usedLabels collapseUsed collapseAll usedPoint :=
  ⟨used_pullback, used_pushout⟩

open FullInterval in
-- The universal property rules out replacing the rank plan even if
-- the physical players choose new strategies for each lottery.
example : ¬ ∀ ρ, Followers.SequentialLaw (overPayoff I false) (overPayoff I)
    id (matchingLaw readRank.hom ρ) 0 := by
  intro h
  obtain ⟨g, hg, _⟩ := (physical_plan_iff readRank.hom).mp h
  exact rank_does_not_descend g hg

end Comparison

#print axioms MathEconLib.VanishingSignals.FullInterval.pushout_test
#print axioms MathEconLib.VanishingSignals.Observation.preserves_iff_sequential
#print axioms MathEconLib.VanishingSignals.Observation.preserves_iff_stage_pairs

section GameColimits

open unitInterval FullInterval Ramp IntervalPlay Matching

-- Both choices give colimiting cocones. Exactly one reports the
-- physical limits. The explicit homeomorphism uses width one half.
example :
    Nonempty (IsColimit costless.cocone) ∧ costless.ReportsLimit costless.cocone ∧
    ∃ c : Cocone costless.games, c.pt = plain ∧ Nonempty (IsColimit c) ∧
      ¬ costless.ReportsLimit c := by
  let e := Ramp.homeomorph (Ramp.width_pos 0) (Ramp.width_lt 0)
  exact ⟨⟨costless.gameColimit⟩, costless.reports_limit, renamedCocone e, rfl,
    ⟨renamedColimit e⟩, renamed_not_reporting e⟩

example (s : (costless.games ⋙ PublicGame.equilibria 0).sections) (i : ℕ) :
    Tendsto (fun j ↦ gameOutcome (s.val j)) atTop
      (𝓝 (gameOutcome ((PublicGame.equilibria 0).map (costless.cocone.ι.app i) (s.val i)))) :=
  (reports_iff_compatible _).mp costless.reports_limit s i

-- Even a game isomorphism to the physical interval changes this law.
example (e : K ≃ₜ I) :
    plainOutcome ((decoderLimit uniform).transport (FullInterval.rename e).hom) ≠
      actions uniform 0 := by
  rw [← decoder_outcome]
  exact decoder_changes _

example :
    {ν | Followers.SequentialLaw (utility 0) followers id ν 0} ⊂
    {ν | Followers.SequentialLaw (utility 0) followers
      (splitSpace.physical (0 : I) (1 : I)) ν 0} :=
  strict_laws

end GameColimits

#print axioms MathEconLib.VanishingSignals.FullInterval.reports_iff_compatible
#print axioms MathEconLib.VanishingSignals.FullInterval.reported_range

section BorelObservations

open unitInterval

open ShrinkingInterval in
-- In the original question even the Borel comparison fails.
example : ¬ PreservesColimit system.diagram (forget₂ MetCat TopCat ⋙ Borel) := by
  intro h
  have hi := Observation.injective_of_meas system.topColimit projection.metricColimit h
  apply zero_ne_one (α := I)
  exact hi (a₁ := (0 : I)) (a₂ := (1 : I)) (Subsingleton.elim (α := Unit) _ _)

-- The finite subsets of a convergent sequence give
-- different topologies with the same Borel observations.
example :
    let X := insert (0 : ℝ) (range fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
    ¬ PreservesColimit (FiniteSignals.diagram ↥X) (forget₂ MetCat TopCat) ∧
      PreservesColimit (FiniteSignals.diagram ↥X) (forget₂ MetCat TopCat ⋙ Borel) ∧
      ¬ Observation.VanishingPair (FiniteSignals.diagram ↥X) := by
  let f (n : ℕ) := 1 / ((n : ℝ) + 1)
  let X := insert (0 : ℝ) (range f)
  have hf : Function.Injective f := by
    intro i j hij
    simp only [f, one_div, inv_inj, add_left_inj, Nat.cast_inj] at hij
    exact hij
  have : CompactSpace ↥X := isCompact_iff_compactSpace.mp
    (show Tendsto f atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).isCompact_insert_range
  have : Countable ↥X := ((countable_range f).insert 0).to_subtype
  have : Infinite ↥X :=
    ((infinite_range_of_injective hf).mono (subset_insert (0 : ℝ) (range f))).to_subtype
  obtain ⟨ht, hm, hv, _⟩ := FiniteSignals.separation ↥X
  exact ⟨ht, hm, hv⟩

end BorelObservations

#print axioms MathEconLib.VanishingSignals.Observation.preserves_meas_iff_sequential
#print axioms MathEconLib.VanishingSignals.FiniteSignals.separation
