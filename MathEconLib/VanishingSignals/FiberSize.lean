/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.Sampling
public import MathEconLib.VanishingSignals.RankProfiles
public import MathEconLib.VanishingSignals.PublicGame

/-!
# How much information must survive at a collapsed physical state?

The diagonal law at a fixed state is a sequential equilibrium law iff
the observation fiber has enough labels for a conull Borel subset of
the prescribed rank law. A diffuse uniform rank is possible exactly
on uncountable fibers. The result includes arbitrary off-path actions.
-/

@[expose] public section

open MeasureTheory Function Set Filter unitInterval TopologicalSpace

noncomputable section

namespace MathEconLib.VanishingSignals.Matching

open IntervalPlay
open scoped MathEconLib.VanishingSignals.Dynamic

set_option synthInstance.maxSize 1024

variable {K X : Type*} [MeasurableSpace K] [StandardBorelSpace K]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Match a given random rank at the fixed physical state. -/
def diagonalAt (x : X) (μ : ProbabilityMeasure I) :
    ProbabilityMeasure (Followers.Actions X Action) :=
  μ.map (fun r ↦ (x, fun _ : Bool ↦ r))

variable {q : K → X} {x : X} {μ : ProbabilityMeasure I}

omit [CompactSpace X] [StandardBorelSpace K] in
/-- The two marginal equations completely specify a fixed-state diagonal. -/
theorem diagonal_eq_iff (hq : Measurable q) {r : K → I} (hr : Measurable r)
    (ρ : ProbabilityMeasure K) :
    ρ.map (fun a ↦ (q a, fun _ : Bool ↦ r a)) = diagonalAt x μ ↔
      (∀ᵐ a ∂(ρ : Measure K), q a = x) ∧ ρ.map r = μ := by
  let f : K → Followers.Actions X Action := fun a ↦ (q a, fun _ ↦ r a)
  let g : I → Followers.Actions X Action := fun t ↦ (x, fun _ ↦ t)
  have hf : Measurable f := hq.prodMk (Measurable.of_eval fun _ ↦ hr)
  have hg : Measurable g := measurable_const.prodMk (Measurable.of_eval fun _ ↦ measurable_id)
  change ρ.map f = μ.map g ↔ _
  constructor
  · intro h
    constructor
    · have hm : MeasurableSet {z : Followers.Actions X Action | z.1 = x} :=
        measurable_fst (measurableSet_singleton x)
      apply (ae_map_iff hf.aemeasurable hm).mp
      rw [← ProbabilityMeasure.toMeasure_map, h, ProbabilityMeasure.toMeasure_map]
      exact (ae_map_iff hg.aemeasurable hm).mpr (Eventually.of_forall fun _ ↦ rfl)
    have he := congrArg (fun ν : ProbabilityMeasure (Followers.Actions X Action) ↦
      ν.map (fun z ↦ z.2 false)) h
    have hm : Measurable (fun z : Followers.Actions X Action ↦ z.2 false) :=
      (measurable_pi_apply false).comp measurable_snd
    rw [PublicGame.map_comp hm hf, PublicGame.map_comp hm hg] at he
    exact he.trans (PublicGame.map_id μ)
  rintro ⟨ha, rfl⟩
  rw [PublicGame.map_comp hg hr]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
  exact Measure.map_congr (ha.mono fun _ h ↦ Prod.ext h rfl)

variable [TopologicalSpace K] [SeparableSpace K]

/-- The exact label requirement for each prescribed lottery. -/
theorem fiber_size_iff (hq : Measurable q) :
    Followers.SequentialLaw (overPayoff X false) (overPayoff X) q (diagonalAt x μ) 0 ↔
      μ.Fits (q ⁻¹' {x}) := by
  rw [free_law_iff hq, ProbabilityMeasure.fits_iff (hq (measurableSet_singleton x))]
  exact exists_congr fun ρ ↦ exists_congr fun _ ↦ and_congr_right fun hr ↦
    diagonal_eq_iff hq hr ρ

/-- With countably many positive atoms and no other mass, a distinct
label is needed for each atom. This includes finite lotteries. -/
theorem atom_labels_iff (hq : Measurable q) {s : Set I} (hs : s.Countable)
    (he : ∀ᵐ r ∂(μ : Measure I), r ∈ s) (ha : ∀ r ∈ s, (μ : Measure I) {r} ≠ 0) :
    Followers.SequentialLaw (overPayoff X false) (overPayoff X) q (diagonalAt x μ) 0 ↔
      Nonempty (↥s ↪ ↥(q ⁻¹' {x})) := by
  rw [fiber_size_iff hq]
  constructor
  · rintro ⟨t, _, ht, ⟨e⟩⟩
    have h : s ⊆ t := by
      intro a hav
      by_contra hna
      exact ha a hav (measure_mono_null (singleton_subset_iff.mpr hna) (ae_iff.mp ht))
    exact ⟨(Set.embeddingOfSubset _ _ h).trans e⟩
  exact fun h ↦ ⟨s, hs.measurableSet, he, h⟩

/-- A continuous uniform rank requires an uncountable fiber. -/
theorem uniform_iff (hq : Measurable q) :
    Followers.SequentialLaw (overPayoff X false) (overPayoff X) q
      (diagonalAt x uniform) 0 ↔ ¬ Countable ↥(q ⁻¹' {x}) := by
  rw [fiber_size_iff hq]
  constructor
  · rintro ⟨s, _, he, ⟨e⟩⟩ hc
    have hs : s.Countable := e.countable
    obtain ⟨r, hr, hn⟩ := (he.and (hs.ae_notMem volume)).exists
    exact hn hr
  intro h
  have := (hq (measurableSet_singleton x)).standardBorel
  obtain ⟨e, he⟩ := exists_measurableEmbedding_of_not_countable (A := I) h
  exact ProbabilityMeasure.fits_of_embedding _ ⟨e, he.injective⟩

/-- Testing one uniform lottery is enough for all diagonal lotteries
at this state. -/
theorem all_ranks_iff (hq : Measurable q) :
    (∀ μ, Followers.SequentialLaw (overPayoff X false) (overPayoff X) q
      (diagonalAt x μ) 0) ↔ ¬ Countable ↥(q ⁻¹' {x}) := by
  refine ⟨fun h ↦ (uniform_iff hq).mp (h _), fun h μ ↦ (fiber_size_iff hq).mpr ?_⟩
  have := (hq (measurableSet_singleton x)).standardBorel
  obtain ⟨e, he⟩ := exists_measurableEmbedding_of_not_countable (A := I) h
  exact ProbabilityMeasure.fits_of_embedding _ ⟨e, he.injective⟩

end MathEconLib.VanishingSignals.Matching
