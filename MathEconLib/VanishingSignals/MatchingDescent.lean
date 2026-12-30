/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.EquilibriumDescent
public import MathEconLib.VanishingSignals.MatchingObservations
public import MathEconLib.VanishingSignals.Mixture

/-!
# When do the laws of one matching strategy descend?

A Borel plan need only be tested on two-point lotteries over pairs of
labels with the same physical limit. Even after erasing all strategy
marks, independence given that limit detects every failure of descent.
-/

@[expose] public section

open MeasureTheory Set Topology Filter Function unitInterval MathEconLib.GameTheory
open scoped MathEconLib.VanishingSignals.Dynamic

noncomputable section

namespace MathEconLib.VanishingSignals.Matching

open IntervalPlay

set_option synthInstance.maxSize 512

variable {K X : Type*} [MeasurableSpace K] [MeasurableSingletonClass K]

/-- Equal chances of two labels, allowing the degenerate case. -/
def pairLaw (a b : K) :=
  mix ⟨1 / 2, by constructor <;> norm_num⟩ (diracProba a) (diracProba b)

theorem pairLaw_ae (a b : K) {p : K → Prop} :
    (∀ᵐ z ∂(pairLaw a b : Measure K), p z) ↔ p a ∧ p b := by
  have hp : ENNReal.ofReal ((1 : ℝ) / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hn : ENNReal.ofReal (1 - (1 : ℝ) / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  change (∀ᵐ z ∂ENNReal.ofReal (1 - (1 : ℝ) / 2) • Measure.dirac a +
    ENNReal.ofReal ((1 : ℝ) / 2) • Measure.dirac b, p z) ↔ _
  rw [ae_add_measure_iff, Measure.ae_ennreal_smul_measure_iff hn,
    Measure.ae_ennreal_smul_measure_iff hp]
  simp only [ae_dirac_eq, eventually_pure]

theorem pairLaw_dirac [MeasurableSpace X] [MeasurableSingletonClass X] {f : K → X}
    (hf : Measurable f) (a b : K) (x : X) :
    (pairLaw a b).map f = diracProba x ↔ f a = x ∧ f b = x := by
  rw [← pairLaw_ae a b (p := fun z ↦ f z = x)]
  constructor
  · intro h
    have h' := congrArg ProbabilityMeasure.toMeasure h
    refine (ae_map_iff hf.aemeasurable (measurableSet_singleton x)).mp ?_
    rw [ProbabilityMeasure.toMeasure_map] at h'
    rw [h']
    change ∀ᵐ y ∂Measure.dirac x, y = x
    simp [ae_dirac_eq]
  intro he
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_congr
    (show f =ᵐ[(pairLaw a b : Measure K)] fun _ ↦ x from he), Measure.map_const,
    measure_univ, one_smul]
  rfl

variable [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {q : K → X} {s : K → I}

theorem separating_pair (hq : Measurable q) (hs : Measurable s) {a b : K}
    (hab : q a = q b) (he : s a ≠ s b) :
    ¬ Followers.ConditionalProduct (Followers.realized (ranked q s (pairLaw a b))) := by
  intro hi
  obtain ⟨r, hr⟩ := ranked_dirac hq hs ((pairLaw_dirac hq a b _).mpr ⟨hab, rfl⟩) hi
  obtain ⟨ha, hb⟩ := (pairLaw_dirac hs _ _ _).mp hr
  exact he (ha.trans hb.symm)

omit [MeasurableSingletonClass K] in
/-- A factorization of the plan suffices for physical equilibrium, for
every distribution over labels. -/
theorem ranked_physical (hq : Measurable q) {g : X → I} (hg : Measurable g)
    (ρ : ProbabilityMeasure K) :
    Followers.Implements (overPayoff X false) (overPayoff X)
      (Followers.realized (ranked q (g ∘ q) ρ)) := by
  refine ⟨_, ranked_equilibrium (q := id) measurable_id hg (ρ.map q), ?_⟩
  congr 1
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ranked, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_id.prodMk (continuous_matchAt.measurable.comp hg)) hq]
  rfl

end MathEconLib.VanishingSignals.Matching
