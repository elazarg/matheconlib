/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import MathEconLib.ForMathlib.MeasureTheory.BorelProbability
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Weak topology on random strategies

Use a compatible metric on probability measures and evaluate
jointly continuous rewards under continuously varying laws.
-/

@[expose] public section

open Set MeasureTheory Filter Topology Function TopologicalSpace Metric

noncomputable section

namespace MathEconLib.VanishingSignals.Dynamic

variable {Ω Z : Type*} [MeasurableSpace Ω]
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]

/-- Any metric inducing the weak topology suffices for uniform recovery. -/
scoped instance probabilityMetric : MetricSpace (ProbabilityMeasure Ω) :=
  metrizableSpaceMetric _

scoped instance probabilityBorel : BorelSpace (ProbabilityMeasure Ω) :=
  borelSpace_probabilityMeasure

/-- Vary the integrand and its weak law together. -/
theorem continuous_mean [TopologicalSpace Z] [SecondCountableTopology Z] [PseudoMetrizableSpace Z]
    [CompactSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {μ : Z → ProbabilityMeasure Ω} {g : Z × Ω → ℝ} (hμ : Continuous μ) (hg : Continuous g) :
    Continuous (fun z ↦ ∫ x, g (z, x) ∂(μ z : Measure Ω)) := by
  let f : C(Z × Ω, ℝ) := ⟨g, hg⟩
  have hc := (ProbabilityMeasure.continuous_integral_continuousMap f).comp
    (ProbabilityMeasure.continuous_prod.comp (continuous_diracProba.prodMk hμ))
  refine hc.congr fun z ↦ ?_
  change ∫ y, g y ∂((diracProba z).prod (μ z) : Measure (Z × Ω)) = _
  rw [ProbabilityMeasure.toMeasure_prod, show (diracProba z : Measure Z) = Measure.dirac z from rfl,
    Measure.dirac_prod, integral_map measurable_prodMk_left.aemeasurable hg.aestronglyMeasurable]

end MathEconLib.VanishingSignals.Dynamic
