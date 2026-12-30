/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.ForMathlib.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Barycenters of weak laws

Composing a weakly continuous, measurable probability kernel with
a random input gives a weakly continuous map of input laws.
-/

@[expose] public section

open ProbabilityTheory Set

namespace MeasureTheory

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The Bochner integral against the law obtained by sampling twice. -/
theorem Measure.integral_bind [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} {f : X → Measure Y} (hf : Measurable f)
    {g : Y → E} (hi : Integrable g (μ.bind f)) :
    ∫ y, g y ∂μ.bind f = ∫ x, ∫ y, g y ∂f x ∂μ := by
  let κ := Kernel.const Unit μ
  let η : Kernel X Y := ⟨f, hf⟩
  have hk : Integrable g ((η.comp κ) ()) := by
    rw [Kernel.comp_apply]
    exact hi
  exact Kernel.integral_comp hk

namespace ProbabilityMeasure

theorem toMeasure_join_map (μ : ProbabilityMeasure X) {f : X → ProbabilityMeasure Y}
    (hf : Measurable f) :
    ((μ.map f).join : Measure Y) = (μ : Measure X).bind (fun x ↦ (f x : Measure Y)) := by
  change (((μ : Measure X).map f).map toMeasure).join = _
  rw [Measure.map_map measurable_toMeasure hf]
  rfl

theorem integral_join_map [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ProbabilityMeasure X} {f : X → ProbabilityMeasure Y} (hf : Measurable f)
    {g : Y → E} (hi : Integrable g ((μ.map f).join : Measure Y)) :
    ∫ y, g y ∂((μ.map f).join : Measure Y) =
      ∫ x, ∫ y, g y ∂(f x : Measure Y) ∂(μ : Measure X) := by
  rw [toMeasure_join_map μ hf] at hi ⊢
  exact Measure.integral_bind (measurable_toMeasure.comp hf) hi

variable [TopologicalSpace X] [TopologicalSpace Y]
    [OpensMeasurableSpace X] [OpensMeasurableSpace Y]

/-- Continuity of the action of a Feller kernel on probability laws. -/
theorem continuous_join_map {f : X → ProbabilityMeasure Y} (hf : Measurable f)
    (hc : Continuous f) : Continuous (fun μ : ProbabilityMeasure X ↦ (μ.map f).join) := by
  apply continuous_iff_forall_continuous_integral.mpr
  intro g
  let ψ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ ∫ y, g y ∂(f x : Measure Y))
    ((continuous_integral_boundedContinuousFunction g).comp hc) ‖g‖ (fun x ↦ by
      simpa using norm_integral_le_of_norm_le_const (μ := (f x : Measure Y))
        (Filter.Eventually.of_forall g.norm_coe_le_norm))
  refine (continuous_integral_boundedContinuousFunction ψ).congr fun μ ↦ ?_
  exact (integral_join_map hf (g.integrable _)).symm

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
theorem continuous_join [OpensMeasurableSpace (ProbabilityMeasure Y)] :
    Continuous (join (α := Y)) := by
  refine (continuous_join_map (measurable_id (α := ProbabilityMeasure Y)) continuous_id).congr
    fun μ ↦ ?_
  have he : μ.map id = μ := toMeasure_injective Measure.map_id
  exact congrArg join he

end ProbabilityMeasure

end MeasureTheory
