/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.CompactSelection
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith

/-!
# Weak convergence and equality on the support

Two tests used for public play. Pointwise convergence of a coupling
gives weak convergence, and a continuous upper bound that binds on
average binds everywhere on the support.
-/

@[expose] public section

open MeasureTheory Topology Filter Set Metric

namespace MeasureTheory

variable {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- Weak convergence follows from a coupling on any fixed probability space. -/
theorem tendsto_map_of_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    {f : ℕ → Ω → Z} {g : Ω → Z} (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (h : ∀ᵐ x ∂(μ : Measure Ω), Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ μ.map (f n)) atTop (𝓝 (μ.map g)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro u
  have he (v : Ω → Z) (hv : Measurable v) :
      ∫ z, u z ∂(μ.map v : Measure Z) = ∫ x, u (v x) ∂(μ : Measure Ω) :=
    integral_map hv.aemeasurable u.continuous.aestronglyMeasurable
  simp only [fun n ↦ he (f n) (hf n), he g hg]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ ‖u‖)
    (fun n ↦ (u.continuous.measurable.comp (hf n)).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ Eventually.of_forall fun x ↦ u.norm_coe_le_norm _)
    (h.mono fun x hx ↦ (u.continuous.tendsto _).comp hx)
variable [CompactSpace Z]

/-- An almost sure upper bound attained in expectation binds everywhere on the support. -/
theorem eq_integral_on_support {μ : ProbabilityMeasure Z} {g : Z → ℝ} (hg : Continuous g)
    (h : ∀ᵐ z ∂(μ : Measure Z), g z ≤ ∫ x, g x ∂(μ : Measure Z)) :
    ∀ z ∈ (μ : Measure Z).support, g z = ∫ x, g x ∂(μ : Measure Z) := by
  let v := ∫ x, g x ∂(μ : Measure Z)
  have hi := hg.integrable_of_hasCompactSupport (μ := (μ : Measure Z))
    (.of_compactSpace _)
  have hz : ∫ z, v - g z ∂(μ : Measure Z) = 0 := by
    rw [integral_sub (integrable_const _) hi]
    simp [v]
  have he := (integral_eq_zero_iff_of_nonneg_ae
    (h.mono fun z hle ↦ sub_nonneg.mpr hle) ((integrable_const v).sub hi)).mp hz
  exact fun _ hx ↦ Measure.support_subset_of_isClosed (μ := (μ : Measure Z))
    (isClosed_eq hg (continuous_const (y := v)))
    (show ∀ᵐ z ∂(μ : Measure Z), g z = v from
      he.mono fun z hez ↦ (sub_eq_zero.mp hez).symm) hx

end MeasureTheory
