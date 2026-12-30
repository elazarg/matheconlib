/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.Mixture
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Uniform bounds for Borel payoffs and variation

The variation norm here tests all measurable rewards bounded by one.
For probabilities it equals twice the convention based on events. The
same error controls all such payoffs and survives taking kernel means.
-/

@[expose] public section

open Set MeasureTheory Filter Topology Function

noncomputable section

namespace MathEconLib.VanishingSignals.Dynamic

open ProbabilityTheory

/-- A Borel function with a specified absolute bound. -/
structure TestFunction {A : Type*} [MeasurableSpace A] (f : A → ℝ) (L : ℝ) : Prop where
  measurable : Measurable f
  bound : ∀ a, |f a| ≤ L

namespace TestFunction

variable {A I : Type*} [MeasurableSpace A] [MeasurableSpace I] {L : ℝ}

theorem integrable {f : A → ℝ} (h : TestFunction f L) (μ : Measure A) [IsFiniteMeasure μ] :
    Integrable f μ :=
  .of_bound h.measurable.aestronglyMeasurable L
    (.of_forall fun a ↦ by simpa using h.bound a)

theorem integral_bound {f : A → ℝ} (h : TestFunction f L) (μ : ProbabilityMeasure A) :
    |∫ a, f a ∂(μ : Measure A)| ≤ L := by
  simpa using norm_integral_le_of_norm_le_const (μ := (μ : Measure A)) (f := f)
    (.of_forall fun a ↦ show ‖f a‖ ≤ L by simpa using h.bound a)

theorem section_left {f : I × A → ℝ} (h : TestFunction f L) (i : I) :
    TestFunction (fun a ↦ f (i, a)) L :=
  ⟨h.measurable.comp measurable_prodMk_left, fun a ↦ h.bound (i, a)⟩

theorem mean {f : I × A → ℝ} (h : TestFunction f L) {ρ : I → ProbabilityMeasure A}
    (hρ : Measurable ρ) : TestFunction (fun i ↦ ∫ a, f (i, a) ∂(ρ i : Measure A)) L := by
  let κ : Kernel I A := ⟨fun i ↦ (ρ i : Measure A), measurable_subtype_coe.comp hρ⟩
  have : IsMarkovKernel κ := ⟨fun i ↦ (ρ i).property⟩
  exact ⟨(h.measurable.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable,
    fun i ↦ (h.section_left i).integral_bound _⟩

end TestFunction

/-- Variation norm tested against bounded Borel rewards. The scaling
parameter lets the same estimate apply to any continuous path test. -/
def VariationLE {Y : Type*} [MeasurableSpace Y] (ε : ℝ) (μ ν : ProbabilityMeasure Y) :=
  ∀ (g : Y → ℝ) (L : ℝ), 0 ≤ L → TestFunction g L →
    |(∫ y, g y ∂(μ : Measure Y)) - ∫ y, g y ∂(ν : Measure Y)| ≤ ε * L

variable {Y : Type*} [MeasurableSpace Y]

lemma VariationLE.mono {Y : Type*} [MeasurableSpace Y] {μ ν : ProbabilityMeasure Y}
    {δ ε : ℝ} (h : VariationLE δ μ ν) (he : δ ≤ ε) : VariationLE ε μ ν :=
  fun g L hL hg ↦ (h g L hL hg).trans (mul_le_mul_of_nonneg_right he hL)

theorem VariationLE.compare {μ ν : ProbabilityMeasure Y} {δ L e : ℝ}
    (h : VariationLE δ μ ν) {f g : Y → ℝ} (hf : TestFunction f L)
    (hg : TestFunction g L) (hL : 0 ≤ L) (hd : ∀ x, |f x - g x| ≤ e) :
    |(∫ x, f x ∂(μ : Measure Y)) - ∫ x, g x ∂(ν : Measure Y)| ≤ e + δ * L := by
  refine (abs_sub_le _ (∫ x, g x ∂(μ : Measure Y)) _).trans
    (add_le_add ?_ (h g L hL hg))
  rw [← integral_sub (hf.integrable _) (hg.integrable _)]
  exact (TestFunction.mk (hf.measurable.sub hg.measurable) hd).integral_bound μ

theorem variation_mix_bound (t : unitInterval) (μ ν : ProbabilityMeasure Y) :
    VariationLE (2 * (t : ℝ)) μ (mix t μ ν) := by
  intro g L _ hg
  rw [mix_integral t μ ν (hg.integrable _) (hg.integrable _)]
  have hμ := abs_le.mp (hg.integral_bound μ)
  have hν := abs_le.mp (hg.integral_bound ν)
  apply abs_le.mpr
  constructor <;> nlinarith [t.2.1]

end MathEconLib.VanishingSignals.Dynamic
