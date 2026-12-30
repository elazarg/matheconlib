/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import MathEconLib.ForMathlib.ProbabilityMeasure
public import MathEconLib.ForMathlib.MeasureTheory.UniformPushforward
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Borel families of weak laws

Separate probability laws by countably many bounded continuous integrals.
This lets us use the weak Borel structure for parameterized pushforwards,
without assuming any continuity of the strategies being integrated.
-/

@[expose] public section

open Set Filter MeasureTheory Topology TopologicalSpace Function

namespace MeasureTheory

variable {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- Countably many continuous integrals suffice to separate all probability
laws on a compact metric space. The tests depend only on the space. -/
theorem ProbabilityMeasure.exists_countable_separating_tests :
    ∃ S : Set (BoundedContinuousFunction Z ℝ), S.Countable ∧
      ∀ μ ν : ProbabilityMeasure Z, (∀ g ∈ S,
        ∫ z, g z ∂(μ : Measure Z) = ∫ z, g z ∂(ν : Measure Z)) → μ = ν := by
  let := metrizableSpaceMetric (ProbabilityMeasure Z)
  let U (g : BoundedContinuousFunction Z ℝ) :=
    {p : ProbabilityMeasure Z × ProbabilityMeasure Z |
      (∫ z, g z ∂(p.1 : Measure Z)) ≠ ∫ z, g z ∂(p.2 : Measure Z)}
  have ho (g) : IsOpen (U g) := by
    have hc := ProbabilityMeasure.continuous_integral_boundedContinuousFunction g
    exact (isClosed_eq (hc.comp continuous_fst) (hc.comp continuous_snd)).isOpen_compl
  let A := {p : ProbabilityMeasure Z × ProbabilityMeasure Z | p.1 ≠ p.2}
  have hs : A ⊆ ⋃ g, U g := by
    rintro ⟨μ, ν⟩ h
    by_contra hn
    apply h
    apply (ProbabilityMeasure.toFiniteMeasure_isEmbedding Z).injective
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro g
    by_contra hg
    exact hn (mem_iUnion.mpr ⟨g, hg⟩)
  obtain ⟨S, hS, hsub⟩ := (HereditarilyLindelofSpace.isLindelof A).elim_countable_subcover U ho hs
  refine ⟨S, hS, fun μ ν h ↦ ?_⟩
  by_contra hn
  obtain ⟨g, hg, he⟩ := mem_iUnion₂.mp (hsub (show (μ, ν) ∈ A from hn))
  exact he (h g hg)

/-- On compact metric spaces the Giry σ-algebra is the weak Borel σ-algebra.
Only installed locally to avoid changing instance search downstream. -/
theorem borelSpace_probabilityMeasure : BorelSpace (ProbabilityMeasure Z) := by
  let := metrizableSpaceMetric (ProbabilityMeasure Z)
  let M := ProbabilityMeasure.instMeasurableSpace (Ω := Z)
  have forward : @Measurable (ProbabilityMeasure Z) (ProbabilityMeasure Z)
      (borel _) M id := by
    let : MeasurableSpace (ProbabilityMeasure Z) := borel _
    have : BorelSpace (ProbabilityMeasure Z) := ⟨rfl⟩
    have hm : Measurable (fun μ : ProbabilityMeasure Z ↦ (μ : Measure Z)) := by
      apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
        BorelSpace.measurable_eq isPiSystem_isOpen
      intro s hs
      apply LowerSemicontinuous.measurable
      exact lowerSemicontinuous_iff_le_liminf.mpr fun μ ↦
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto (tendsto_id (x := 𝓝 μ)) hs
    exact hm.subtype_mk
  obtain ⟨S, hS, hs⟩ := ProbabilityMeasure.exists_countable_separating_tests (Z := Z)
  have : Countable S := hS.to_subtype
  let e (μ : ProbabilityMeasure Z) (g : S) := ∫ z, g.val z ∂(μ : Measure Z)
  have he : Continuous e := continuous_pi fun g ↦
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction g.val
  have hi : Injective e := fun μ ν h ↦ hs μ ν fun g hg ↦ congrFun h ⟨g, hg⟩
  have hem : @MeasurableEmbedding (ProbabilityMeasure Z) (S → ℝ) (borel _) _ e := by
    let : MeasurableSpace (ProbabilityMeasure Z) := borel _
    have : BorelSpace (ProbabilityMeasure Z) := ⟨rfl⟩
    exact he.measurableEmbedding hi
  have backward : @Measurable (ProbabilityMeasure Z) (ProbabilityMeasure Z)
      M (borel _) id := by
    apply (@MeasurableEmbedding.measurable_comp_iff _ _ _ M (borel _) _ id e hem).mp
    apply Measurable.of_eval
    intro g
    exact ProbabilityMeasure.measurable_integral g.val.continuous.measurable
      (isCompact_range g.val.continuous).isBounded
  exact ⟨le_antisymm (fun _ h ↦ forward h) (fun _ h ↦ backward h)⟩

open ProbabilityTheory

/-- A jointly Borel record can be pushed forward against a varying Borel reference. -/
theorem measurable_probabilityMeasure_map {P Y W : Type*} [MeasurableSpace P] [MeasurableSpace Y]
    [MeasurableSpace W] {ρ : P → ProbabilityMeasure Y} (hρ : Measurable ρ)
    {f : P × Y → W} (hf : Measurable f) :
    Measurable (fun p ↦ (ρ p).map (fun y ↦ f (p, y))) := by
  let κ : Kernel P Y := ⟨fun p ↦ (ρ p : Measure Y), measurable_subtype_coe.comp hρ⟩
  have : IsMarkovKernel κ := ⟨fun p ↦ (ρ p).property⟩
  have hm : Measurable (fun p ↦ ((ρ p).map (fun y ↦ f (p, y)) : Measure W)) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have he (p : P) := Measure.map_apply (μ := (ρ p : Measure Y))
      (show Measurable (fun y ↦ f (p, y)) from hf.comp measurable_prodMk_left) hs
    simp only [ProbabilityMeasure.toMeasure_map, he]
    exact Kernel.measurable_kernel_prodMk_left (κ := κ) (hf hs)
  exact hm.subtype_mk

/-- Uniformly close Borel records have weakly close laws, even when their
reference measure and the comparison records all vary. -/
theorem tendsto_map_of_dist_le_ae {Y : Type*} [MeasurableSpace Y] {ρ : ℕ → ProbabilityMeasure Y}
    {f g : ℕ → Y → Z} (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n))
    {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0))
    (h : ∀ n, ∀ᵐ y ∂(ρ n : Measure Y), dist (f n y) (g n y) ≤ δ n)
    {μ : ProbabilityMeasure Z} (ht : Tendsto (fun n ↦ (ρ n).map (f n)) atTop (𝓝 μ)) :
    Tendsto (fun n ↦ (ρ n).map (g n)) atTop (𝓝 μ) :=
  tendsto_map_of_eventually_close_ae hg hf (fun _ hδ ↦
    (hd.eventually (gt_mem_nhds hδ)).mono fun n hn ↦
      (h n).mono fun _ hy ↦ hy.trans_lt hn) ht

/-- Uniformly close Borel records have weakly close laws, even when their
reference measure and the comparison records all vary. -/
theorem tendsto_map_of_dist_le {Y : Type*} [MeasurableSpace Y] {ρ : ℕ → ProbabilityMeasure Y}
    {f g : ℕ → Y → Z} (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n))
    {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0))
    (h : ∀ n y, dist (f n y) (g n y) ≤ δ n)
    {μ : ProbabilityMeasure Z} (ht : Tendsto (fun n ↦ (ρ n).map (f n)) atTop (𝓝 μ)) :
    Tendsto (fun n ↦ (ρ n).map (g n)) atTop (𝓝 μ) :=
  tendsto_map_of_dist_le_ae hf hg hd (fun n ↦ .of_forall (h n)) ht

end MeasureTheory
