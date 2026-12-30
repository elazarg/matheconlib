/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Weak stability of uniformly close pushforwards

On a compact metric target, a uniformly small change in a measurable
map preserves any weak limit of the image laws. The source laws may vary
arbitrarily. No countability assumption on the filter is needed.
-/

@[expose] public section

open Filter Topology Set

namespace MeasureTheory

variable {J Y Z : Type*} [MeasurableSpace Y] [MetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {l : Filter J} {μ : J → ProbabilityMeasure Y}
    {ν : ProbabilityMeasure Z} {f : J → Y → Z} {g : Y → Z}

/-- Both observations and the source distribution can change. At each
precision it suffices that eventually the observations are almost
surely within that precision. -/
theorem tendsto_map_of_eventually_close_ae {p : J → Y → Z}
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (p i))
    (h : ∀ δ > 0, ∀ᶠ i in l, ∀ᵐ y ∂(μ i : Measure Y), dist (p i y) (f i y) < δ)
    (ht : Tendsto (fun i ↦ (μ i).map (p i)) l (𝓝 ν)) :
    Tendsto (fun i ↦ (μ i).map (f i)) l (𝓝 ν) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at ht ⊢
  intro u
  have hu := CompactSpace.uniformContinuous_of_continuous u.continuous
  have hi (m : ProbabilityMeasure Y) {p : Y → Z} (hp : Measurable p) :
      Integrable (fun y ↦ u (p y)) (m : Measure Y) :=
    .of_bound (u.continuous.measurable.comp hp).aestronglyMeasurable ‖u‖
      (.of_forall fun y ↦ u.norm_coe_le_norm _)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hd, hu'⟩ := Metric.uniformContinuous_iff.mp hu _ (half_pos hε)
  filter_upwards [h δ hd,
    Metric.tendsto_nhds.mp (ht u) _ (half_pos hε)] with i he h₁
  refine (dist_triangle _ _ _).trans_lt
    ((add_lt_add_of_le_of_lt ?_ h₁).trans_eq (add_halves ε))
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [integral_map (hf i).aemeasurable u.continuous.aestronglyMeasurable,
    integral_map (hg i).aemeasurable u.continuous.aestronglyMeasurable, dist_eq_norm,
    ← integral_sub (hi _ (hf i)) (hi _ (hg i))]
  simpa using norm_integral_le_of_norm_le_const (μ := (μ i : Measure Y))
    (f := fun y ↦ u (f i y) - u (p i y))
    (he.mono fun _ hy ↦ by rw [← dist_eq_norm,dist_comm]; exact (hu' hy).le)

theorem tendsto_map_of_tendstoUniformly (hf : ∀ i, Measurable (f i)) (hg : Measurable g)
    (h : TendstoUniformly f g l) (ht : Tendsto (fun i ↦ (μ i).map g) l (𝓝 ν)) :
    Tendsto (fun i ↦ (μ i).map (f i)) l (𝓝 ν) :=
  tendsto_map_of_eventually_close_ae hf (fun _ ↦ hg)
    (fun δ hd ↦ (Metric.tendstoUniformly_iff.mp h δ hd).mono fun _ he ↦ .of_forall he) ht

end MeasureTheory
