/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.BorelProbability
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.UnitInterval

/-!
# Full support and public trembles

Mixing the strategy at each signal with a full support reference
gives one family of perturbations for the whole strategy profile.
-/

@[expose] public section

open Set Filter MeasureTheory Topology TopologicalSpace Function
open scoped ENNReal

namespace MathEconLib.VanishingSignals

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Full support with positive mass at any prescribed countable set of
observations. The measure need not be diffuse on the remaining points. -/
theorem full_reference_on {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [Nonempty X]
    [SeparableSpace X] {S : Set X} (hs : S.Countable) :
    ∃ ζ : ProbabilityMeasure X, (ζ : Measure X).IsOpenPosMeasure ∧
      ∀ x ∈ S, (ζ : Measure X) {x} ≠ 0 := by
  obtain ⟨f, hf⟩ := (hs.union (countable_range (denseSeq X))).exists_eq_range
    ⟨_, Or.inr (mem_range_self 0)⟩
  have hd : DenseRange f := Dense.mono (by rw [← hf]; exact subset_union_right)
    (denseRange_denseSeq X)
  let σ (n : ℕ) := (2 ^ (-1 - n : ℤ) : ℝ≥0∞) • Measure.dirac (f n)
  have hp : IsProbabilityMeasure (Measure.sum σ) := by
    rw [isProbabilityMeasure_iff, Measure.sum_apply _ MeasurableSet.univ]
    simpa [σ, smul_eq_mul] using ENNReal.tsum_two_zpow_neg_add_one
  have he {U : Set X} (n : ℕ) (hn : f n ∈ U) : Measure.sum σ U ≠ 0 := by
    rw [Measure.sum_apply_of_countable]
    apply ne_of_gt
    refine lt_of_lt_of_le ?_ (le_tsum (fun k ↦ σ k U) n)
    simp only [σ, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem hn, mul_one]
    exact ENNReal.zpow_pos (by norm_num) (by norm_num) _
  refine ⟨⟨_, hp⟩, ⟨fun U ho hn ↦ ?_⟩, fun x hx ↦ ?_⟩
  · obtain ⟨n, hm⟩ := hd.exists_mem_open ho hn
    exact he n hm
  · obtain ⟨n, rfl⟩ := (show x ∈ range f by rw [← hf]; exact Or.inl hx)
    exact he n rfl

/-- A full-support public randomization is available on any separable space. -/
theorem full_reference (X : Type*) [MeasurableSpace X] [TopologicalSpace X] [Nonempty X]
    [SeparableSpace X] : ∃ ζ : ProbabilityMeasure X, (ζ : Measure X).IsOpenPosMeasure := by
  obtain ⟨ζ, hζ, _⟩ := full_reference_on (X := X) countable_empty
  exact ⟨ζ, hζ⟩

/-- Containment in the unit interval packages both signs. -/
noncomputable def mix (t : unitInterval) (μ ν : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal (1 - (t : ℝ)) • (μ : Measure X) +
    ENNReal.ofReal t • (ν : Measure X), ⟨by
      simp [smul_eq_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr t.2.2) t.2.1]⟩⟩

theorem mix_self (t : unitInterval) (ν : ProbabilityMeasure X) : mix t ν ν = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [mix, ProbabilityMeasure.coe_mk, ← add_smul,
    ← ENNReal.ofReal_add (sub_nonneg.mpr t.2.2) t.2.1, sub_add_cancel,
    ENNReal.ofReal_one, one_smul]

theorem mix_zero (μ ν : ProbabilityMeasure X) : mix 0 μ ν = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  simp [mix]

lemma mix_full {t : unitInterval} (ht : 0 < (t : ℝ))
    (μ ν : ProbabilityMeasure X) [TopologicalSpace X] [hν : (ν : Measure X).IsOpenPosMeasure] :
    (mix t μ ν : Measure X).IsOpenPosMeasure := by
  refine ⟨fun U ho hn ↦ ?_⟩
  simp only [mix, ProbabilityMeasure.coe_mk, add_apply, smul_apply, smul_eq_mul]
  rw [ne_eq, add_eq_zero]
  exact fun h ↦ mul_ne_zero (ENNReal.ofReal_pos.mpr ht).ne' (hν.open_pos U ho hn) h.2

theorem measurable_mix (t : unitInterval) {μ ν : Y → ProbabilityMeasure X}
    (hμ : Measurable μ) (hν : Measurable ν) : Measurable (fun y ↦ mix t (μ y) (ν y)) := by
  have hm : Measurable (fun y ↦ (mix t (μ y) (ν y) : Measure X)) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    exact (measurable_const.mul ((Measure.measurable_coe hs).comp
      (measurable_subtype_coe.comp hμ))).add
      (measurable_const.mul ((Measure.measurable_coe hs).comp (measurable_subtype_coe.comp hν)))
  exact hm.subtype_mk

lemma mix_map (t : unitInterval) (μ ν : ProbabilityMeasure X) {f : X → Y} (hf : Measurable f) :
    (mix t μ ν).map f = mix t (μ.map f) (ν.map f) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  simp only [mix, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.coe_mk,
    Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable]

lemma mix_integral (t : unitInterval) (μ ν : ProbabilityMeasure X) {f : X → ℝ}
    (hm : Integrable f (μ : Measure X)) (hn : Integrable f (ν : Measure X)) :
    (∫ x, f x ∂(mix t μ ν : Measure X)) =
      (1 - (t : ℝ)) * (∫ x, f x ∂(μ : Measure X)) + t * ∫ x, f x ∂(ν : Measure X) := by
  simp only [mix, ProbabilityMeasure.coe_mk,
    integral_add_measure (hm.smul_measure ENNReal.ofReal_ne_top)
      (hn.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr t.2.2), ENNReal.toReal_ofReal t.2.1]

end MathEconLib.VanishingSignals
