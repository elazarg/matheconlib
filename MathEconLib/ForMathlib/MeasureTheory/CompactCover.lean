/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.CompactSelection

/-!
# Testing measurability on a countable cover by compact images

A countable cover by continuous images of compact metric spaces
detects every Borel map out of a Hausdorff space. Each image is
closed and has a measurable section of its parametrization.
-/

@[expose] public noncomputable section

open Function Set

namespace MeasureTheory

/-- A Borel map on a Hausdorff space can be specified on the
members of a countable cover by continuous images. No injectivity of
the parametrizations or metrizability of the target is needed. -/
theorem measurable_of_compact_cover {J : Type*} [Countable J] {D : J → Type*}
    [∀ i, MetricSpace (D i)] [∀ i, CompactSpace (D i)]
    [∀ i, MeasurableSpace (D i)] [∀ i, BorelSpace (D i)]
    {Y Z : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [MeasurableSpace Z]
    (p : ∀ i, D i → Y) (hp : ∀ i, Continuous (p i)) (ho : ∀ y, ∃ i x, p i x = y)
    {g : Y → Z} (hg : ∀ i, Measurable (g ∘ p i)) : Measurable g := by
  intro s hs
  have he : g ⁻¹' s = ⋃ i, (g ⁻¹' s ∩ range (p i)) := by
    ext y
    obtain ⟨i, x, h⟩ := ho y
    exact ⟨fun hy ↦ mem_iUnion.mpr ⟨i, hy, x, h⟩,
      fun hy ↦ (mem_iUnion.mp hy).elim fun _ h ↦ h.1⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro i
  have hr := (isCompact_range (hp i)).isClosed.measurableSet
  have hm := (MeasurableEmbedding.subtype_coe hr).measurableSet_preimage (s := g ⁻¹' s)
  simp only [Subtype.range_val] at hm
  apply hm.mp
  obtain ⟨r, hm, he⟩ := exists_measurable_section_of_compact
    (hp i).rangeFactorization rangeFactorization_surjective
  have h : g ∘ (Subtype.val : range (p i) → Y) = (g ∘ p i) ∘ r :=
    funext fun y ↦ congrArg g (congrArg Subtype.val (he y)).symm
  change MeasurableSet ((g ∘ Subtype.val) ⁻¹' s)
  rw [h]
  exact ((hg i).comp hm) hs

end MeasureTheory
