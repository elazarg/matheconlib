/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# A Borel choice from a compact graph

Parametrize the graph by the Cantor set. The least parameter in each fiber is
measurable because every sublevel set is a compact image. This avoids any
regularity assumption on the variation of the fibers beyond compactness.
-/

@[expose] public section

open Set Function

namespace MeasureTheory

/-- A continuous surjection from a compact metric space admits a measurable section. -/
theorem exists_measurable_section_of_compact {K X : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {p : K → X}
    (hp : Continuous p) (ho : Function.Surjective p) :
    ∃ s : X → K, Measurable s ∧ Function.RightInverse s p := by
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨isEmptyElim,
    (by intro s _; simp [Set.eq_empty_of_isEmpty (isEmptyElim ⁻¹' s : Set X)]),
    fun x ↦ isEmptyElim x⟩
  | inr h =>
    have : Nonempty K := ho.nonempty
    have : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
    obtain ⟨f, hf, hfo⟩ := exists_nat_bool_continuous_surjective_of_compact K
    let g := f ∘ cantorSetHomeomorphNatToBool
    have hg : Continuous g := hf.comp cantorSetHomeomorphNatToBool.continuous
    have he := ho.comp (hfo.comp cantorSetHomeomorphNatToBool.surjective)
    have hpg : Continuous (p ∘ g) := hp.comp hg
    have hmin (x : X) : ∃ z : cantorSet, (p ∘ g) z = x ∧
        ∀ w : cantorSet, (p ∘ g) w = x → z.val ≤ w.val := by
      exact (isClosed_singleton.preimage hpg : IsClosed ((p ∘ g) ⁻¹' {x})).isCompact
        |>.exists_isMinOn (he x) continuous_subtype_val.continuousOn
    choose t ht hm using hmin
    have hm' : Measurable (fun x ↦ (t x).val) := by
      apply measurable_of_Iic
      intro a
      have hset : (fun x ↦ (t x).val) ⁻¹' Iic a =
          (p ∘ g) '' (Subtype.val ⁻¹' Iic a) := by
        ext x
        exact ⟨fun hx ↦ ⟨t x, hx, ht x⟩, fun ⟨w, hw, hwx⟩ ↦ (hm x w hwx).trans hw⟩
      rw [hset]
      exact
        ((isClosed_Iic.preimage continuous_subtype_val).isCompact.image hpg).isClosed.measurableSet
    exact ⟨g ∘ t, hg.measurable.comp hm'.subtype_mk, ht⟩

/-- Selection along a measurable family contained in a compact relation's domain. -/
theorem exists_measurable_selection_along {I B C : Type*} [MeasurableSpace I]
    [MetricSpace B] [MeasurableSpace B] [BorelSpace B]
    [MetricSpace C] [MeasurableSpace C] [BorelSpace C] [SecondCountableTopology C]
    {D : Set (B × C)} (hd : IsCompact D) {b : I → B} (hb : Measurable b)
    (h : ∀ i, ∃ c, (b i, c) ∈ D) :
    ∃ w : I → C, Measurable w ∧ ∀ i, (b i, w i) ∈ D := by
  have := isCompact_iff_compactSpace.mp hd
  let E := Prod.fst '' D
  let p (z : D) : E := ⟨z.val.1, mem_image_of_mem _ z.property⟩
  have hp : Continuous p := continuous_subtype_val.fst.subtype_mk _
  have ho : Surjective p := by
    rintro ⟨_, z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  obtain ⟨s, hs, he⟩ := exists_measurable_section_of_compact hp ho
  have hh (i) : b i ∈ E := by
    obtain ⟨c, hc⟩ := h i
    exact ⟨(b i, c), hc, rfl⟩
  let a (i) := s ⟨b i, hh i⟩
  have ha : Measurable a := hs.comp hb.subtype_mk
  refine ⟨fun i ↦ (a i).val.2, (measurable_subtype_coe.comp ha).snd, fun i ↦ ?_⟩
  have h₁ : (a i).val.1 = b i := congrArg Subtype.val (he ⟨b i, hh i⟩)
  rw [← h₁]
  exact (a i).property

/-- Measurable selection for a compact relation with full domain. -/
theorem exists_measurable_selection_of_isCompact {X C : Type*} [MetricSpace X] [MetricSpace C]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C] [BorelSpace C]
    [SecondCountableTopology C]
    {D : Set (X × C)} (hD : IsCompact D) (h : ∀ x, ∃ c, (x, c) ∈ D) :
    ∃ d : X → C, Measurable d ∧ ∀ x, (x, d x) ∈ D :=
  exists_measurable_selection_along hD measurable_id h

end MeasureTheory
