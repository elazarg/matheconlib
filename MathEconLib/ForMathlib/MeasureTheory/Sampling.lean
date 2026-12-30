/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.BorelEmbedding
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# How many labels are needed to sample a prescribed law?

A measurable sampler using a lottery concentrated on a given Borel
subset exists iff the desired law has a conull Borel subset embedding
in that set. This condition uses cardinality of a set of full measure.
It is insensitive to extra points in the closed topological support.
-/

@[expose] public section

open Set Function Filter

namespace MeasureTheory.ProbabilityMeasure

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- Some conull Borel set fits in a label set of the given cardinality. -/
def Fits (μ : ProbabilityMeasure A) (Y : Type*) :=
  ∃ s : Set A, MeasurableSet s ∧ (∀ᵐ x ∂(μ : Measure A), x ∈ s) ∧ Nonempty (↥s ↪ Y)

theorem Fits.mono {Y Z : Type*} {μ : ProbabilityMeasure A} (h : μ.Fits Y) (e : Y ↪ Z) :
    μ.Fits Z := by
  obtain ⟨s, hs, he, ⟨f⟩⟩ := h
  exact ⟨s, hs, he, ⟨f.trans e⟩⟩

theorem fits_of_embedding {Y : Type*} (μ : ProbabilityMeasure A) (e : A ↪ Y) : μ.Fits Y :=
  ⟨univ, MeasurableSet.univ, Eventually.of_forall mem_univ,
    ⟨(Embedding.subtype _).trans e⟩⟩

/-- A deterministic law needs just one label. -/
theorem fits_dirac [MeasurableSingletonClass A] {Y : Type*} [Nonempty Y] (x : A) :
    (diracProba x).Fits Y := by
  refine ⟨{x}, measurableSet_singleton _, ?_, ⟨⟨fun _ ↦ Classical.arbitrary Y,
    fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩⟩
  exact ae_eq_dirac id

/-- A singleton alphabet can realize exactly the point masses. -/
theorem fits_subsingleton_iff [MeasurableSingletonClass A] {Y : Type*}
    [Subsingleton Y] [Nonempty Y] (μ : ProbabilityMeasure A) :
    μ.Fits Y ↔ ∃ x, μ = diracProba x := by
  constructor
  · rintro ⟨s, _, he, ⟨e⟩⟩
    obtain ⟨x, hx⟩ := he.exists
    have h : id =ᵐ[(μ : Measure A)] fun _ ↦ x := he.mono fun y hy ↦
      congrArg Subtype.val (e.injective (Subsingleton.elim (e ⟨y, hy⟩) (e ⟨x, hx⟩)))
    have hm := Measure.map_congr (mβ := inferInstance) h
    rw [Measure.map_id, Measure.map_const, measure_univ, one_smul] at hm
    exact ⟨x, toMeasure_injective hm⟩
  rintro ⟨x, rfl⟩
  exact fits_dirac _

variable [StandardBorelSpace A] [StandardBorelSpace B]
    {μ : ProbabilityMeasure A} {s : Set B}

/-- A sampler can use only as many distinct outcomes as labels that
carry its law. Countable images are measurable. With uncountably many
labels the cardinal bound is automatic. -/
theorem fits_of_sample (hs : MeasurableSet s) {ν : ProbabilityMeasure B}
    {f : B → A} (hf : Measurable f) (he : ∀ᵐ y ∂(ν : Measure B), y ∈ s)
    (hm : ν.map f = μ) : μ.Fits s := by
  by_cases hc : Countable s
  · let g := f ∘ (Subtype.val : s → B)
    have ht := (countable_range g).measurableSet
    refine ⟨range g, ht, ?_, ⟨Embedding.ofSurjective _ rangeFactorization_surjective⟩⟩
    rw [← hm, toMeasure_map]
    exact (ae_map_iff hf.aemeasurable ht).mpr (he.mono fun y hy ↦ ⟨⟨y, hy⟩, rfl⟩)
  have := hs.standardBorel
  obtain ⟨e, hh⟩ := exists_measurableEmbedding_of_not_countable (A := A) hc
  exact fits_of_embedding μ ⟨e, hh.injective⟩

/-- Choose labels measurably so that decoding recovers the draw almost
surely. The encoding is allowed to be non-injective on a null set. -/
theorem Fits.code (h : μ.Fits s) (hs : MeasurableSet s) :
    ∃ (e : A → B) (f : B → A), Measurable e ∧ Measurable f ∧
      (∀ x, e x ∈ s) ∧ f ∘ e =ᵐ[(μ : Measure A)] id := by
  obtain ⟨t, ht, he, ⟨i⟩⟩ := h
  have := hs.standardBorel
  have := ht.standardBorel
  obtain ⟨g, hg⟩ := exists_measurableEmbedding_of_embedding i
  obtain ⟨x, hx⟩ := he.exists
  have : Nonempty t := ⟨⟨x, hx⟩⟩
  let k : t → B := Subtype.val ∘ g
  have hk : MeasurableEmbedding k := (MeasurableEmbedding.subtype_coe hs).comp hg
  let e := Function.extend (Subtype.val : t → A) k (fun _ ↦ k ⟨x, hx⟩)
  refine ⟨e, Subtype.val ∘ hk.invFun,
    (MeasurableEmbedding.subtype_coe ht).measurable_extend hk.measurable measurable_const,
    measurable_subtype_coe.comp hk.measurable_invFun, fun a ↦ ?_, ?_⟩
  · by_cases ha : a ∈ t
    · have eq : e a = k ⟨a, ha⟩ := Subtype.val_injective.extend_apply k _ ⟨a, ha⟩
      rw [eq]
      exact (g _).property
    rw [show e a = k ⟨x, hx⟩ from Function.extend_apply' _ _ _ (by
      rintro ⟨b, rfl⟩
      exact ha b.property)]
    exact (g _).property
  filter_upwards [he] with y hy
  have eq : e y = k ⟨y, hy⟩ := Subtype.val_injective.extend_apply k _ ⟨y, hy⟩
  exact congrArg Subtype.val ((congrArg hk.invFun eq).trans (hk.leftInverse_invFun _))

/-- Exact sampling criterion, valid also for an empty set of available labels. -/
theorem fits_iff (hs : MeasurableSet s) :
    μ.Fits s ↔ ∃ (ν : ProbabilityMeasure B) (f : B → A), Measurable f ∧
      (∀ᵐ y ∂(ν : Measure B), y ∈ s) ∧ ν.map f = μ := by
  constructor
  · intro h
    obtain ⟨e, f, he, hf, hi, hd⟩ := h.code hs
    refine ⟨μ.map e, f, hf, ?_, ?_⟩
    · rw [toMeasure_map]
      exact (ae_map_iff he.aemeasurable hs).mpr (Eventually.of_forall hi)
    apply toMeasure_injective
    rw [toMeasure_map, toMeasure_map, Measure.map_map hf he, Measure.map_congr hd, Measure.map_id]
  rintro ⟨ν, f, hf, he, hm⟩
  exact fits_of_sample hs hf he hm

end MeasureTheory.ProbabilityMeasure
