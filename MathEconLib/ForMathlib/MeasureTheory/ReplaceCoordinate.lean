/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Replacing one coordinate of an independent product

The new coordinate may be drawn from another probability space by an
arbitrary measure-preserving map. The other coordinates keep their joint
law. The integral version averages the results of deterministic substitutions.
-/

@[expose] public section

open Function Set

namespace MeasureTheory

variable {I : Type*} {U : I → Type*} [Fintype I] [DecidableEq I]
    [∀ i, MeasurableSpace (U i)]

omit [DecidableEq I] in
/-- A finite independent family of deterministic coordinates is deterministic. -/
theorem Measure.pi_dirac (a : ∀ i, U i) :
    Measure.pi (fun i ↦ Measure.dirac (a i)) = Measure.dirac a := by
  apply Measure.pi_eq
  intro s hs
  by_cases h : ∀ i, a i ∈ s i
  · rw [Measure.dirac_apply_of_mem (mem_univ_pi.mpr h)]
    exact (Finset.prod_eq_one fun i _ ↦ Measure.dirac_apply_of_mem (h i)).symm
  · rw [Measure.dirac_apply' a (MeasurableSet.univ_pi hs),
      indicator_of_notMem (mt mem_univ_pi.mp h)]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [Measure.dirac_apply' _ (hs i), indicator_of_notMem hi])).symm

theorem MeasurePreserving.update_pi {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    (D : ∀ j, Measure (U j)) [∀ j, IsProbabilityMeasure (D j)]
    {i : I} {ν : Measure (U i)} [IsProbabilityMeasure ν] {f : Ω → U i}
    (h : MeasurePreserving f μ ν) :
    MeasurePreserving (fun a : Ω × (∀ j, U j) ↦ update a.2 i (f a.1))
      (μ.prod (Measure.pi D)) (Measure.pi (update D i ν)) := by
  let g := fun a : Ω × (∀ j, U j) ↦ update a.2 i (f a.1)
  have hm : Measurable g :=
    measurable_update'.comp (measurable_snd.prodMk (h.measurable.comp measurable_fst))
  have : ∀ j, IsProbabilityMeasure (update D i ν j) := by
    intro j
    by_cases hj : j = i
    · subst j; rw [update_self]; infer_instance
    · rw [update_of_ne hj]; infer_instance
  refine ⟨hm, Eq.symm (Measure.pi_eq fun s hs ↦ ?_)⟩
  have he : g ⁻¹' univ.pi s = (f ⁻¹' s i) ×ˢ univ.pi (update s i univ) := by
    ext a
    simp only [mem_preimage, g, mem_univ_pi, mem_prod]
    constructor
    · intro ha
      refine ⟨by simpa using ha i, fun j ↦ ?_⟩
      by_cases hj : j = i
      · subst j; simp
      · simpa [hj] using ha j
    · rintro ⟨ha, ha'⟩ j
      by_cases hj : j = i
      · subst j; simpa using ha
      · simpa [hj] using ha' j
  change (Measure.map g _) _ = _
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), he, Measure.prod_prod,
    h.measure_preimage (hs i).nullMeasurableSet, Measure.pi_pi,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j ↦ update D i ν j (s j)) (Finset.mem_univ i)]
  simp only [update_self, measure_univ, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]

/-- Drawing a new coordinate against a product effects the corresponding
marginal substitution. -/
theorem ProbabilityMeasure.update_preserving (D : ∀ j, ProbabilityMeasure (U j))
    (i : I) (ν : ProbabilityMeasure (U i)) :
    MeasurePreserving (fun p : U i × (∀ j, U j) ↦ update p.2 i p.1)
      ((ν : Measure (U i)).prod (ProbabilityMeasure.pi D : Measure (∀ j, U j)))
      (ProbabilityMeasure.pi (update D i ν) : Measure (∀ j, U j)) := by
  have he : (fun j ↦ (update D i ν j : Measure (U j))) =
      update (fun j ↦ (D j : Measure (U j))) i (ν : Measure (U i)) := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj]
  rw [ProbabilityMeasure.toMeasure_pi, ProbabilityMeasure.toMeasure_pi, he]
  exact (MeasurePreserving.id (ν : Measure (U i))).update_pi
    (fun j ↦ (D j : Measure (U j)))

/-- Almost every independent draw still satisfies a given almost sure
constraint after independently resampling any one coordinate. -/
theorem ProbabilityMeasure.ae_update_self (D : ∀ j, ProbabilityMeasure (U j))
    {S : Set (∀ i, U i)} (hS : MeasurableSet S)
    (h : ∀ᵐ a ∂(ProbabilityMeasure.pi D : Measure (∀ i, U i)), a ∈ S) :
    ∀ᵐ a ∂(ProbabilityMeasure.pi D : Measure (∀ i, U i)), ∀ i, ∀ᵐ b ∂(D i : Measure (U i)),
      update a i b ∈ S := by
  apply Filter.eventually_all.mpr
  intro i
  have ht := update_preserving D i (D i)
  rw [update_eq_self] at ht
  rw [← Measure.ae_ae_comm (p := fun b a ↦ update a i b ∈ S) (ht.measurable hS)]
  exact Measure.ae_ae_of_ae_prod (ht.quasiMeasurePreserving.ae h)

theorem ProbabilityMeasure.integrable_pi_update (D : ∀ j, ProbabilityMeasure (U j))
    (i : I) (ν : ProbabilityMeasure (U i)) {g : (∀ j, U j) → ℝ}
    (hg : Integrable g (ProbabilityMeasure.pi (update D i ν) : Measure (∀ j, U j))) :
    Integrable (fun b ↦ ∫ a, g (update a i b)
      ∂(ProbabilityMeasure.pi D : Measure (∀ j, U j))) (ν : Measure (U i)) := by
  have h := update_preserving D i ν
  rw [← h.map_eq] at hg
  exact (hg.comp_measurable h.measurable).integral_prod_left

/-- Integration against a product with one marginal replaced. -/
theorem ProbabilityMeasure.integral_pi_update (D : ∀ j, ProbabilityMeasure (U j))
    (i : I) (ν : ProbabilityMeasure (U i)) {g : (∀ j, U j) → ℝ}
    (hg : Integrable g (ProbabilityMeasure.pi (update D i ν) : Measure (∀ j, U j))) :
    (∫ a, g a ∂(ProbabilityMeasure.pi (update D i ν) : Measure (∀ j, U j))) =
      ∫ b, ∫ a, g (update a i b) ∂(ProbabilityMeasure.pi D : Measure (∀ j, U j))
        ∂(ν : Measure (U i)) := by
  have h := update_preserving D i ν
  rw [← h.map_eq] at hg ⊢
  rw [integral_map h.measurable.aemeasurable hg.aestronglyMeasurable]
  exact integral_prod _ (hg.comp_measurable h.measurable)

end MeasureTheory
