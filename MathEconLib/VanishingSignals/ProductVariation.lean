/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.TestFunction
public import MathEconLib.ForMathlib.MeasureTheory.ReplaceCoordinate

/-!
# Uniform perturbations of independent actions

The variation of a finite product is at most the sum of the variations
of the marginals. This applies to arbitrary measurable action spaces and
to all measurable tests with a prescribed bound.
-/

@[expose] public section

open Set Function MeasureTheory Topology Filter

noncomputable section

namespace MathEconLib.VanishingSignals

namespace Dynamic.VariationLE

variable {Y : Type*} [MeasurableSpace Y] {μ ν ρ : ProbabilityMeasure Y} {ε δ : ℝ}

theorem symm (h : VariationLE ε μ ν) : VariationLE ε ν μ := fun g L hL hg ↦ by
  rw [abs_sub_comm]
  exact h g L hL hg

theorem trans (h : VariationLE ε μ ν) (h' : VariationLE δ ν ρ) : VariationLE (ε + δ) μ ρ :=
  fun g L hL hg ↦ by
    rw [add_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add (h g L hL hg) (h' g L hL hg))

theorem refl (μ : ProbabilityMeasure Y) : VariationLE 0 μ μ := by
  intro g L _ _
  simp

theorem eq_of_tendsto {N : Type*} {l : Filter N} [l.NeBot] {a : N → ℝ}
    (h : ∀ n, VariationLE (a n) μ ν) (ha : Tendsto a l (𝓝 0)) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  ext E hE
  let g := E.indicator (1 : Y → ℝ)
  have hg : TestFunction g 1 :=
    ⟨(show Measurable (1 : Y → ℝ) from measurable_const).indicator hE, by
      intro x
      by_cases hx : x ∈ E <;> simp [g, hx]⟩
  have he : |(∫ x, g x ∂(μ : Measure Y)) - ∫ x, g x ∂(ν : Measure Y)| ≤ 0 := by
    exact ge_of_tendsto ha (.of_forall fun n ↦ by simpa using h n g 1 zero_le_one hg)
  have he' := sub_eq_zero.mp (abs_nonpos_iff.mp he)
  simp only [g, integral_indicator_one hE, Measure.real] at he'
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he'

variable {I : Type*} {A : I → Type*} [Fintype I] [DecidableEq I]
    [∀ i, MeasurableSpace (A i)]

/-- Replacing a single coordinate costs at most its own variation. -/
theorem coordinate (p : ∀ i, ProbabilityMeasure (A i)) (i : I)
    {u v : ProbabilityMeasure (A i)} (h : VariationLE ε u v) :
    VariationLE ε (ProbabilityMeasure.pi (update p i u))
      (ProbabilityMeasure.pi (update p i v)) := by
  intro g L hL hg
  rw [ProbabilityMeasure.integral_pi_update p i u (hg.integrable _),
    ProbabilityMeasure.integral_pi_update p i v (hg.integrable _)]
  have ht : TestFunction (fun z : A i × (∀ j, A j) ↦ g (update z.2 i z.1)) L :=
    ⟨hg.measurable.comp (measurable_update'.comp (measurable_snd.prodMk measurable_fst)),
      fun _ ↦ hg.bound _⟩
  exact h _ _ hL (ht.mean (ρ := fun _ ↦ ProbabilityMeasure.pi p) measurable_const)

omit [DecidableEq I] in
/-- Errors add under finite products, including dependent action types. -/
theorem pi {p q : ∀ i, ProbabilityMeasure (A i)} {e : I → ℝ}
    (h : ∀ i, VariationLE (e i) (p i) (q i)) :
    VariationLE (∑ i, e i) (ProbabilityMeasure.pi p) (ProbabilityMeasure.pi q) := by
  classical
  suffices aux : ∀ S : Finset I, ∀ r : ∀ i, ProbabilityMeasure (A i),
      (∀ i ∈ S, r i = p i) → (∀ i ∉ S, r i = q i) →
      VariationLE (∑ i ∈ S, e i) (ProbabilityMeasure.pi r) (ProbabilityMeasure.pi q) from
    aux Finset.univ p (by simp) (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro r _ he
    rw [show r = q from funext fun i ↦ he i (by simp), Finset.sum_empty]
    exact refl _
  | @insert i S hi ih =>
    intro r hr he
    have h₁ := coordinate r i (h i)
    rw [← hr i (by simp), update_eq_self] at h₁
    rw [Finset.sum_insert hi]
    refine h₁.trans (ih _ ?_ ?_)
    · intro j hj
      have hne : j ≠ i := fun e ↦ hi (e ▸ hj)
      rw [update_of_ne hne, hr j (Finset.mem_insert_of_mem hj)]
    · intro j hj
      by_cases hji : j = i
      · subst j
        simp
      rw [update_of_ne hji, he j (by simp [hj, hji])]

end Dynamic.VariationLE

end MathEconLib.VanishingSignals
