/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.Followers
public import MathEconLib.VanishingSignals.ProductVariation

/-!
# Sequential consistency after a public move

With simultaneous followers the conditional law of the full response
profile at each signal records all the beliefs needed for decisions.
It includes the marginals on any earlier, unobserved actions in an ordered
presentation of the simultaneous move. A single sequence of fully mixed
profiles must approximate both behavior and these conditional laws,
uniformly over all signals. The perturbed conditional version is always
the product of the perturbed responses at that signal.
-/

@[expose] public section

open Set Function MeasureTheory Topology Filter

noncomputable section

namespace MathEconLib.VanishingSignals

open scoped MathEconLib.VanishingSignals.Dynamic

namespace Followers

open MathEconLib.GameTheory MathEconLib.VanishingSignals.Dynamic
open TopologicalSpace

set_option synthInstance.maxSize 1024

variable {I Y : Type*} {A : I → Type*} [Fintype I] [MeasurableSpace Y] [TopologicalSpace Y]
    [∀ i, MeasurableSpace (A i)] [∀ i, TopologicalSpace (A i)]

/-- A positive perturbation uses one public randomization and one Borel
behavior profile. The conditional joint laws are derived from the latter,
including after signals of probability zero. -/
def Perturbation (ρ : ProbabilityMeasure Y) (s : Y → StrategicGame.MixedStrategy A)
    (β : Y → ProbabilityMeasure (∀ i, A i))
    (ε : ℝ) (ρ' : ProbabilityMeasure Y) (s' : Y → StrategicGame.MixedStrategy A) : Prop :=
  (ρ' : Measure Y).IsOpenPosMeasure ∧ Measurable s' ∧
  (∀ y i, (s' y i : Measure (A i)).IsOpenPosMeasure) ∧
  VariationLE ε ρ ρ' ∧
  (∀ y i, VariationLE ε (s y i) (s' y i)) ∧
  ∀ y, VariationLE ε (β y) (ProbabilityMeasure.pi (s' y))

/-- Uniform consistency of public play and conditional forecasts. -/
def Consistent (ρ : ProbabilityMeasure Y) (s : Y → StrategicGame.MixedStrategy A)
    (β : Y → ProbabilityMeasure (∀ i, A i)) : Prop :=
  ∃ (ε : ℕ → ℝ) (ρ' : ℕ → ProbabilityMeasure Y) (s' : ℕ → Y → StrategicGame.MixedStrategy A),
    Tendsto ε atTop (𝓝 0) ∧ ∀ n, Perturbation ρ s β (ε n) (ρ' n) (s' n)

variable {ρ : ProbabilityMeasure Y} {s : Y → StrategicGame.MixedStrategy A}
    {β : Y → ProbabilityMeasure (∀ i, A i)}

/-- The joint forecast is pinned down at every public move by the same
behavioral strategies. No arbitrary version at unused signals survives. -/
theorem Consistent.product (hc : Consistent ρ s β) (y : Y) :
    β y = ProbabilityMeasure.pi (s y) := by
  obtain ⟨ε, ρ', s', ht, he⟩ := hc
  have h (n) : VariationLE (ε n + Fintype.card I * ε n) (β y) (ProbabilityMeasure.pi (s y)) := by
    obtain ⟨_, _, _, _, h₁, h₂⟩ := he n
    have hπ := VariationLE.pi (e := fun _ ↦ ε n) (h₁ y)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hπ
    exact (h₂ y).trans hπ.symm
  exact VariationLE.eq_of_tendsto h (by simpa using ht.add (ht.const_mul (Fintype.card I : ℝ)))

variable [SeparableSpace Y] [∀ i, SeparableSpace (A i)]

/-- Simultaneous full support at all information sets with uniform
variation control. All perturbations use the same reference lotteries. -/
theorem consistent_product (ρ : ProbabilityMeasure Y) (hs : Measurable s) :
    Consistent ρ s (fun y ↦ ProbabilityMeasure.pi (s y)) := by
  have : Nonempty Y := nonempty_of_isProbabilityMeasure (ρ : Measure Y)
  have hn (i : I) : Nonempty (A i) :=
    nonempty_of_isProbabilityMeasure (s (Classical.arbitrary Y) i : Measure (A i))
  obtain ⟨m, hm⟩ := full_reference Y
  choose d hd using fun i ↦ full_reference (A i)
  obtain ⟨δ, _, hp, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let t (n : ℕ) : unitInterval := ⟨min (δ n) 1, le_min (hp n).le zero_le_one, min_le_right _ _⟩
  have hp' (n) : 0 < (t n : ℝ) := lt_min (hp n) one_pos
  have ht' : Tendsto (fun n ↦ (t n : ℝ)) atTop (𝓝 0) := by
    simpa using ht.min (tendsto_const_nhds (x := (1 : ℝ)))
  let e (n : ℕ) := 2 * (t n : ℝ)
  have he : Tendsto e atTop (𝓝 0) := by simpa [e] using ht'.const_mul 2
  refine ⟨fun n ↦ e n + Fintype.card I * e n, fun n ↦ mix (t n) ρ m,
    fun n y i ↦ mix (t n) (s y i) (d i), ?_, fun n ↦ ?_⟩
  · simpa using he.add (he.const_mul (Fintype.card I : ℝ))
  have h₁ : 0 ≤ e n := mul_nonneg (by norm_num) (hp' n).le
  have h₂ : e n ≤ e n + Fintype.card I * e n :=
    le_add_of_nonneg_right (mul_nonneg (by positivity) h₁)
  refine ⟨mix_full (hp' n) ρ m, Measurable.of_eval (fun i ↦
    measurable_mix (t n) ((measurable_pi_apply i).comp hs) measurable_const),
    fun y i ↦ mix_full (hp' n) _ _, (variation_mix_bound _ _ _).mono h₂,
    fun y i ↦ (variation_mix_bound _ _ _).mono h₂, fun y ↦ ?_⟩
  have hπ := VariationLE.pi (e := fun _ ↦ e n) (fun i ↦ variation_mix_bound (t n) (s y i) (d i))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hπ
  exact hπ.mono (le_add_of_nonneg_left h₁)

theorem consistent_iff (hs : Measurable s) :
    Consistent ρ s β ↔ ∀ y, β y = ProbabilityMeasure.pi (s y) := by
  refine ⟨Consistent.product, fun h ↦ ?_⟩
  rw [funext h]
  exact consistent_product _ hs

end Followers

end MathEconLib.VanishingSignals
