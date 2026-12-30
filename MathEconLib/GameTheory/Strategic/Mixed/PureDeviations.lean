/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.GameTheory.Strategic.Mixed
public import MathEconLib.ForMathlib.MeasureTheory.ReplaceCoordinate
public import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Pure deviation tests for independent mixed strategies

A deviating player can replace its own marginal by a point mass. The
payoff under any other replacement law is the average of these returns.
Only integrability of the deviations at the specified profile is needed.
-/

@[expose] public section

open MeasureTheory Function

namespace MathEconLib.GameTheory.StrategicGame

variable {I : Type*} {A : I → Type*} [Fintype I] [DecidableEq I]
    [∀ i, MeasurableSpace (A i)] (G : StrategicGame I A ℝ) (σ : MixedStrategy A)

/-- Ex ante payoff from playing a fixed action against the other marginals. -/
noncomputable def pureReturn (i : I) (b : A i) :=
  ∫ a, G.payoff i (update a i b) ∂(ProbabilityMeasure.pi σ : Measure (∀ j, A j))

theorem payoff_update_eq_integral (h : G.MixedDeviationsIntegrable σ)
    (i : I) (τ : ProbabilityMeasure (A i)) :
    G.mixedExtension.payoff i (update σ i τ) =
      ∫ b, G.pureReturn σ i b ∂(τ : Measure (A i)) :=
  ProbabilityMeasure.integral_pi_update σ i τ (g := G.payoff i) (h i τ)

/-- No profitable mixed deviation if and only if no profitable pure
deviation. Uses the same integrability guard as the mixed extension. -/
theorem isMixedNash_iff_pure [∀ i, MeasurableSingletonClass (A i)]
    (h : G.MixedDeviationsIntegrable σ) :
    G.IsMixedNash σ ↔ ∀ i b, G.pureReturn σ i b ≤ G.mixedExtension.payoff i σ := by
  rw [G.isMixedNash_iff_forall_update_le_of_integrable σ h]
  constructor
  · intro hn i b
    let τ : ProbabilityMeasure (A i) := ⟨Measure.dirac b, inferInstance⟩
    have he := hn i τ
    rwa [payoff_update_eq_integral _ _ h, show (τ : Measure (A i)) = Measure.dirac b from rfl,
      integral_dirac] at he
  · intro hn i τ
    rw [payoff_update_eq_integral _ _ h]
    have hi : Integrable (G.pureReturn σ i) (τ : Measure (A i)) :=
      ProbabilityMeasure.integrable_pi_update σ i τ (g := G.payoff i) (h i τ)
    simpa using integral_mono hi (integrable_const _) (hn i)

variable {G σ} [∀ i, MeasurableSingletonClass (A i)]

/-- Almost every realized action of a player in mixed Nash attains the
incumbent payoff. No continuity or boundedness assumption is needed. -/
theorem IsMixedNash.pureReturn_ae (h : G.IsMixedNash σ) (hi : G.MixedDeviationsIntegrable σ)
    (i : I) :
    ∀ᵐ b ∂(σ i : Measure (A i)), G.pureReturn σ i b = G.mixedExtension.payoff i σ := by
  have he := G.payoff_update_eq_integral σ hi i (σ i)
  rw [update_eq_self] at he
  have hb := (G.isMixedNash_iff_pure σ hi).mp h i
  have ha : Integrable (G.pureReturn σ i) (σ i : Measure (A i)) :=
    ProbabilityMeasure.integrable_pi_update σ i (σ i) (g := G.payoff i) (hi i _)
  have hz : ∫ b, G.mixedExtension.payoff i σ - G.pureReturn σ i b
      ∂(σ i : Measure (A i)) = 0 := by
    rw [integral_sub (integrable_const _) ha, integral_const, ← he, probReal_univ, one_smul,
      sub_self]
  exact ((integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun b ↦ sub_nonneg.mpr (hb b))
    ((integrable_const _).sub ha)).mp hz).mono fun _ hb ↦ (sub_eq_zero.mp hb).symm

/-- A unique pure best reply forces a point mass even in an infinite
action space. -/
theorem IsMixedNash.eq_dirac_of_unique (h : G.IsMixedNash σ)
    (hi : G.MixedDeviationsIntegrable σ) (i : I) (a : A i)
    (ha : ∀ b, G.pureReturn σ i a ≤ G.pureReturn σ i b → b = a) :
    σ i = diracProba a := by
  have hle := (G.isMixedNash_iff_pure σ hi).mp h i a
  have hz : id =ᵐ[(σ i : Measure (A i))] fun _ ↦ a :=
    (h.pureReturn_ae hi i).mono fun b hb ↦ ha b (hle.trans_eq hb.symm)
  apply ProbabilityMeasure.toMeasure_injective
  have he := Measure.map_congr (mβ := inferInstance) hz
  rw [Measure.map_id, Measure.map_const, measure_univ, one_smul] at he
  exact he

end MathEconLib.GameTheory.StrategicGame
