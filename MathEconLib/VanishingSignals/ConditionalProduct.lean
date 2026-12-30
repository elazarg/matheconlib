/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.Followers

/-!
# Independent responses conditional on the signal

For a constant physical observation, the action law of any
behavioral profile must be a product of the response laws.
-/

@[expose] public section

open Set MeasureTheory Topology Filter Function Metric MathEconLib.GameTheory
open scoped MathEconLib.VanishingSignals.Dynamic

noncomputable section

namespace MathEconLib.VanishingSignals.Followers

variable {I X : Type*} {A : I → Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [MetricSpace X] [∀ i, MetricSpace (A i)]
    [CompactSpace X] [∀ i, CompactSpace (A i)]
    [MeasurableSpace X] [∀ i, MeasurableSpace (A i)]
    [BorelSpace X] [∀ i, BorelSpace (A i)]

set_option synthInstance.maxSize 512

local notation "Z" => X × StrategicGame.MixedStrategy A
local notation "W" => Actions X A

variable (u : C(X × (∀ i, A i), ℝ)) (v : I → C(X × (∀ i, A i), ℝ))

variable {μ ν : ProbabilityMeasure (X × StrategicGame.MixedStrategy A)}

/-- The realized actions are conditionally independent given the physical
signal, expressed by independent sampling from Borel marginal kernels. -/
def ConditionalProduct (ρ : ProbabilityMeasure W) :=
  ∃ (ν : ProbabilityMeasure Z) (s : X → StrategicGame.MixedStrategy A), Measurable s ∧
    (∀ᵐ z ∂(ν : Measure Z), z.2 = s z.1) ∧ realized ν = ρ
variable {u v} {ρ : ProbabilityMeasure (Actions X A)}

omit [DecidableEq I] [Nonempty I] in
/-- Conditional independence is equivalently the factorization of the
outcome law over its own physical marginal by Borel response rules. -/
theorem conditionalProduct_iff :
    ConditionalProduct ρ ↔ ∃ s : X → StrategicGame.MixedStrategy A, Measurable s ∧
      realized ((ρ.map Prod.fst).map fun x ↦ (x, s x)) = ρ := by
  constructor
  · rintro ⟨ν, s, hs, h, rfl⟩
    refine ⟨s, hs, congrArg realized ?_⟩
    rw [realized_signal]
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (show Measurable (fun x ↦ (x, s x)) from measurable_id.prodMk hs)
        measurable_fst]
    conv => rhs; rw [← Measure.map_id (μ := (ν : Measure Z))]
    exact Measure.map_congr (h.mono fun _ hz ↦ Prod.ext rfl hz.symm)
  · rintro ⟨s, hs, he⟩
    refine ⟨_, s, hs, ?_, he⟩
    exact (ae_map_iff (measurable_id.prodMk hs).aemeasurable
      (measurableSet_eq_fun measurable_snd (hs.comp measurable_fst))).mpr
        (Eventually.of_forall fun _ ↦ rfl)

/-- Exact public equilibrium without labels and with the prescribed law
of physical signals and realized actions. -/
def Implements (u : C(W, ℝ)) (v : I → C(W, ℝ)) (ρ : ProbabilityMeasure W) :=
  ∃ μ, (sender u v).model.Implements id μ 0 ∧ realized μ = ρ

theorem Implements.conditionalProduct (h : Implements u v ρ) :
    ConditionalProduct ρ := by
  obtain ⟨μ, ⟨_, ξ, s, hs, he, _⟩, hr⟩ := h
  refine ⟨μ, s, hs, ?_, hr⟩
  rw [he]
  exact (ae_map_iff (measurable_id.prodMk hs).aemeasurable
    (measurableSet_eq_fun measurable_snd (hs.comp measurable_fst))).mpr
      (Eventually.of_forall fun _ ↦ rfl)

omit [DecidableEq I] [Nonempty I] in
theorem conditionalProduct_fixed {x : X} (hx : ρ.map Prod.fst = diracProba x) :
    ConditionalProduct ρ ↔ ∃ α, ρ = (diracProba x).prod (ProbabilityMeasure.pi α) := by
  rw [conditionalProduct_iff, hx]
  have he (s : X → StrategicGame.MixedStrategy A) :
      (diracProba x).map (fun y ↦ (y, s y)) = diracProba (x, s x) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_dirac _
  simp_rw [he, realized_dirac]
  exact ⟨by rintro ⟨s, _, rfl⟩; exact ⟨s x, rfl⟩,
    by rintro ⟨α, rfl⟩; exact ⟨fun _ ↦ α, measurable_const, rfl⟩⟩

end MathEconLib.VanishingSignals.Followers
