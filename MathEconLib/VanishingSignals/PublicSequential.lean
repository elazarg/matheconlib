/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.PublicConsistency
public import MathEconLib.VanishingSignals.ConditionalProduct

/-!
# Sequential equilibrium in the public game

The sender may switch to any distribution of public actions. Every
follower may switch to any mixed action after every realized or unrealized
signal. Evaluation uses the conditional law of play, with a fresh draw for
a deviating follower. Uniform consistency and these deviation inequalities
are equivalent to the public implementation test for continuous games.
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

variable {I X Y : Type*} {A : I → Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [MetricSpace X] [∀ i, MetricSpace (A i)]
    [CompactSpace X] [∀ i, CompactSpace (A i)]
    [MeasurableSpace X] [∀ i, MeasurableSpace (A i)]
    [BorelSpace X] [∀ i, BorelSpace (A i)]
    [MeasurableSpace Y] [TopologicalSpace Y]

local notation "W" => Actions X A
local notation "Z" => X × StrategicGame.MixedStrategy A

variable {ρ : ProbabilityMeasure Y} {s : Y → StrategicGame.MixedStrategy A}
    {β : Y → ProbabilityMeasure (∀ i, A i)} {q : Y → X}
    {μ : ProbabilityMeasure (X × StrategicGame.MixedStrategy A)}
    (u : C(Actions X A, ℝ)) (v : I → C(Actions X A, ℝ))

omit [DecidableEq I] [Nonempty I] in
/-- The conditional forecast correctly disintegrates the law of play.
In particular its prior average prices all continuous terminal rewards. -/
theorem Consistent.integral (h : Consistent ρ s β) (hq : Measurable q) (hs : Measurable s) :
    (∫ w, u w ∂(realized (ρ.map fun y ↦ (q y, s y)) : Measure W)) =
      ∫ y, ∫ a, u (q y, a) ∂(β y : Measure (∀ i, A i)) ∂(ρ : Measure Y) := by
  rw [integral_realized, ProbabilityMeasure.toMeasure_map, integral_map
    (hq.prodMk hs).aemeasurable (continuous_expected u).aestronglyMeasurable]
  simp_rw [h.product]
  rfl

/-- Sequential optimality of the sender and followers against the
conditional forecast. The tolerance applies after every observation. -/
def Rational (q : Y → X) (ε : ℝ) (ρ : ProbabilityMeasure Y)
    (β : Y → ProbabilityMeasure (∀ i, A i)) : Prop :=
  (∀ τ : ProbabilityMeasure Y,
    (∫ y, ∫ a, u (q y, a) ∂(β y : Measure (∀ i, A i)) ∂(τ : Measure Y)) ≤
      (∫ y, ∫ a, u (q y, a) ∂(β y : Measure (∀ i, A i)) ∂(ρ : Measure Y)) + ε) ∧
  ∀ y i (τ : ProbabilityMeasure (A i)),
    (∫ b, ∫ a, v i (q y, update a i b) ∂(β y : Measure (∀ i, A i)) ∂(τ : Measure (A i))) ≤
      (∫ a, v i (q y, a) ∂(β y : Measure (∀ i, A i))) + ε

/-- Public sequential play described by strategies, conditional beliefs,
a common positive perturbation sequence and mixed deviation inequalities. -/
def Sequential (q : Y → X) (μ : ProbabilityMeasure Z) (ε : ℝ) : Prop :=
  ∃ (ρ : ProbabilityMeasure Y) (s : Y → StrategicGame.MixedStrategy A)
    (β : Y → ProbabilityMeasure (∀ i, A i)), Measurable s ∧ Measurable β ∧
    μ = ρ.map (fun y ↦ (q y, s y)) ∧ Consistent ρ s β ∧ Rational u v q ε ρ β

/-- Forget the strategy marks, retaining the physical move and all
realized actions. -/
def SequentialLaw (q : Y → X) (ν : ProbabilityMeasure W) (ε : ℝ) : Prop :=
  ∃ μ, Sequential u v q μ ε ∧ realized μ = ν

variable [MeasurableSingletonClass Y] {ε : ℝ}

theorem rational_iff (hq : Measurable q) (hs : Measurable s)
    (hm : μ = ρ.map (fun y ↦ (q y, s y))) (hc : Consistent ρ s β) :
    Rational u v q ε ρ β ↔ ∀ y, (sender u v).model.loss μ (q y, s y) ≤ ε := by
  have hμ : (sender u v).value μ =
      ∫ y, expected u (q y, s y) ∂(ρ : Measure Y) := by
    rw [hm, Sender.value, ProbabilityMeasure.toMeasure_map, integral_map
      (hq.prodMk hs).aemeasurable (sender u v).continuous_payoff.aestronglyMeasurable]
    rfl
  have hd (y : Y) (i : I) (τ : ProbabilityMeasure (A i)) :
      (∫ b, ∫ a, v i (q y, update a i b) ∂(ProbabilityMeasure.pi (s y) : Measure (∀ i, A i))
        ∂(τ : Measure (A i))) = expected (v i) (q y, update (s y) i τ) :=
    (ProbabilityMeasure.integral_pi_update (s y) i τ (g := (game v (q y)).payoff i)
      (integrable v (q y, s y) i τ)).symm
  have hl (y : Y) :
      (sender u v).model.loss μ (q y, s y) ≤ ε ↔
        (∀ i (τ : ProbabilityMeasure (A i)),
          expected (v i) (q y, update (s y) i τ) ≤ expected (v i) (q y, s y) + ε) ∧
        expected u (q y, s y) ≤ (sender u v).value μ + ε := by
    change max (regret v (q y, s y)) (expected u (q y, s y) - _) ≤ _ ↔ _
    simp only [max_le_iff, regret_le, gain, sub_le_iff_le_add', add_comm]
  simp only [hl, Rational, hc.product, hd, hμ]
  constructor
  · rintro ⟨h₁, h₂⟩ y
    refine ⟨h₂ y, ?_⟩
    have he := h₁ (diracProba y)
    rw [show (diracProba y : Measure Y) = Measure.dirac y from rfl, integral_dirac] at he
    exact he
  intro h
  refine ⟨fun τ ↦ ?_, fun y ↦ (h y).1⟩
  have hi : Integrable (fun y ↦ expected u (q y, s y)) (τ : Measure Y) :=
    ((continuous_expected u).integrable_of_hasCompactSupport
      (μ := (τ : Measure Y).map (fun y ↦ (q y, s y))) (.of_compactSpace _)).comp_measurable
      (hq.prodMk hs)
  simpa only [integral_const, probReal_univ, one_smul] using!
    integral_mono hi (integrable_const _) (fun y ↦ (h y).2)

variable [SeparableSpace Y]

/-- Strategic equivalence for every sender and every finite collection
of simultaneous followers with compact metric action spaces. -/
theorem sequential_iff (hq : Measurable q) :
    Sequential u v q μ ε ↔ (sender u v).model.Implements q μ ε := by
  constructor
  · rintro ⟨ν, t, b, ht, _, he, hc, hr⟩
    exact ⟨mem_univ _, ν, t, ht, he, (rational_iff u v hq ht he hc).mp hr⟩
  rintro ⟨_, ν, t, ht, he, hr⟩
  have hc := consistent_product ν ht
  exact ⟨ν, t, _, ht, ProbabilityMeasure.continuous_pi.measurable.comp ht,
    he, hc, (rational_iff u v hq ht he hc).mpr hr⟩

theorem sequential_law_iff {ν : ProbabilityMeasure W} :
    SequentialLaw u v id ν 0 ↔ Implements u v ν :=
  exists_congr fun _ ↦ and_congr (sequential_iff u v measurable_id) Iff.rfl

end Followers

end MathEconLib.VanishingSignals
