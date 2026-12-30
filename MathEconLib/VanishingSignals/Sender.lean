/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.Public
public import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# An exiting sender

The mark after any signal has to be credible and must deter deviations.
On the support of the sender's lottery the payoff bound binds.
-/

@[expose] public section

open MeasureTheory Topology Filter Set Metric Function

namespace MathEconLib.VanishingSignals

variable {X C : Type*} [MetricSpace X] [MetricSpace C] [CompactSpace X] [CompactSpace C]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C] [BorelSpace C]

/-- Continuation regret and the exiting sender's payoff. -/
structure Sender (X C : Type*) [MetricSpace X] [MetricSpace C] where
  /-- Largest continuation incentive violation at a marked signal. -/
  regret : X × C → ℝ
  /-- Sender utility under the encoded continuation. -/
  payoff : X × C → ℝ
  continuous_regret : Continuous regret
  continuous_payoff : Continuous payoff
  nonneg : ∀ z, 0 ≤ regret z

namespace Sender

variable (G : Sender X C)

/-- Ex ante value of play. -/
noncomputable def value (μ : ProbabilityMeasure (X × C)) :=
  ∫ z, G.payoff z ∂(μ : Measure (X × C))

theorem continuous_value : Continuous G.value :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨G.payoff, G.continuous_payoff⟩ : C(X × C, ℝ))

/-- Both the sender and the continuation must have small regret. -/
noncomputable def model : PublicModel X C where
  feasible := univ
  closed := isClosed_univ
  loss μ z := max (G.regret z) (G.payoff z - G.value μ)
  continuous := (G.continuous_regret.comp continuous_snd).max
    ((G.continuous_payoff.comp continuous_snd).sub (G.continuous_value.comp continuous_fst))

/-- Each possible signal has a credible continuation paying the sender at most `v`. -/
def Deters (v : ℝ) : Prop :=
  ∀ x, ∃ c, G.regret (x, c) = 0 ∧ G.payoff (x, c) ≤ v

/-- Credibility and indifference at every supported pair. -/
def Criterion (μ : ProbabilityMeasure (X × C)) : Prop :=
  ∃ v, G.Deters v ∧ ∀ z ∈ (μ : Measure (X × C)).support,
    G.regret z = 0 ∧ G.payoff z = v

variable {G} {μ : ProbabilityMeasure (X × C)}

lemma loss_iff (G : Sender X C) (μ : ProbabilityMeasure (X × C)) (z : X × C) :
    G.model.loss μ z ≤ 0 ↔ G.regret z = 0 ∧ G.payoff z ≤ G.value μ :=
  max_le_iff.trans (and_congr ⟨fun h ↦ le_antisymm h (G.nonneg z), Eq.le⟩ sub_nonpos)

/-- The support condition removes the unknown ex ante benchmark. -/
theorem accepted_iff : G.model.Accepted μ ↔ G.Criterion μ := by
  have hs : ∀ᵐ z ∂(μ : Measure (X × C)), z ∈ (μ : Measure (X × C)).support :=
    Measure.support_mem_ae
  constructor
  · rintro ⟨_, h, hc⟩
    simp only [loss_iff] at h hc
    exact ⟨G.value μ, hc, fun z hz ↦ ⟨(h z hz).1, eq_integral_on_support G.continuous_payoff
      (hs.mono fun w hw ↦ (h w hw).2) z hz⟩⟩
  · rintro ⟨v, hc, h⟩
    have he : G.value μ = v := by
      unfold value
      rw [integral_congr_ae (g := fun _ ↦ v) (hs.mono fun z hz ↦ (h z hz).2)]
      simp
    unfold PublicModel.Accepted
    simp only [loss_iff, he]
    exact ⟨mem_univ _, fun z hz ↦ ⟨(h z hz).1, (h z hz).2.le⟩, hc⟩

/-- Exact limits use a single-valued response plan at every stage. -/
def ExactLimit (G : Sender X C) (μ : ProbabilityMeasure (X × C)) : Prop :=
  ∃ ν : ℕ → ProbabilityMeasure (X × C), Tendsto ν atTop (𝓝 μ) ∧
    ∀ n, G.model.Implements id (ν n) 0

/-- An exact law is carried by a graph of best marks, even if its topological
support includes additional marks above a discontinuity. -/
theorem exact_graph (h : G.model.Implements id μ 0) :
    ∃ (v : ℝ) (s : X → C), G.Deters v ∧ ∀ᵐ z ∂(μ : Measure (X × C)),
      z.2 = s z.1 ∧ G.regret z = 0 ∧ G.payoff z = v := by
  obtain ⟨v, hv, hbind⟩ := accepted_iff.mp (h.accepted measurable_id surjective_id)
  obtain ⟨_, ρ, s, hs, he, _⟩ := h
  have hg : ∀ᵐ z ∂(μ : Measure (X × C)), z.2 = s z.1 := by
    rw [he, ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff (measurable_id.prodMk hs).aemeasurable
      (measurableSet_eq_fun measurable_snd (hs.comp measurable_fst))).mpr
        (Eventually.of_forall fun _ ↦ rfl)
  refine ⟨v, s, hv, ?_⟩
  filter_upwards [hg, Measure.support_mem_ae (μ := (μ : Measure (X × C)))] with z hz hw
  exact ⟨hz, hbind z hw⟩

end Sender

end MathEconLib.VanishingSignals
