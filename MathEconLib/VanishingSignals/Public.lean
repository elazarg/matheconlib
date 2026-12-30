/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.WeakApproximation

/-!
# Tests at all signals in a public game

Marks describe the continuation strategies. The loss compares a
possible deviation with the payoff under the marked law of play.
The feasible mark marginals and loss function will also let us
compare entire games.
-/

@[expose] public section

open MeasureTheory Topology Filter Set Metric Function

namespace MathEconLib.VanishingSignals

variable {X C Y : Type*} [MetricSpace X] [MetricSpace C] [CompactSpace X] [CompactSpace C]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C] [BorelSpace C] [MeasurableSpace Y]

/-- Public continuation constraints. A nonpositive loss means all tests pass. -/
structure PublicModel (X C : Type*) [MetricSpace X] [MetricSpace C]
    [MeasurableSpace X] [MeasurableSpace C] [BorelSpace X] [BorelSpace C]
    [CompactSpace X] [CompactSpace C] where
  /-- Admissible mark marginals, e.g. Bayes plausibility. -/
  feasible : Set (ProbabilityMeasure C)
  closed : IsClosed feasible
  /-- Largest violation, allowing the payoff benchmark to depend on the law. -/
  loss : ProbabilityMeasure (X × C) → X × C → ℝ
  continuous : Continuous (uncurry loss)

namespace PublicModel

variable (G : PublicModel X C)

/-- The marked law uses one measurable plan everywhere, even at unused signals. -/
def Implements (q : Y → X) (μ : ProbabilityMeasure (X × C)) (ε : ℝ) : Prop :=
  μ.map Prod.snd ∈ G.feasible ∧ ∃ (ρ : ProbabilityMeasure Y) (s : Y → C),
    Measurable s ∧ μ = ρ.map (fun y ↦ (q y, s y)) ∧ ∀ y, G.loss μ (q y, s y) ≤ ε

/-- Limiting criteria without auxiliary strategies or sequences. -/
def Accepted (μ : ProbabilityMeasure (X × C)) : Prop :=
  μ.map Prod.snd ∈ G.feasible ∧
  (∀ z ∈ (μ : Measure (X × C)).support, G.loss μ z ≤ 0) ∧
  ∀ x, ∃ c, G.loss μ (x, c) ≤ 0

variable {G} {μ : ProbabilityMeasure (X × C)} {ε : ℝ} {q : Y → X}

lemma continuous_loss (G : PublicModel X C) (μ : ProbabilityMeasure (X × C)) :
    Continuous (G.loss μ) := G.continuous.comp (continuous_const.prodMk continuous_id)

theorem Implements.ae (h : G.Implements q μ ε) (hq : Measurable q) :
    ∀ᵐ z ∂(μ : Measure (X × C)), G.loss μ z ≤ ε := by
  obtain ⟨_, ρ, s, hs, he, hall⟩ := h
  rw [he, ProbabilityMeasure.toMeasure_map]
  rw [he] at hall
  exact (ae_map_iff (hq.prodMk hs).aemeasurable
    (isClosed_le (G.continuous_loss _) continuous_const).measurableSet).mpr
      (Eventually.of_forall hall)

theorem Implements.cover (h : G.Implements q μ ε) (ho : Surjective q) :
    ∀ x, ∃ c, G.loss μ (x, c) ≤ ε := by
  obtain ⟨_, _, s, _, _, hall⟩ := h
  intro x
  obtain ⟨y, rfl⟩ := ho x
  exact ⟨s y, hall y⟩

theorem Implements.accepted (h : G.Implements q μ 0) (hq : Measurable q) (ho : Surjective q) :
    G.Accepted μ :=
  ⟨h.1, fun _ hz ↦ Measure.support_subset_of_isClosed
    (isClosed_le (G.continuous_loss μ) continuous_const) (h.ae hq) hz, h.cover ho⟩

/-- A single neighborhood controls the loss at all pairs of sufficiently
close signals, even at unused deviations. -/
theorem loss_near (G : PublicModel X C) (μ : ProbabilityMeasure (X × C)) (he : 0 < ε) :
    ∀ᶠ p in 𝓝 (μ, (0 : ℝ)), ∀ z w, G.loss μ z ≤ 0 → dist z w ≤ p.2 → G.loss p.1 w ≤ ε := by
  let B := ProbabilityMeasure (X × C) × ℝ
  let Z := X × C
  let U : Set (B × Z × Z) := {p | 0 < G.loss μ p.2.1} ∪
    {p | p.1.2 < dist p.2.1 p.2.2} ∪ {p | G.loss p.1.1 p.2.2 < ε}
  have hu : IsOpen U := ((isOpen_lt continuous_const
    ((G.continuous_loss μ).comp continuous_snd.fst)).union
    (isOpen_lt continuous_fst.snd (continuous_snd.fst.dist continuous_snd.snd))).union
    (isOpen_lt (G.continuous.comp (continuous_fst.fst.prodMk continuous_snd.snd)) continuous_const)
  have hs : {(μ, (0 : ℝ))} ×ˢ (univ : Set (Z × Z)) ⊆ U := by
    rintro ⟨p, z, w⟩ ⟨(rfl : p = (μ, 0)), _⟩
    by_cases h : z = w
    · subst w
      exact (lt_or_ge 0 (G.loss μ z)).elim (fun hh ↦ Or.inl (.inl hh))
        (fun hh ↦ Or.inr (hh.trans_lt he))
    · exact Or.inl (.inr (dist_pos.mpr h))
  obtain ⟨u, v, hou, _, hmu, hv, huv⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ hu hs
  filter_upwards [hou.mem_nhds (hmu (mem_singleton _))] with p hp z w hz hw
  have ht := huv (show (p, z, w) ∈ u ×ˢ v from ⟨hp, hv (mem_univ _)⟩)
  exact (show G.loss p.1 w < ε from ht.resolve_left
    (fun h ↦ h.elim hz.not_gt hw.not_gt)).le

/-- The physical signal has no effect on incentives after fixing the
continuation mark and its marginal law. -/
def MessageIndependent (G : PublicModel X C) :=
  ∀ μ ν : ProbabilityMeasure (X × C), μ.map Prod.snd = ν.map Prod.snd →
    ∀ z w, z.2 = w.2 → G.loss μ z = G.loss ν w

end PublicModel

end MathEconLib.VanishingSignals
