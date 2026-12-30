/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.ColimitDescent
public import MathEconLib.VanishingSignals.Public

/-!
# Transporting incentives through the observation colimits

A player can implement any physical plan on the label space by first
forgetting the extra information. A measurable section lifts the player's
signal law. When the topological colimit is preserved, the converse holds
for every public continuation test, including those at unused signals.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v

open MeasureTheory

namespace PublicModel

variable {X C Y Z : Type*} [MetricSpace X] [MetricSpace C] [CompactSpace X] [CompactSpace C]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C] [BorelSpace C]
    [MeasurableSpace Y] [MeasurableSpace Z] {G : PublicModel X C}
    {μ : ProbabilityMeasure (X × C)} {ε : ℝ} {p : Y → X}

/-- A finer observation can simulate a coarser one with the same law,
at exactly the same regret bound. The section need only be measurable. -/
theorem Implements.pullback (hi : G.Implements p μ ε) (hp : Measurable p)
    {f : Z → Y} {r : Y → Z} (hf : Measurable f) (hr : Measurable r) (he : RightInverse r f) :
    G.Implements (p ∘ f) μ ε := by
  obtain ⟨hm, ρ, s, hs, e, h⟩ := hi
  refine ⟨hm, ρ.map r, s ∘ f, hs.comp hf, e.trans ?_, fun z ↦ h (f z)⟩
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map, Measure.map_map ((hp.comp hf).prodMk (hs.comp hf)) hr]
  simp only [comp_def, he _]

/-- Renaming observations preserves the entire law correspondence. -/
theorem reindex (hp : Measurable p) (e : Z ≃ᵐ Y) :
    G.Implements (p ∘ e) μ ε ↔ G.Implements p μ ε := by
  constructor
  · intro hi
    have h := hi.pullback (hp.comp e.measurable) e.symm.measurable e.measurable
      e.left_inv
    simpa only [comp_assoc, e.self_comp_symm, comp_id] using h
  intro hi
  exact hi.pullback hp e.measurable e.symm.measurable e.right_inv

end PublicModel

namespace Rescaling.Projection

variable {J : Type v} [Preorder J] [Nonempty J] [IsDirectedOrder J]
    {K X : Type u} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {S : Rescaling J K} {q : K → X} (h : S.Projection q)

include h

variable {C : Type*} [MetricSpace C] [CompactSpace C] [MeasurableSpace C] [BorelSpace C]
    {G : PublicModel X C} {μ : ProbabilityMeasure (X × C)} {ε : ℝ}

/-- The physical laws always form a subset of the laws with labels. -/
theorem lift_implementation (hi : G.Implements id μ ε) : G.Implements q μ ε := by
  obtain ⟨r, hr, he⟩ := exists_measurable_section_of_compact h.continuous h.onto
  exact hi.pullback measurable_id h.continuous.measurable hr he

omit [CompactSpace K] in
/-- With payoffs read on the physical colimit, *every stage* has the
same attainable marked laws as the observation colimit. This uses the
entire stage as the sender's action space. -/
theorem stage_iff (i : J) :
    letI := borel (S.stage i)
    G.Implements (fun z : S.stage i ↦ (h.metricCocone.ι.app i z : X)) μ ε ↔ G.Implements q μ ε := by
  let := borel (S.stage i)
  have : BorelSpace (S.stage i) := ⟨rfl⟩
  exact PublicModel.reindex h.continuous.measurable (S.code i).symm.toMeasurableEquiv

omit [CompactSpace K] in
/-- Preservation of the observation colimit suffices for equality for
all public continuation tests and all tolerances. -/
theorem implements_iff (hp : PreservesColimit S.diagram (forget₂ MetCat TopCat)) :
    G.Implements q μ ε ↔ G.Implements id μ ε := by
  let e := (IsHomeomorph.homeomorph q (h.preserves_iff.mp hp)).toMeasurableEquiv
  exact PublicModel.reindex measurable_id e

end Rescaling.Projection

end MathEconLib.VanishingSignals
