/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.PublicGame

/-!
# Computing game arrows in common coordinates

A measurable chart rewrites the profile, the tests and the losses in the
same signal coordinates. Arrow construction then requires only inclusion
of feasible marginals and a pointwise comparison of the two losses.
-/

@[expose] public section

open CategoryTheory Function Set Topology Filter MeasureTheory

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v w

open PublicModel

namespace PublicGame

variable {X : Type u} {C : Type w} [MetricSpace X] [MetricSpace C]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C] [BorelSpace C]
    [CompactSpace X] [CompactSpace C]

variable {A B : PublicGame X C} {K : Type*} [MeasurableSpace K]
    (e : K ≃ᵐ A.signals) (d : K ≃ᵐ B.signals)

/-- Loss when both the incumbent and the deviation use common coordinates. -/
def chartLoss (e : K ≃ᵐ A.signals) (ρ : ProbabilityMeasure K) (s : K → C) (a : K) :=
  A.model.loss (markedLaw (A.action ∘ e) ρ s) (A.action (e a), s a)

lemma chart_loss (ρ : ProbabilityMeasure K) {s : K → C} (hs : Measurable s) (a : K) :
    A.loss (ρ.map e) (s ∘ e.symm) (e a) = chartLoss e ρ s a := by
  simp only [loss, marked_reindex e A.measurable hs, chartLoss, comp_apply,
    e.symm_apply_apply]

lemma map_inverse (ρ : ProbabilityMeasure A.signals) :
    (ρ.map e.symm).map e = ρ := by
  rw [map_comp e.measurable e.symm.measurable]
  rw [show e ∘ e.symm = id from funext e.apply_symm_apply, map_id]

/-- The comparison of losses is required for *all* profiles, even when
the incumbent is infeasible. -/
def ofCharts (h : A.model.feasible ⊆ B.model.feasible)
    (hl : ∀ ρ s, Measurable s → ∀ a, chartLoss d ρ s a ≤ chartLoss e ρ s a) :
    A ⟶ B where
  send := d ∘ e.symm
  read := e ∘ d.symm
  measurable_send := d.measurable.comp e.symm.measurable
  measurable_read := e.measurable.comp d.symm.measurable
  recover x := by simp
  feasible := h
  bound ρ s hs y := by
    have he := hl (ρ.map e.symm) (s ∘ e) (hs.comp e.measurable) (d.symm y)
    rw [← chart_loss d _ (hs.comp e.measurable), ← chart_loss e _ (hs.comp e.measurable),
      map_inverse e, map_comp d.measurable e.symm.measurable] at he
    simpa only [comp_def, e.apply_symm_apply, d.apply_symm_apply] using he

/-- Transport through a bijective leg recovers a prescribed apex
profile iff the profile in stage coordinates passes the tests there. -/
theorem in_image_iff {f : A ⟶ B} (hf : LeftInverse f.send f.read)
    {ε : ℝ} (p : B.Profile ε) :
    (∃ q : A.Profile ε, q.transport f = p) ↔
      A.model.Plays A.action (p.lottery.map f.read) (p.plan ∘ f.send) ε := by
  constructor
  · rintro ⟨q, rfl⟩
    change A.model.Plays _ ((q.lottery.map f.send).map f.read) ((q.plan ∘ f.read) ∘ f.send) _
    rw [map_comp f.measurable_read f.measurable_send, comp_assoc, f.recover.id, map_id, comp_id]
    exact q.plays
  intro h
  refine ⟨⟨_, _, h⟩, Profile.ext ?_ ?_⟩
  · exact (map_comp f.measurable_send f.measurable_read p.lottery).trans (by
      rw [hf.id, map_id])
  exact funext fun a ↦ congrArg p.plan (hf a)

end PublicGame

end MathEconLib.VanishingSignals
