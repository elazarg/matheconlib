/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.GameRescaling

/-!
# Which game cocones report the limiting physical action?

The forward map of a game arrow can change the physical report.
For a cocone reporting the limiting action, the universal arrow out
of the observation game necessarily preserves it. Such arrows also
preserve the joint law, at every tolerance.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

universe u v w

namespace MathEconLib.VanishingSignals

open PublicModel MeasureTheory

namespace PublicGame

variable {X : Type u} {C : Type w} [MetricSpace X] [MetricSpace C]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C] [BorelSpace C]
    [CompactSpace X] [CompactSpace C] {A B : PublicGame X C}

/-- The forward map of the arrow commutes with the physical reports. -/
def PreservesAction (f : A ⟶ B) : Prop :=
  ∀ a, B.action (f.send a) = A.action a

/-- The readout is a left inverse on realized signals. Preserving
the physical report therefore preserves the entire joint mark law. -/
theorem PreservesAction.marked {f : A ⟶ B} (h : PreservesAction f) {ε : ℝ}
    (p : A.Profile ε) :
    markedLaw B.action (p.transport f).lottery (p.transport f).plan =
      markedLaw A.action p.lottery p.plan := by
  change (p.lottery.map f.send).map (fun b ↦ (B.action b, p.plan (f.read b))) = _
  erw [map_comp (B.measurable.prodMk (p.plays.1.comp f.measurable_read)) f.measurable_send]
  exact congrArg p.lottery.map (funext fun a ↦
    Prod.ext (h a) (congrArg p.plan (f.recover a)))

/-- A physical game observes exactly the reported action. -/
def physicalGame (G : PublicModel X C) : PublicGame X C :=
  ⟨G, MeasCat.of X, id, measurable_id⟩

/-- A measurable section lifts the physical game into the observation
game. Its readout forgets the extra information, including at deviations. -/
def ofSection (A : PublicGame X C) (r : X → A.signals) (hr : Measurable r)
    (he : RightInverse r A.action) : physicalGame A.model ⟶ A where
  send := r
  read := A.action
  measurable_send := hr
  measurable_read := A.measurable
  recover := he
  feasible := Subset.rfl
  bound ρ s hs b := by
    have h : markedLaw A.action (ρ.map r) (s ∘ A.action) = markedLaw id ρ s := by
      unfold markedLaw
      erw [map_comp (A.measurable.prodMk (hs.comp A.measurable)) hr]
      exact congrArg ρ.map (funext fun x ↦ Prod.ext (he x) (congrArg s (he x)))
    rw [loss, h]
    exact le_rfl

theorem ofSection_preserves (A : PublicGame X C) (r : X → A.signals) (hr : Measurable r)
    (he : RightInverse r A.action) : PreservesAction (ofSection A r hr he) :=
  he

/-- An arrow preserving reports cannot encode two labels above one
physical point in a target that observes only the physical action. -/
theorem PreservesAction.injective {f : A ⟶ B} (h : PreservesAction f)
    (hi : Injective B.action) : Injective A.action := by
  intro a b hab
  exact f.recover.injective (hi ((h a).trans (hab.trans (h b).symm)))

/-- Reindex a game whose incentives ignore physical signals. -/
def renameHom (e : A.signals ≃ᵐ B.signals) (he : A.model = B.model)
    (hi : A.model.MessageIndependent) : A ⟶ B where
  send := e
  read := e.symm
  measurable_send := e.measurable
  measurable_read := e.symm.measurable
  recover := e.left_inv
  feasible := he ▸ Subset.rfl
  bound ρ s hs b := by
    unfold loss
    rw [← he]
    refine le_of_eq (hi _ _ ?_ _ _ ?_)
    · rw [marked_reindex e B.measurable hs,
        mark_marginal (B.measurable.comp e.measurable) hs, mark_marginal A.measurable hs]
    rfl

/-- When incentives are independent of the physical report, every
measurable renaming with measurable inverse is a game isomorphism. -/
def renameIso (e : A.signals ≃ᵐ B.signals) (he : A.model = B.model)
    (hi : A.model.MessageIndependent) : A ≅ B where
  hom := renameHom e he hi
  inv := renameHom e.symm he.symm (he ▸ hi)
  hom_inv_id := by apply hom_ext <;> exact funext e.symm_apply_apply
  inv_hom_id := by apply hom_ext <;> exact funext e.apply_symm_apply

end PublicGame

namespace Rescaling.Evaluation.Decreasing

open PublicGame
open scoped Rescaling.StageBorel

variable {J : Type v} [Preorder J] [Nonempty J] [IsDirectedOrder J]
    {K : Type u} [MetricSpace K] [MeasurableSpace K] [BorelSpace K]
    {X : Type u} {C : Type w} [MetricSpace X] [MetricSpace C]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C] [BorelSpace C]
    [CompactSpace X] [CompactSpace C]
    {S : Rescaling J K} {q : K → X} {R : S.Evaluation q} {G : PublicModel X C}
    (h : R.Decreasing G)

/-- The report of a signal in the cocone equals the pointwise
limit of its physical actions under changes of scale. -/
def ReportsLimit (c : Cocone h.games) : Prop :=
  ∀ (i : J) (z : K), Tendsto (fun j ↦ R.action j (S.code j z)) atTop
    (𝓝 (c.pt.action ((c.ι.app i).send (S.code i z))))

theorem reports_limit : h.ReportsLimit h.cocone := by
  intro i z
  change Tendsto _ _ (𝓝 (q ((S.code i).symm (S.code i z))))
  rw [Homeomorph.symm_apply_apply]
  exact R.converges.tendsto_at z

/-- Uniqueness of physical limits forces the universal game arrow
to preserve reports exactly. -/
theorem reportsLimit_iff (c : Cocone h.games) :
    h.ReportsLimit c ↔ PreservesAction (h.gameColimit.desc c) := by
  have he (i : J) (z : K) :
      (c.ι.app i).send (S.code i z) = (h.gameColimit.desc c).send z := by
    rw [← h.gameColimit.fac c i]
    exact congrArg (h.gameColimit.desc c).send ((S.code i).symm_apply_apply z)
  constructor
  · intro hc z
    let i := Classical.arbitrary J
    have h₁ := hc i z
    erw [he i z] at h₁
    exact tendsto_nhds_unique h₁ (R.converges.tendsto_at z)
  intro hd i z
  erw [he i z, hd]
  exact R.converges.tendsto_at z

/-- The colimiting game is universal among cocones with the
prescribed physical limits, with an action-preserving mediator. -/
theorem unique_report (c : Cocone h.games) (hc : h.ReportsLimit c) :
    ∃! d : h.cocone.pt ⟶ c.pt, PreservesAction d ∧
      ∀ i, h.cocone.ι.app i ≫ d = c.ι.app i :=
  ⟨h.gameColimit.desc c, ⟨(h.reportsLimit_iff c).mp hc, h.gameColimit.fac c⟩,
    fun d hd ↦ h.gameColimit.uniq c d hd.2⟩

end Rescaling.Evaluation.Decreasing

end MathEconLib.VanishingSignals
