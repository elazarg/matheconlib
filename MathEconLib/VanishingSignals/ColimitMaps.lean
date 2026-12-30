/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.MetricColimit

/-!
# Naturality of the two observation spaces

A map of systems induces a continuous map on labels and a nonexpansive
map on physical states. The square formed with the comparisons commutes.
This applies both to inclusions of used signals and to projections
describing which signals each player observes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v

namespace Rescaling

variable {J : Type v} [Preorder J] {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    {S : Rescaling J K} {T : Rescaling J L}

/-- A map on labels that does not increase distances at any stage. -/
def Tracks (S : Rescaling J K) (T : Rescaling J L) (f : K → L) : Prop :=
  ∀ i a b, dist (T.code i (f a)) (T.code i (f b)) ≤ dist (S.code i a) (S.code i b)

variable {f : K → L}

/-- An arrow on labels acts on each stage by decoding and recoding. -/
def Tracks.transformation (hf : S.Tracks T f) : S.diagram ⟶ T.diagram where
  app i := (⟨T.code i ∘ f ∘ (S.code i).symm, fun a b ↦ by
    simpa only [comp_apply, Homeomorph.apply_symm_apply] using
      hf i ((S.code i).symm a) ((S.code i).symm b)⟩ :
        NonexpandingMap (S.stage i) (T.stage i))
  naturality := by
    intro i j g
    refine ConcreteCategory.hom_ext (X := S.stage i) (Y := T.stage j) _ _ ?_
    intro x
    exact (congrArg (T.code j ∘ f) (S.decode_rescale i j x)).trans
      (T.rescale_code i j (f ((S.code i).symm x))).symm

variable [Nonempty J] [IsDirectedOrder J]

/-- The continuous map induced on the topological colimits. -/
def labelMap (α : S.diagram ⟶ T.diagram) : K → L :=
  S.topColimit.map T.topCocone (Functor.whiskerRight α (forget₂ MetCat TopCat))

theorem labelMap_apply (α : S.diagram ⟶ T.diagram) (i : J) (a : K) :
    labelMap α a = (T.code i).symm (α.app i (S.code i a)) := by
  exact (congrArg (labelMap α) ((S.code i).symm_apply_apply a)).symm.trans
    (ConcreteCategory.congr_hom (S.topColimit.ι_map T.topCocone
      (Functor.whiskerRight α (forget₂ MetCat TopCat)) i) (S.code i a))

theorem Tracks.labels (hf : S.Tracks T f) : labelMap hf.transformation = f := by
  let i := Classical.arbitrary J
  funext a
  rw [labelMap_apply _ i]
  exact ((T.code i).symm_apply_apply _).trans (congrArg f ((S.code i).symm_apply_apply a))

theorem tracks_labelMap (α : S.diagram ⟶ T.diagram) : S.Tracks T (labelMap α) := by
  intro i a b
  erw [labelMap_apply α i, labelMap_apply α i, Homeomorph.apply_symm_apply,
    Homeomorph.apply_symm_apply]
  exact (ConcreteCategory.hom (α.app i)).dist_le _ _

theorem transformation_labelMap (α : S.diagram ⟶ T.diagram) :
    (tracks_labelMap α).transformation = α := by
  apply NatTrans.ext
  funext i
  refine ConcreteCategory.hom_ext (X := S.stage i) (Y := T.stage i) _ _ ?_
  intro x
  change T.code i (labelMap α ((S.code i).symm x)) = _
  rw [labelMap_apply α i, Homeomorph.apply_symm_apply]
  exact (T.code i).apply_symm_apply _

variable {X Y : Type u} [MetricSpace X] [MetricSpace Y] {q : K → X} {r : L → Y}
    (h : S.Projection q) (k : T.Projection r)

/-- Naturality of the comparison between the Top and Met colimits. -/
theorem Projection.naturality (α : S.diagram ⟶ T.diagram) (a : K) :
    h.metricColimit.map k.metricCocone α (q a) = r (labelMap α a) := by
  let i := Classical.arbitrary J
  rw [labelMap_apply α i]
  exact (congrArg (fun x : X ↦ h.metricColimit.map k.metricCocone α x)
    (h.metric_leg i a)).symm.trans
      (ConcreteCategory.congr_hom (h.metricColimit.ι_map k.metricCocone α i) (S.code i a))

end Rescaling

end MathEconLib.VanishingSignals
