/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.ForMathlib.Topology.MetricSpace.MetricReflection
public import Mathlib.MeasureTheory.Category.MeasCat
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# A single diagram of signals and its observation colimits

Use coordinates on a common label space `K`. The connecting arrows carry a
signal to the signal encoding the same label at any later stage. In Top
the compatible decoders exhibit the colimit. This colimit is absolute,
so we get the Set and Meas answers by applying functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v

/-- A directed system of signals in which each stage is a homeomorphic
copy of a common space and the physical distances decrease. -/
structure Rescaling (J : Type v) [Preorder J] (K : Type u) [TopologicalSpace K] where
  /-- The physical signal space at each scale. -/
  stage : J → MetCat.{u}
  /-- Encode and decode the same label at any scale. -/
  code : ∀ i, K ≃ₜ stage i
  decreasing : ∀ a b, Antitone (fun i ↦ dist (code i a) (code i b))

namespace Rescaling

variable {J : Type v} [Preorder J] {K : Type u} [TopologicalSpace K] (S : Rescaling J K)

/-- Carry a signal from stage `i` to stage `j`, preserving its label. -/
def rescale (i j : J) (x : S.stage i) := S.code j ((S.code i).symm x)

@[simp] lemma rescale_code (i j : J) (a : K) :
    S.rescale i j (S.code i a) = S.code j a := by simp [rescale]

@[simp] lemma decode_rescale (i j : J) (x : S.stage i) :
    (S.code j).symm (S.rescale i j x) = (S.code i).symm x := by simp [rescale]

/-- The physical diagram. Its arrows are nonexpansive in the forward direction. -/
def diagram : J ⥤ MetCat.{u} where
  obj := S.stage
  map {i j} f := (⟨S.rescale i j, fun x y ↦ by
    simpa only [rescale, Homeomorph.apply_symm_apply] using
      S.decreasing ((S.code i).symm x) ((S.code i).symm y) (leOfHom f)⟩ :
      NonexpandingMap (S.stage i) (S.stage j))
  map_id i := by
    refine ConcreteCategory.hom_ext (X := S.stage i) (Y := S.stage i) _ _ ?_
    exact fun x ↦ (S.code i).apply_symm_apply x
  map_comp {i j k} f g := by
    refine ConcreteCategory.hom_ext (X := S.stage i) (Y := S.stage k) _ _ ?_
    intro x
    exact (congrArg (S.code k) (S.decode_rescale i j x)).symm

/-- Every stage decoder is a leg of a single cocone into the label space. -/
def topCocone : Cocone (S.diagram ⋙ forget₂ MetCat TopCat) where
  pt := TopCat.of K
  ι := {
    app i := TopCat.ofHom ⟨(S.code i).symm, (S.code i).symm.continuous⟩
    naturality := by
      intro i j f
      refine ConcreteCategory.hom_ext (X := TopCat.of (S.stage i)) (Y := TopCat.of K) _ _ ?_
      exact S.decode_rescale i j }

lemma top_isIso (i : J) : IsIso (S.topCocone.ι.app i) := by
  let e : TopCat.of (S.stage i) ≅ TopCat.of K := TopCat.isoOfHomeo (S.code i).symm
  exact e.isIso_hom

variable [Nonempty J] [IsDirectedOrder J]

/-- A cocone of isomorphisms on a filtered diagram is a colimit cocone. -/
def isoCocone {I C : Type*} [Category* I] [IsFiltered I] [Category* C] {F : I ⥤ C}
    (c : Cocone F) (h : ∀ i, IsIso (c.ι.app i)) : IsColimit c := by
  let i : I := Classical.choice IsFiltered.nonempty
  have hf : F.IsEventuallyConstantFrom i :=
    fun _ f ↦ IsIso.of_isIso_fac_right (c.w f)
  exact hf.isColimitOfIsIso c

/-- The answer in Top is the original label space. -/
def topColimit : IsColimit S.topCocone :=
  isoCocone S.topCocone S.top_isIso

/-- This observation colimit survives every functor out of Top. -/
def absolute {C : Type*} [Category* C] (F : TopCat.{u} ⥤ C) :
    IsColimit (F.mapCocone S.topCocone) := by
  refine isoCocone _ fun i ↦ ?_
  have := S.top_isIso i
  exact F.map_isIso (S.topCocone.ι.app i)

/-- The answer in Set is the underlying set of labels. -/
def setColimit : IsColimit ((forget TopCat).mapCocone S.topCocone) := S.absolute _

/-- The answer in Meas has the original Borel sets of the label space. -/
def measColimit : IsColimit (Borel.mapCocone S.topCocone) := S.absolute _

end Rescaling

end MathEconLib.VanishingSignals
