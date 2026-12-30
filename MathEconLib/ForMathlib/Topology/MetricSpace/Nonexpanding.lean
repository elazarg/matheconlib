/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Metric and pseudometric spaces with nonexpansive maps

The bound one is part of the choice of morphisms. An invertible continuous
rescaling can fail to be an isomorphism in these categories.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function

noncomputable section

universe u v

/-- A map that does not increase any distance. -/
structure NonexpandingMap (X : Type u) (Y : Type v)
    [PseudoMetricSpace X] [PseudoMetricSpace Y] where
  /-- Underlying function. -/
  toFun : X → Y
  dist_le : ∀ x y, dist (toFun x) (toFun y) ≤ dist x y

namespace NonexpandingMap

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

instance : FunLike (NonexpandingMap X Y) X Y where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- The identity preserves all distances. -/
def id (X : Type*) [PseudoMetricSpace X] : NonexpandingMap X X :=
  ⟨fun x ↦ x, fun _ _ ↦ le_rfl⟩

/-- Composite of two nonexpansive maps. -/
def comp (g : NonexpandingMap Y Z) (f : NonexpandingMap X Y) : NonexpandingMap X Z :=
  ⟨g ∘ f, fun x y ↦ (g.dist_le _ _).trans (f.dist_le x y)⟩

theorem lipschitz (f : NonexpandingMap X Y) : LipschitzWith 1 f :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa using! f.dist_le x y

theorem continuous (f : NonexpandingMap X Y) : Continuous f := f.lipschitz.continuous

end NonexpandingMap

/-- Pseudometric spaces and nonexpansive maps. -/
structure PMetCat where
  /-- Underlying set. -/
  carrier : Type u
  /-- Pseudometric, allowed to identify different points at distance zero. -/
  [str : PseudoMetricSpace carrier]

attribute [instance] PMetCat.str

namespace PMetCat

instance : CoeSort PMetCat.{u} (Type u) := ⟨carrier⟩

/-- Bundle a pseudometric space. -/
def of (X : Type u) [PseudoMetricSpace X] : PMetCat.{u} := ⟨X⟩

instance : LargeCategory PMetCat.{u} where
  Hom X Y := NonexpandingMap X Y
  id X := NonexpandingMap.id X
  comp f g := NonexpandingMap.comp g f

instance : ConcreteCategory PMetCat.{u} (fun X Y ↦ NonexpandingMap X Y) where
  hom f := f
  ofHom f := f

instance : HasForget₂ PMetCat.{u} TopCat.{u} where
  forget₂.obj X := TopCat.of X
  forget₂.map f := TopCat.ofHom ⟨f, (ConcreteCategory.hom f).continuous⟩

end PMetCat

/-- Metric spaces and nonexpansive maps. -/
structure MetCat where
  /-- Underlying set. -/
  carrier : Type u
  /-- Distinct points have positive distance. -/
  [str : MetricSpace carrier]

attribute [instance] MetCat.str

namespace MetCat

instance : CoeSort MetCat.{u} (Type u) := ⟨carrier⟩

/-- Bundle a metric space. -/
def of (X : Type u) [MetricSpace X] : MetCat.{u} := ⟨X⟩

instance : LargeCategory MetCat.{u} where
  Hom X Y := NonexpandingMap X Y
  id X := NonexpandingMap.id X
  comp f g := NonexpandingMap.comp g f

instance : ConcreteCategory MetCat.{u} (fun X Y ↦ NonexpandingMap X Y) where
  hom f := f
  ofHom f := f

instance : HasForget₂ MetCat.{u} PMetCat.{u} where
  forget₂.obj X := PMetCat.of X
  forget₂.map f := f

instance : HasForget₂ MetCat.{u} TopCat.{u} where
  forget₂ := forget₂ MetCat.{u} PMetCat.{u} ⋙ forget₂ PMetCat.{u} TopCat.{u}

end MetCat
