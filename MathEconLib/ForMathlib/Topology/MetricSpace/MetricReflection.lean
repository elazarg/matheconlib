/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.ForMathlib.Topology.MetricSpace.Nonexpanding
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# The metric reflection of a pseudometric space

Taking the quotient by distance zero is left adjoint to the inclusion of
metric spaces. Consequently it preserves every existing colimit. When the
limiting distance is pulled back along a surjection to physical states, that
surjection presents the quotient isometrically.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function

noncomputable section

universe u v

namespace NonexpandingMap

variable {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]

theorem identifies (f : NonexpandingMap X Y) (x y : X) (h : Inseparable x y) : f x = f y :=
  dist_eq_zero.mp (le_antisymm ((f.dist_le x y).trans (Metric.inseparable_iff.mp h).le)
    dist_nonneg)

/-- Factor a nonexpansive map to a separated space through the metric quotient. -/
def descend (f : NonexpandingMap X Y) : NonexpandingMap (SeparationQuotient X) Y where
  toFun := SeparationQuotient.lift f f.identifies
  dist_le := by
    intro a b
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk a
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk b
    exact f.dist_le x y

@[simp] lemma descend_mk (f : NonexpandingMap X Y) (x : X) :
    f.descend (SeparationQuotient.mk x) = f x := rfl

/-- Recognize a distance-zero quotient by its distances and its image. -/
def quotientEquiv (q : X → Y) (hq : Surjective q)
    (hd : ∀ x y, dist (q x) (q y) = dist x y) : SeparationQuotient X ≃ᵢ Y := by
  let f := (NonexpandingMap.mk q (fun x y ↦ (hd x y).le)).descend
  have hi : Isometry f := by
    apply Isometry.of_dist_eq
    intro a b
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk a
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk b
    exact hd x y
  have hs : Surjective f := by
    intro b
    obtain ⟨x, rfl⟩ := hq b
    exact ⟨SeparationQuotient.mk x, rfl⟩
  exact ⟨Equiv.ofBijective _ ⟨hi.injective, hs⟩, hi⟩

@[simp] lemma quotientEquiv_mk (q : X → Y) (hq : Surjective q)
    (hd : ∀ x y, dist (q x) (q y) = dist x y) (x : X) :
    quotientEquiv q hq hd (SeparationQuotient.mk x) = q x := rfl

end NonexpandingMap

namespace PMetCat

/-- The functor sending each pseudometric space to its separated quotient. -/
def separate : PMetCat.{u} ⥤ MetCat.{u} where
  obj X := MetCat.of (SeparationQuotient X)
  map {X Y} f := NonexpandingMap.descend
    (X := X) (Y := SeparationQuotient Y)
    ⟨fun x ↦ SeparationQuotient.mk (f x), (ConcreteCategory.hom f).dist_le⟩
  map_id X := by
    refine ConcreteCategory.hom_ext (X := MetCat.of (SeparationQuotient X))
      (Y := MetCat.of (SeparationQuotient X)) _ _ ?_
    intro a
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk (X := X) a
    rfl
  map_comp {X Y Z} f g := by
    refine ConcreteCategory.hom_ext (X := MetCat.of (SeparationQuotient X))
      (Y := MetCat.of (SeparationQuotient Z)) _ _ ?_
    intro a
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk (X := X) a
    rfl

/-- Metric reflection. The unit is the quotient projection. -/
def reflection : separate.{u} ⊣ forget₂ MetCat PMetCat :=
  Adjunction.mkOfHomEquiv {
    homEquiv X Y := {
      toFun f := (⟨fun x ↦ f (SeparationQuotient.mk x),
        fun x y ↦ (ConcreteCategory.hom f).dist_le (SeparationQuotient.mk x)
          (SeparationQuotient.mk y)⟩ : NonexpandingMap X Y)
      invFun f := NonexpandingMap.descend (X := X) (Y := Y) (ConcreteCategory.hom f)
      left_inv f := by
        refine ConcreteCategory.hom_ext (X := separate.obj X) (Y := Y) _ _ ?_
        intro a
        obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk (X := X) a
        rfl
      right_inv _ := rfl }
    homEquiv_naturality_left_symm {X' X Y} f g := by
      refine ConcreteCategory.hom_ext (X := separate.obj X') (Y := Y) _ _ ?_
      intro a
      obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk (X := X') a
      rfl
    homEquiv_naturality_right _ _ := rfl }

instance : separate.{u}.IsLeftAdjoint := reflection.isLeftAdjoint

/-- Compute any metric colimit by reflecting a pseudometric colimit,
provided the latter exists. -/
def separatedColimit {J : Type*} [Category* J] {F : J ⥤ PMetCat.{u}}
    {c : Cocone F} (h : IsColimit c) : IsColimit (separate.mapCocone c) :=
  isColimitOfPreserves separate h

end PMetCat
