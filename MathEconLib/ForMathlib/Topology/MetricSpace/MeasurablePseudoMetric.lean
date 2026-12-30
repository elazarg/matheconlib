/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.ForMathlib.Topology.MetricSpace.Nonexpanding
public import Mathlib.MeasureTheory.Category.MeasCat

/-!
# Pseudometric spaces with a separate measurable structure

A space carries both a pseudometric and a σ-algebra. A morphism is
nonexpansive and measurable. Neither structure is required to determine
the other. A cocone that is colimiting on the carrier and separately
in each structure is colimiting for their combination.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function

noncomputable section

universe u v

/-- A nonexpansive map measurable for the specified σ-algebras. -/
structure MeasurableNonexpandingMap (X : Type u) (Y : Type v)
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    extends NonexpandingMap X Y where
  measurable : Measurable toFun

namespace MeasurableNonexpandingMap

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

instance : FunLike (MeasurableNonexpandingMap X Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by
    have he : f.toNonexpandingMap = g.toNonexpandingMap := DFunLike.coe_injective h
    cases f
    cases g
    congr

/-- Identity measurable nonexpansive map. -/
def id (X : Type*) [PseudoMetricSpace X] [MeasurableSpace X] : MeasurableNonexpandingMap X X :=
  ⟨NonexpandingMap.id X, measurable_id⟩

/-- Composition respects both structures. -/
def comp (g : MeasurableNonexpandingMap Y Z) (f : MeasurableNonexpandingMap X Y) :
    MeasurableNonexpandingMap X Z :=
  ⟨g.toNonexpandingMap.comp f.toNonexpandingMap, g.measurable.comp f.measurable⟩

end MeasurableNonexpandingMap

/-- Pseudometric spaces with a separately specified σ-algebra. -/
structure MeasPMetCat where
  /-- The underlying set. -/
  carrier : Type u
  /-- The distance, allowed to vanish on distinct points. -/
  [pseudo : PseudoMetricSpace carrier]
  /-- The measurable sets, possibly separating points of distance zero. -/
  [events : MeasurableSpace carrier]

attribute [instance] MeasPMetCat.pseudo MeasPMetCat.events

namespace MeasPMetCat

instance : CoeSort MeasPMetCat.{u} (Type u) := ⟨carrier⟩

/-- Bundle the two structures on a common carrier. -/
def of (X : Type u) [PseudoMetricSpace X] [MeasurableSpace X] : MeasPMetCat.{u} := ⟨X⟩

instance : LargeCategory MeasPMetCat.{u} where
  Hom X Y := MeasurableNonexpandingMap X Y
  id X := MeasurableNonexpandingMap.id X
  comp f g := MeasurableNonexpandingMap.comp g f

instance : ConcreteCategory MeasPMetCat.{u} (fun X Y ↦ MeasurableNonexpandingMap X Y) where
  hom f := f
  ofHom f := f

instance : HasForget₂ MeasPMetCat.{u} PMetCat.{u} where
  forget₂.obj X := PMetCat.of X
  forget₂.map f := (ConcreteCategory.hom f).toNonexpandingMap

instance : HasForget₂ MeasPMetCat.{u} MeasCat.{u} where
  forget₂.obj X := MeasCat.of X
  forget₂.map f := ⟨f, (ConcreteCategory.hom f).measurable⟩

/-- Equip a metric space with its Borel events before passing to a colimit. -/
def ofBorel : MetCat.{u} ⥤ MeasPMetCat.{u} where
  obj X := @of X _ (borel X)
  map f := ⟨ConcreteCategory.hom f, (ConcreteCategory.hom f).continuous.borel_measurable⟩

variable {J : Type v} [Category* J] {F : J ⥤ MeasPMetCat.{u}} {c : Cocone F}

/-- It suffices to compute the colimit on the common carrier and
separately on its measurable and pseudometric structures. -/
def jointColimit
    (hp : IsColimit ((forget₂ MeasPMetCat PMetCat).mapCocone c))
    (hm : IsColimit ((forget₂ MeasPMetCat MeasCat).mapCocone c))
    (hs : IsColimit ((forget MeasPMetCat).mapCocone c)) :
    IsColimit c := by
  let p (d : Cocone F) : NonexpandingMap c.pt d.pt :=
    ConcreteCategory.hom (hp.desc ((forget₂ MeasPMetCat PMetCat).mapCocone d))
  have ep (d : Cocone F) (j : J) (x : F.obj j) : p d (c.ι.app j x) = d.ι.app j x :=
    ConcreteCategory.congr_hom (hp.fac ((forget₂ MeasPMetCat PMetCat).mapCocone d) j) x
  have uniq (d : Cocone F) (f : c.pt → d.pt) (hf : ∀ j x, f (c.ι.app j x) = d.ι.app j x) :
      f = ⇑(p d) := by
    have e : TypeCat.ofHom f = TypeCat.ofHom ⇑(p d) := by
      apply hs.hom_ext
      intro j
      exact ConcreteCategory.hom_ext _ _ fun x ↦ (hf j x).trans (ep d j x).symm
    exact funext (ConcreteCategory.congr_hom e)
  have meas (d : Cocone F) : Measurable (p d) := by
    let f := hm.desc ((forget₂ MeasPMetCat MeasCat).mapCocone d)
    have e := uniq d (fun x ↦ f x) (fun j x ↦
      ConcreteCategory.congr_hom (hm.fac ((forget₂ MeasPMetCat MeasCat).mapCocone d) j) x)
    rw [← e]
    exact (ConcreteCategory.hom f).2
  refine ⟨fun d ↦ (⟨p d, meas d⟩ : MeasurableNonexpandingMap c.pt d.pt), ?_, ?_⟩
  · intro d j
    exact ConcreteCategory.hom_ext _ _ (ep d j)
  intro d f hf
  exact ConcreteCategory.hom_ext _ _ (congrFun (uniq d f fun j x ↦
    ConcreteCategory.congr_hom (hf j) x))

end MeasPMetCat
