/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.ForMathlib.Topology.MetricSpace.FilteredColimit
public import Mathlib.Topology.Category.TopCat.EffectiveEpi

/-!
# The canonical map from observable to physical signals

Use the very same signal diagram in both categories. No condition
on the diagram or its indexing category is needed for surjectivity.
If the observation colimit is compact, its physical quotient is the
coequalizer of the pairs of labels it identifies.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

universe u v w

namespace MathEconLib.VanishingSignals.Observation

variable {J : Type v} [Category.{w} J] {F : J ⥤ MetCat.{u}} {m : Cocone F}
    {t : Cocone (F ⋙ forget₂ MetCat TopCat)}

/-- The map induced by the two colimit cocones. -/
def comparison (ht : IsColimit t) (m : Cocone F) : t.pt ⟶ TopCat.of m.pt :=
  ht.desc ((forget₂ MetCat TopCat).mapCocone m)

theorem comparison_leg (ht : IsColimit t) (m : Cocone F) (i : J) (a : F.obj i) :
    comparison ht m (t.ι.app i a) = m.ι.app i a :=
  ConcreteCategory.congr_hom (ht.fac ((forget₂ MetCat TopCat).mapCocone m) i) a

variable (ht : IsColimit t) (hm : IsColimit m)

theorem ι_comparison (ht : IsColimit t) (m : Cocone F) (i : J) :
    t.ι.app i ≫ comparison ht m = (forget₂ MetCat TopCat).map (m.ι.app i) :=
  ht.fac ((forget₂ MetCat TopCat).mapCocone m) i

/-- A change of signal diagram gives a commuting square comparing
the induced observable and physical maps. -/
theorem naturality {G : J ⥤ MetCat.{u}} {p : Cocone (G ⋙ forget₂ MetCat TopCat)}
    (hp : IsColimit p) (n : Cocone G) (α : F ⟶ G) :
    ht.map p (Functor.whiskerRight α (forget₂ MetCat TopCat)) ≫ comparison hp n =
      comparison ht m ≫ (forget₂ MetCat TopCat).map (hm.map n α) := by
  apply ht.hom_ext
  intro i
  erw [← Category.assoc, ht.ι_map, Category.assoc, ι_comparison,
    ← Category.assoc, ι_comparison, ← Functor.map_comp, hm.ι_map, Functor.map_comp]
  rfl

include hm in
theorem comparison_onto : Surjective (fun a : t.pt ↦ (comparison ht m a : m.pt)) := by
  intro x
  obtain ⟨i, a, rfl⟩ := MetCat.exists_rep hm x
  exact ⟨_, comparison_leg ht m i a⟩

include hm in
/-- Preservation is equivalent to invertibility of the canonical comparison. -/
theorem preserves_iff_iso :
    PreservesColimit F (forget₂ MetCat TopCat) ↔ IsIso (comparison ht m) := by
  constructor
  · intro hp
    exact (ht.coconePointUniqueUpToIso
      (isColimitOfPreserves (forget₂ MetCat TopCat) hm)).isIso_hom
  intro h
  have : IsIso (ht.desc ((forget₂ MetCat TopCat).mapCocone m)) := h
  exact preservesColimit_of_preserves_colimit_cocone hm
    (ht.ofPointIso (t := (forget₂ MetCat TopCat).mapCocone m))

variable [CompactSpace t.pt]

include ht hm in
/-- The metric colimit is compact whenever the observable colimit is. -/
theorem compact_metric : CompactSpace m.pt :=
  (comparison_onto ht hm).compactSpace (comparison ht m).hom.continuous

include hm in
theorem comparison_quotient :
    IsQuotientMap (fun a : t.pt ↦ (comparison ht m a : m.pt)) :=
  IsQuotientMap.of_surjective_continuous (comparison_onto ht hm)
    (comparison ht m).hom.continuous

include hm in
theorem effective : EffectiveEpi (comparison ht m) :=
  (TopCat.effectiveEpi_iff_isQuotientMap _).mpr (comparison_quotient ht hm)

include hm in
/-- A continuous response has a physical implementation precisely when
it gives one answer on each fiber. Its target can be any space. -/
theorem descends_iff {A : Type*} [TopologicalSpace A] (s : C(t.pt, A)) :
    (∃ g : C(m.pt, A), ∀ a, g (comparison ht m a) = s a) ↔
      ∀ a b, comparison ht m a = comparison ht m b → s a = s b := by
  constructor
  · rintro ⟨g, hg⟩ a b he
    rw [← hg, ← hg, he]
  intro h
  let q : t.pt → m.pt := fun a ↦ comparison ht m a
  let g := s ∘ surjInv (comparison_onto ht hm)
  have he : g ∘ q = s := funext fun a ↦ h _ _ (rightInverse_surjInv (comparison_onto ht hm) (q a))
  have hc : Continuous g := (comparison_quotient ht hm).continuous_iff.mpr
    (show Continuous (g ∘ q) by rw [he]; exact s.continuous)
  exact ⟨⟨g, hc⟩, congrFun he⟩

include hm in
/-- The physical observation is obtained by identifying exactly the
pairs in the kernel pair of the comparison. -/
def coequalizer (p : PullbackCone (comparison ht m) (comparison ht m)) (hp : IsLimit p) :
    IsColimit (Cofork.ofπ (comparison ht m) p.condition) := by
  have := effective ht hm
  exact isColimitCoforkOfEffectiveEpi _ p hp

include hm in
theorem preserves_iff_injective :
    PreservesColimit F (forget₂ MetCat TopCat) ↔
      Injective (fun a : t.pt ↦ (comparison ht m a : m.pt)) := by
  rw [preserves_iff_iso ht hm]
  constructor
  · intro hi
    exact (TopCat.homeoOfIso (asIso (comparison ht m))).injective
  intro hi
  let e : t.pt ≃ₜ m.pt := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨hi, comparison_onto ht hm⟩) (comparison ht m).hom.continuous
  exact (TopCat.isoOfHomeo (X := t.pt) (Y := TopCat.of m.pt) e).isIso_hom

end MathEconLib.VanishingSignals.Observation
