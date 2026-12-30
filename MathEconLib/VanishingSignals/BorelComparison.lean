/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.ForMathlib.MeasureTheory.CompactCover
public import MathEconLib.VanishingSignals.StageOutcomes

/-!
# Borel colimits of countable diagrams of compact metric spaces

The Borel functor preserves the Top colimit if the latter is Hausdorff.
The composite from Met to measurable spaces preserves the original
colimit precisely when no two labels have the same physical image.
The observation colimit need not be compact.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

universe u v w

namespace MathEconLib.VanishingSignals.Observation

open MeasureTheory TopologicalSpace
open scoped Rescaling.StageBorel

variable {J : Type v} [Category.{w} J] {F : J ⥤ MetCat.{u}} {m : Cocone F}
    {t : Cocone (F ⋙ forget₂ MetCat TopCat)}

variable (ht : IsColimit t) (hm : IsColimit m)

include ht in
theorem labels_cover (x : t.pt) : ∃ i a, labelLeg t i a = x := by
  obtain ⟨i, a, he⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget TopCat) ht) x
  exact ⟨i, a, he⟩

theorem continuous_labelLeg (t : Cocone (F ⋙ forget₂ MetCat TopCat)) (i : J) :
    Continuous (labelLeg t i) := (t.ι.app i).hom.continuous

theorem continuous_metricLeg (m : Cocone F) (i : J) :
    Continuous (metricLeg m i) := (ConcreteCategory.hom (m.ι.app i)).continuous

variable [Countable J] [∀ i, CompactSpace (F.obj i)]

include ht in
theorem separable_labels : SeparableSpace t.pt := by
  have he : ⋃ i, range (labelLeg t i) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i, a, h⟩ := labels_cover ht x
    exact mem_iUnion.mpr ⟨i, a, h⟩
  rw [← isSeparable_univ_iff, ← he]
  exact IsSeparable.iUnion fun i ↦ isSeparable_range (continuous_labelLeg t i)

variable [T2Space t.pt]

include ht in
/-- The stagewise Borel events give exactly the Borel structure
of the Hausdorff observation colimit. -/
def borelColimit : IsColimit (Borel.mapCocone t) := by
  let h := isColimitOfPreserves (forget TopCat) ht
  let d (c : Cocone ((F ⋙ forget₂ MetCat TopCat) ⋙ Borel)) :
      Cocone ((F ⋙ forget₂ MetCat TopCat) ⋙ forget TopCat) :=
    (forget MeasCat).mapCocone c
  let g (c : Cocone ((F ⋙ forget₂ MetCat TopCat) ⋙ Borel)) : t.pt → c.pt :=
    h.desc (d c)
  have leg (c : Cocone ((F ⋙ forget₂ MetCat TopCat) ⋙ Borel)) (i : J) (a : F.obj i) :
      g c (labelLeg t i a) = c.ι.app i a :=
    ConcreteCategory.congr_hom (h.fac (d c) i) a
  let := borel t.pt
  have : BorelSpace t.pt := ⟨rfl⟩
  have hg (c : Cocone ((F ⋙ forget₂ MetCat TopCat) ⋙ Borel)) : Measurable (g c) := by
    apply measurable_of_compact_cover (labelLeg t) (continuous_labelLeg t) (labels_cover ht)
    intro i
    have e : g c ∘ labelLeg t i = (fun a ↦ c.ι.app i a) := funext (leg c i)
    rw [e]
    exact (c.ι.app i).property
  refine { desc := fun c ↦ ⟨g c, hg c⟩, fac := ?_, uniq := ?_ }
  · exact fun c i ↦ ConcreteCategory.hom_ext _ _ (leg c i)
  intro c f hf
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  obtain ⟨i, a, ha⟩ := labels_cover ht x
  subst x
  exact (ConcreteCategory.congr_hom (hf i) a).trans (leg c i a).symm

include ht in
theorem preserves_borel : PreservesColimit (F ⋙ forget₂ MetCat TopCat) Borel :=
  preservesColimit_of_preserves_colimit_cocone ht (borelColimit ht)

omit [T2Space t.pt] in
include hm in
/-- If the physical map is one-to-one, its inverse is Borel.
Test the inverse on the physical images of the compact stages. -/
def measurableEquiv [MeasurableSpace t.pt] [BorelSpace t.pt]
    (hi : Injective (physical ht m)) : t.pt ≃ᵐ m.pt := by
  let e : t.pt ≃ m.pt := Equiv.ofBijective _ ⟨hi, comparison_onto ht hm⟩
  refine ⟨e, measurable_physical ht, ?_⟩
  apply measurable_of_compact_cover (metricLeg m) (continuous_metricLeg m) (MetCat.exists_rep hm)
  intro i
  have he : e.symm ∘ metricLeg m i = labelLeg t i :=
    funext fun a ↦ e.symm_apply_eq.mpr (physical_leg ht i a).symm
  rw [he]
  exact (continuous_labelLeg t i).measurable

omit [Countable J] [∀ i, CompactSpace (F.obj i)] [T2Space t.pt] in
include hm in
/-- A Borel cocone that remembers all labels must factor through
the metric colimit if the functor to measurable spaces preserves it. -/
theorem injective_of_meas (h : PreservesColimit F (forget₂ MetCat TopCat ⋙ Borel)) :
    Injective (physical ht m) := by
  have hc := isColimitOfPreserves (forget₂ MetCat TopCat ⋙ Borel) hm
  let c : Cocone (F ⋙ forget₂ MetCat TopCat ⋙ Borel) := Borel.mapCocone t
  let g : m.pt → t.pt := hc.desc c
  have hi : LeftInverse g (physical ht m) := by
    intro z
    obtain ⟨i, a, rfl⟩ := labels_cover ht z
    change g (physical ht m (t.ι.app i a)) = t.ι.app i a
    rw [physical_leg ht i a]
    exact ConcreteCategory.congr_hom (hc.fac c i) a
  exact hi.injective

include hm in
/-- For countably many compact stages and a Hausdorff Top colimit,
loss of Borel information is precisely loss of distinct points. -/
theorem preserves_meas_iff :
    PreservesColimit F (forget₂ MetCat TopCat ⋙ Borel) ↔ Injective (physical ht m) := by
  refine ⟨injective_of_meas ht hm, fun hi ↦ ?_⟩
  let := borel t.pt
  have : BorelSpace t.pt := ⟨rfl⟩
  let e := measurableEquiv ht hm hi
  let c : Cocone ((F ⋙ forget₂ MetCat TopCat) ⋙ Borel) :=
    (forget₂ MetCat TopCat ⋙ Borel).mapCocone m
  let f : (Borel.mapCocone t).pt ≅ c.pt := {
    hom := ⟨e, e.measurable⟩
    inv := ⟨e.symm, e.symm.measurable⟩
    hom_inv_id := Subtype.ext (funext e.symm_apply_apply)
    inv_hom_id := Subtype.ext (funext e.apply_symm_apply) }
  have he : f.hom = (borelColimit ht).desc c :=
    (borelColimit ht).uniq c f.hom (fun i ↦ ConcreteCategory.hom_ext _ _ (physical_leg ht i))
  have : IsIso ((borelColimit ht).desc c) := he ▸ f.isIso_hom
  exact preservesColimit_of_preserves_colimit_cocone hm ((borelColimit ht).ofPointIso (t := c))

open unitInterval IntervalPlay Matching
open scoped MathEconLib.VanishingSignals.Dynamic

set_option synthInstance.maxSize 1024

variable [MeasurableSpace t.pt] [BorelSpace t.pt] [CompactSpace m.pt]

include hm in
/-- Borel reindexing suffices for any public game, even when
the inverse map on observations need not be continuous. -/
theorem sequential_of_meas
    (hp : PreservesColimit F (forget₂ MetCat TopCat ⋙ Borel))
    {N : Type*} {A : N → Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, BorelSpace (A i)] (u : C(Followers.Actions m.pt A, ℝ))
    (v : N → C(Followers.Actions m.pt A, ℝ))
    (ν : ProbabilityMeasure (Followers.Actions m.pt A)) (ε : ℝ) :
    Followers.SequentialLaw u v (physical ht m) ν ε ↔ Followers.SequentialLaw u v id ν ε := by
  have := separable_labels ht
  let e := measurableEquiv ht hm (injective_of_meas ht hm hp)
  apply exists_congr
  intro μ
  refine and_congr ?_ Iff.rfl
  rw [Followers.sequential_iff u v (measurable_physical ht),
    Followers.sequential_iff u v measurable_id]
  exact PublicModel.reindex measurable_id e

include hm in
/-- The exact categorical criterion for the Borel strategy class.
The observable colimit may be noncompact. -/
theorem preserves_meas_iff_sequential :
    PreservesColimit F (forget₂ MetCat TopCat ⋙ Borel) ↔
      ∀ ν, Followers.SequentialLaw (overPayoff m.pt false) (overPayoff m.pt)
        (physical ht m) ν 0 ↔
        Followers.SequentialLaw (overPayoff m.pt false) (overPayoff m.pt) id ν 0 := by
  classical
  refine ⟨fun hp ν ↦ sequential_of_meas ht hm hp _ _ ν 0, fun he ↦ ?_⟩
  apply (preserves_meas_iff ht hm).mpr
  intro a b hab
  by_contra hn
  have := separable_labels ht
  let s : t.pt → I := fun z ↦ if z = a then 0 else 1
  have hs : Measurable s := Measurable.ite (measurableSet_singleton a)
    measurable_const measurable_const
  have hne : s a ≠ s b := by simp [s, Ne.symm hn]
  have hq := measurable_physical ht (m := m)
  apply separating_pair hq hs hab hne
  apply Followers.Implements.conditionalProduct (u := overPayoff m.pt false) (v := overPayoff m.pt)
  rw [← Followers.sequential_law_iff, ← he]
  exact ⟨_, (Followers.sequential_iff _ _ hq).mpr (ranked_equilibrium hq hs _), rfl⟩

end MathEconLib.VanishingSignals.Observation
