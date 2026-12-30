/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.Tolerance
public import Mathlib.CategoryTheory.Limits.ColimitLimit

/-!
# Interchanging scale and regret limits

The canonical map from the colimit of the limits to the limit of the
colimits is the inclusion of the attained profiles, whenever every
apex profile is attainable with arbitrarily small slack. This is a
computation of Mathlib's comparison map for the actual bifunctor of
profiles, including the off-path plans.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology MeasureTheory

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v w

namespace PublicGame

variable {X : Type u} {C : Type w} [MetricSpace X] [MetricSpace C]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C] [BorelSpace C]
    [CompactSpace X] [CompactSpace C]

variable {J : Type v} [Category* J] {D : J ⥤ PublicGame X C} (c : Cocone D)
    {ε δ : ℝ}

/-- Take the limit over tolerances at every stage. -/
def precisionCone (D : J ⥤ PublicGame X C) (ε : ℝ) : Cone (regretDiagram D ε) where
  pt := D ⋙ equilibria ε
  π := {
    app d := Functor.whiskerLeft D (relaxation d.property.le)
    naturality := fun _ _ _ ↦ rfl }

/-- The limit in the functor category, across all stages at once. -/
def precisionLimit (D : J ⥤ PublicGame X C) (ε : ℝ) : IsLimit (precisionCone D ε) :=
  evaluationJointlyReflectsLimits _ (fun i ↦ (D.obj i).toleranceLimit ε)

variable [IsFilteredOrEmpty J] [HasColimitsOfShape J (Type (max u w))]

/-- The diagram of inverse limits is the diagram of profiles at ε. -/
def precisionIso (D : J ⥤ PublicGame X C) (ε : ℝ) :
    (D ⋙ equilibria ε) ≅ (regretDiagram D ε).flip ⋙ lim :=
  (precisionLimit D ε).conePointUniqueUpToIso (lim.isLimitCone _)

/-- The diagram of direct limits is the diagram of attained profiles. -/
def stageIso (ε : ℝ) : (regretDiagram D ε ⋙ colim) ≅ attainedDiagram c ε :=
  (colim.isColimitCoconeFlip _).coconePointUniqueUpToIso (stageColimit c ε)

/-- Colimit of the limits over tolerances. -/
def sourceIso (ε : ℝ) : (attainedCocone c ε).pt ≅ colimit ((regretDiagram D ε).flip ⋙ lim) :=
  (attainedColimit c ε).coconePointUniqueUpToIso (colimit.isColimit _) ≪≫
    colim.mapIso (precisionIso D ε)

namespace Approximable

variable {c} (h : Approximable c ε)

/-- Limit of the colimits over scales. -/
def targetIso : limit (regretDiagram D ε ⋙ colim) ≅ h.cone.pt :=
  lim.mapIso (stageIso c ε) ≪≫ (limit.isLimit _).conePointUniqueUpToIso h.isLimit

private theorem source_leg (i : J) :
    (attainedCocone c ε).ι.app i ≫ (sourceIso c ε).hom =
      (precisionIso D ε).hom.app i ≫ colimit.ι _ i := by
  unfold sourceIso
  rw [Iso.trans_hom, Functor.mapIso_hom,
    IsColimit.comp_coconePointUniqueUpToIso_hom_assoc]
  exact colimit.ι_map _ _

private theorem target_leg (d : Ioi ε) :
    h.targetIso.hom ≫ h.cone.π.app d =
      limit.π (regretDiagram D ε ⋙ colim) d ≫ (stageIso c ε).hom.app d := by
  unfold targetIso
  erw [Iso.trans_hom, Category.assoc, IsLimit.conePointUniqueUpToIso_hom_comp]
  exact limit.map_π _ _

omit [IsFilteredOrEmpty J] [HasColimitsOfShape J (Type (max u w))] in
private theorem source_component (D : J ⥤ PublicGame X C) (i : J) (d : Ioi ε) :
    (precisionIso D ε).hom.app i ≫ limit.π ((regretDiagram D ε).flip.obj i) d =
      ((D.obj i).toleranceCone ε).π.app d :=
  NatTrans.congr_app ((precisionLimit D ε).conePointUniqueUpToIso_hom_comp
    (lim.isLimitCone _) d) i

private theorem target_component (i : J) (d : Ioi ε) :
    colimit.ι ((regretDiagram D ε).obj d) i ≫ (stageIso c ε).hom.app d =
      (attainedCocone c d.val).ι.app i :=
  NatTrans.congr_app ((colim.isColimitCoconeFlip _).comp_coconePointUniqueUpToIso_hom
    (stageColimit c ε) i) d

/-- Under the computed identifications the *canonical* interchange
morphism includes the profiles already attainable at some stage. -/
theorem interchange :
    (sourceIso c ε).hom ≫ colimitLimToLimitColim (regretDiagram D ε) ≫ h.targetIso.hom =
      comparison c ε := by
  apply (attainedColimit c ε).hom_ext
  intro i
  apply h.isLimit.hom_ext
  intro d
  rw [← Category.assoc, source_leg]
  simp only [Category.assoc]
  erw [target_leg, ι_colimitToLimit_π_assoc, ← Category.assoc, source_component,
    target_component]
  rfl

include h

/-- Identification of two limiting profiles never causes failure.
A failure of interchange is exactly a failure of surjectivity. -/
theorem interchange_injective :
    Injective (colimitLimToLimitColim (regretDiagram D ε)) := by
  intro x y he
  obtain ⟨p, rfl⟩ := (sourceIso c ε).toEquiv.surjective x
  obtain ⟨q, rfl⟩ := (sourceIso c ε).toEquiv.surjective y
  apply congrArg
  apply comparison_injective c ε
  rw [← h.interchange]
  exact congrArg (fun z ↦ h.targetIso.hom z) he

/-- The two categorical questions have the same answer. -/
theorem interchange_iff (hc : IsColimit c) :
    IsIso (colimitLimToLimitColim (regretDiagram D ε)) ↔
      PreservesColimit D (equilibria ε) := by
  rw [preservesColimit_iff_isColimit_mapCocone hc,
    (attainedColimit c ε).nonempty_isColimit_iff_isIso_desc,
    comparison_eq, ← h.interchange]
  constructor
  · intro he
    exact IsIso.comp_isIso' (sourceIso c ε).isIso_hom
      (IsIso.comp_isIso' he h.targetIso.isIso_hom)
  intro he
  have ht : IsIso (colimitLimToLimitColim (regretDiagram D ε) ≫ h.targetIso.hom) :=
    @IsIso.of_isIso_fac_left _ _ _ _ _ (sourceIso c ε).hom _ _ _ he rfl
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ h.targetIso.hom _ _ _ ht rfl

end Approximable

end PublicGame

end MathEconLib.VanishingSignals
