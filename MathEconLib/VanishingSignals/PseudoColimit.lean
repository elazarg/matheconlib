/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.LimitingDistance

/-!
# The pseudometric colimit of rescaled signals

It keeps the labels as distinct points. Its arrows read the same labels
as the topological cocone, now with the infimal distance.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v

namespace Rescaling

variable {J : Type v} [Preorder J] [Nonempty J] [IsDirectedOrder J]
    {K X : Type u} [TopologicalSpace K] [MetricSpace X] {S : Rescaling J K} {q : K → X}

variable (S)

lemma pseudo_bound (i : J) (a b : S.pseudo) :
    dist a b ≤ dist (S.code i a) (S.code i b) :=
  ciInf_le (Collapse.lower S.distances a b) i

/-- The cocone obtained by using the same decoders with values in the
pseudometric limit. -/
def pseudoCocone : Cocone (S.diagram ⋙ forget₂ MetCat PMetCat) where
  pt := S.pseudo
  ι := {
    app i := (⟨(S.code i).symm, fun a b ↦ by
      simpa only [Homeomorph.apply_symm_apply] using!
        S.pseudo_bound i ((S.code i).symm a) ((S.code i).symm b)⟩ :
          NonexpandingMap (S.stage i) S.pseudo)
    naturality := by
      intro i j f
      refine ConcreteCategory.hom_ext (X := PMetCat.of (S.stage i)) (Y := S.pseudo) _ _ ?_
      exact S.decode_rescale i j }

variable {S} (c : Cocone (S.diagram ⋙ forget₂ MetCat PMetCat))

/-- Read a pseudometric cocone as a family of maps on signals. -/
def readPseudo (i : J) (x : S.stage i) : c.pt := c.ι.app i x

omit [Nonempty J] [IsDirectedOrder J] in
lemma readPseudo_compatible : S.Compatible (readPseudo c) := by
  intro i j hij x
  exact ConcreteCategory.congr_hom (c.w (homOfLE hij)) x

/-- Factor a cocone through the labels with their limiting pseudometric. -/
def pseudoDesc (i : J) : S.pseudo ⟶ c.pt :=
  (⟨fun a ↦ readPseudo c i (S.code i a), fun a b ↦ by
    change _ ≤ ⨅ j, Collapse.gap (S.distances j) a b
    apply le_ciInf
    intro j
    rw [(readPseudo_compatible c).same i j a, (readPseudo_compatible c).same i j b]
    exact (ConcreteCategory.hom (c.ι.app j)).dist_le (S.code j a) (S.code j b)⟩ :
      NonexpandingMap S.pseudo c.pt)

lemma pseudoDesc_fac (i j : J) :
    S.pseudoCocone.ι.app j ≫ pseudoDesc c i = c.ι.app j := by
  refine ConcreteCategory.hom_ext (X := PMetCat.of (S.stage j)) (Y := c.pt) _ _ ?_
  intro x
  exact ((readPseudo_compatible c).same i j ((S.code j).symm x)).trans
    (congrArg (readPseudo c j) ((S.code j).apply_symm_apply x))

/-- The PMet colimit has all the original labels, even when the infimal
pseudometric no longer separates them. -/
def pseudoColimit (S : Rescaling J K) : IsColimit S.pseudoCocone := by
  let i := Classical.arbitrary J
  refine ⟨fun s ↦ pseudoDesc s i, fun s j ↦ pseudoDesc_fac s i j, ?_⟩
  intro s g hg
  refine ConcreteCategory.hom_ext (X := S.pseudo) (Y := s.pt) _ _ ?_
  intro a
  have he : g ((S.code i).symm (S.code i a)) = readPseudo s i (S.code i a) :=
    ConcreteCategory.congr_hom (hg i) (S.code i a)
  exact (congrArg (fun z : K ↦ g z) ((S.code i).symm_apply_apply a)).symm.trans he

end Rescaling

end MathEconLib.VanishingSignals
