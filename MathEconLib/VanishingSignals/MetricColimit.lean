/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.PseudoColimit

/-!
# The metric colimit is the space of physical observations

The projection from the topological colimit is the comparison map for the
forgetful functor. A pair of distinct labels with the same physical limit
therefore obstructs preservation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v

namespace Rescaling

variable {J : Type v} [Preorder J] [Nonempty J] [IsDirectedOrder J]
    {K X : Type u} [TopologicalSpace K] [MetricSpace X] {S : Rescaling J K} {q : K → X}

namespace Projection

variable (h : S.Projection q)

/-- Project the decoded signals to their limiting physical states. -/
def metricCocone (h : S.Projection q) : Cocone S.diagram where
  pt := MetCat.of X
  ι := {
    app i := (⟨q ∘ (S.code i).symm, fun x y ↦ by
      simpa only [comp_apply, Homeomorph.apply_symm_apply] using
        h.bound i ((S.code i).symm x) ((S.code i).symm y)⟩ :
        NonexpandingMap (S.stage i) X)
    naturality := by
      intro i j f
      refine ConcreteCategory.hom_ext (X := S.stage i) (Y := MetCat.of X) _ _ ?_
      exact fun x ↦ congrArg q (S.decode_rescale i j x) }

/-- Evaluation on a scaled signal is exactly the physical projection. -/
lemma metric_leg (i : J) (a : K) : h.metricCocone.ι.app i (S.code i a) = q a :=
  congrArg q ((S.code i).symm_apply_apply a)

/-- The metric colimit property, for precisely the diagram used in Top. -/
def metricColimit (h : S.Projection q) : IsColimit h.metricCocone := by
  let i := Classical.arbitrary J
  let f (c : Cocone S.diagram) (j : J) (x : S.stage j) : c.pt := c.ι.app j x
  have hc (c : Cocone S.diagram) : S.Compatible (f c) :=
    fun j k hjk x ↦ ConcreteCategory.congr_hom (c.w (homOfLE hjk)) x
  let g (c : Cocone S.diagram) (a : K) := f c i (S.code i a)
  have hd (c : Cocone S.diagram) (a b : K) : dist (g c a) (g c b) ≤ dist (q a) (q b) :=
    h.compatible_bound (hc c) (fun j ↦ (ConcreteCategory.hom (c.ι.app j)).dist_le) i a b
  let r : X → K := surjInv h.onto
  have hr : RightInverse r q := rightInverse_surjInv h.onto
  let desc (c : Cocone S.diagram) : NonexpandingMap X c.pt :=
    ⟨g c ∘ r, fun x y ↦ (hd c (r x) (r y)).trans (by rw [hr x, hr y])⟩
  have e (c : Cocone S.diagram) (a : K) : desc c (q a) = g c a := by
    exact dist_eq_zero.mp (le_antisymm ((hd c (r (q a)) a).trans
      (by rw [hr (q a), dist_self])) dist_nonneg)
  refine ⟨desc, ?_, ?_⟩
  · intro c j
    refine ConcreteCategory.hom_ext (X := S.stage j) (Y := c.pt) _ _ ?_
    intro x
    exact (e c ((S.code j).symm x)).trans (((hc c).same i j ((S.code j).symm x)).trans
      (congrArg (f c j) ((S.code j).apply_symm_apply x)))
  · intro c m hm
    refine ConcreteCategory.hom_ext (X := MetCat.of X) (Y := c.pt) _ _ ?_
    intro x
    obtain ⟨a, rfl⟩ := h.onto x
    refine Eq.trans ?_ (e c a).symm
    exact (congrArg (fun z : X ↦ m z) (h.metric_leg i a)).symm.trans
      (ConcreteCategory.congr_hom (hm i) (S.code i a))

/-- The comparison from the Top colimit to the underlying space of
the Met colimit is literally the physical projection. -/
theorem comparison (a : K) :
    S.topColimit.desc ((forget₂ MetCat TopCat).mapCocone h.metricCocone) a = q a := by
  let i := Classical.arbitrary J
  let c := (forget₂ MetCat TopCat).mapCocone h.metricCocone
  exact (congrArg (fun z : K ↦ S.topColimit.desc c z)
    ((S.code i).symm_apply_apply a)).symm.trans
      ((ConcreteCategory.congr_hom (S.topColimit.fac c i) (S.code i a)).trans (h.metric_leg i a))

include h in
/-- The forgetful functor to Top fails to preserve this diagram's
colimit as soon as the physical limit merges two labels. -/
theorem not_preserved (hn : ¬ Injective q) :
    ¬ PreservesColimit S.diagram (forget₂ MetCat TopCat) := by
  intro hp
  have hc := isColimitOfPreserves (forget₂ MetCat TopCat) h.metricColimit
  let d := hc.desc S.topCocone
  have he (a : K) : d (q a) = a := by
    let i := Classical.arbitrary J
    exact (congrArg (fun z : X ↦ d z) (h.metric_leg i a)).symm.trans
      ((ConcreteCategory.congr_hom (hc.fac S.topCocone i) (S.code i a)).trans
        ((S.code i).symm_apply_apply a))
  exact hn fun a b e ↦ (he a).symm.trans ((congrArg (fun z : X ↦ d z) e).trans (he b))

end Projection

end Rescaling

end MathEconLib.VanishingSignals
