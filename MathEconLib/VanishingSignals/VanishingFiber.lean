/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.ObservationComparison
public import MathEconLib.VanishingSignals.UsedSignals
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The vanished interval as a fiber and a quotient

Include the used signals into the entire sender action sets.
The naturality square of the two comparison maps is both a
pullback and a pushout. The contravariant functor of continuous
plans turns this last statement into a pullback of plans.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

universe u v w

namespace MathEconLib.VanishingSignals.FullInterval

open unitInterval Ramp splitSpace

/-- Horizontal arrow induced on the topological colimits. -/
def usedLabels : TopCat.of I ⟶ TopCat.of K :=
  ShrinkingInterval.system.topColimit.map system.topCocone
    (Functor.whiskerRight inclusion (forget₂ MetCat TopCat))

/-- Horizontal arrow induced on the metric colimits, viewed in Top. -/
def usedPoint : TopCat.of Unit ⟶ TopCat.of I :=
  (forget₂ MetCat TopCat).map
    (ShrinkingInterval.projection.metricColimit.map projection.metricCocone inclusion)

/-- Comparison on the diagram of signals in use. -/
def collapseUsed : TopCat.of I ⟶ TopCat.of Unit :=
  Observation.comparison ShrinkingInterval.system.topColimit
    ShrinkingInterval.projection.metricCocone

/-- Comparison on the diagram of all possible signals. -/
def collapseAll : TopCat.of K ⟶ TopCat.of I :=
  Observation.comparison system.topColimit projection.metricCocone

theorem usedLabels_apply (r : I) : usedLabels r = fiber (0 : I) (1 : I) r :=
  congrFun top_inclusion r

theorem usedPoint_apply (u : Unit) : usedPoint u = 0 := metric_inclusion

theorem collapseAll_apply (z : K) : collapseAll z = z.val.1 := projection.comparison z

theorem used_square : usedLabels ≫ collapseAll = collapseUsed ≫ usedPoint :=
  Observation.naturality ShrinkingInterval.system.topColimit
    ShrinkingInterval.projection.metricColimit system.topColimit projection.metricCocone inclusion

/-- The response on the two arms, including the unused deviations. -/
def readRank : TopCat.of K ⟶ TopCat.of I :=
  TopCat.ofHom ⟨fun z ↦ z.val.2, continuous_subtype_val.snd⟩

private def horizontal : TopCat.of I ⟶ TopCat.of K :=
  TopCat.ofHom ⟨base 0 1, (continuous_id.prodMk continuous_const).subtype_mk _⟩

theorem read_inclusion : usedLabels ≫ readRank = 𝟙 (TopCat.of I) := by
  refine ConcreteCategory.hom_ext _ _ fun r ↦ ?_
  exact congrArg (fun z : K ↦ z.val.2) (usedLabels_apply r)

private theorem horizontal_section : horizontal ≫ collapseAll = 𝟙 (TopCat.of I) :=
  ConcreteCategory.hom_ext _ _ fun x ↦ collapseAll_apply (base 0 1 x)

/-- The entire topological colimit of the used signals is the fiber
of the full comparison over the metric colimit of those signals. -/
theorem used_pullback : IsPullback usedLabels collapseUsed collapseAll usedPoint := by
  refine ⟨⟨used_square⟩, ⟨PullbackCone.IsLimit.mk used_square (fun c ↦ c.fst ≫ readRank)
    ?_ ?_ ?_⟩⟩
  · intro c
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    let z : K := c.fst x
    have hz : collapseAll z = usedPoint (c.snd x) := ConcreteCategory.congr_hom c.condition x
    rw [collapseAll_apply, usedPoint_apply] at hz
    change usedLabels z.val.2 = z
    rw [usedLabels_apply]
    exact Subtype.ext (Prod.ext hz.symm rfl)
  · exact fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subsingleton.elim _ _
  intro c f hf _
  rw [← hf, Category.assoc, read_inclusion, Category.comp_id]

private theorem along_labels (c : PushoutCocone usedLabels collapseUsed) (r : I) (u : Unit) :
    c.inl (fiber (0 : I) (1 : I) r) = c.inr u := by
  have h := ConcreteCategory.congr_hom c.condition r
  simp only [ConcreteCategory.comp_apply] at h
  rw [usedLabels_apply, Subsingleton.elim (collapseUsed r) u] at h
  exact h

/-- Collapsing this one interval accounts for the full comparison,
including every unused action. -/
theorem used_pushout : IsPushout usedLabels collapseUsed collapseAll usedPoint := by
  refine ⟨⟨used_square⟩, ⟨PushoutCocone.IsColimit.mk used_square (fun c ↦ horizontal ≫ c.inl)
    ?_ ?_ ?_⟩⟩
  · intro c
    have he (r : I) := along_labels c r ()
    refine ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    change c.inl (base 0 1 (collapseAll z)) = c.inl z
    rw [collapseAll_apply]
    rcases casesOnArm 0 1 z with ⟨r, rfl⟩ | ⟨x, rfl⟩
    · exact (he 1).trans (he r).symm
    rfl
  · intro c
    refine ConcreteCategory.hom_ext _ _ fun u ↦ ?_
    change c.inl (base 0 1 (usedPoint u)) = c.inr u
    rw [usedPoint_apply]
    exact along_labels c 1 u
  intro c f hf _
  rw [← hf, ← Category.assoc, horizontal_section, Category.id_comp]

/-- A continuous physical response amounts to a response on all
labels and one action at zero agreeing on the interval in use. -/
theorem response_pullback (A : TopCat) :
    IsPullback ((yoneda.obj A).map usedPoint.op) ((yoneda.obj A).map collapseAll.op)
      ((yoneda.obj A).map collapseUsed.op) ((yoneda.obj A).map usedLabels.op) :=
  used_pushout.op.map (yoneda.obj A)

/-- Descent requires just one common response on the used interval.
The pushout supplies the extension to all physical deviations. -/
theorem descends_iff {A : TopCat} (s : TopCat.of K ⟶ A) :
    (∃! g : TopCat.of I ⟶ A, collapseAll ≫ g = s) ↔
      ∃ r : TopCat.of Unit ⟶ A, usedLabels ≫ s = collapseUsed ≫ r := by
  constructor
  · rintro ⟨g, rfl, _⟩
    exact ⟨usedPoint ≫ g, by rw [← Category.assoc, used_square, Category.assoc]⟩
  rintro ⟨r, hr⟩
  refine ⟨used_pushout.desc s r hr, used_pushout.inl_desc s r hr, fun g hg ↦ ?_⟩
  have h := congrArg (horizontal ≫ ·) (hg.trans (used_pushout.inl_desc s r hr).symm)
  rwa [← Category.assoc, ← Category.assoc, horizontal_section, Category.id_comp,
    Category.id_comp] at h

/-- The decoder cannot be implemented by a continuous physical plan. -/
theorem rank_does_not_descend (g : TopCat.of I ⟶ TopCat.of I) : collapseAll ≫ g ≠ readRank := by
  intro hg
  have h : collapseUsed ≫ usedPoint ≫ g = 𝟙 (TopCat.of I) := by
    rw [← Category.assoc, ← used_square, Category.assoc, hg, read_inclusion]
  have he := congrArg (fun u : Unit ↦ (usedPoint ≫ g) u)
    (Subsingleton.elim (collapseUsed 0) (collapseUsed 1))
  change (collapseUsed ≫ usedPoint ≫ g) (0 : I) = (collapseUsed ≫ usedPoint ≫ g) (1 : I) at he
  rw [h] at he
  exact zero_ne_one (α := I) he

end MathEconLib.VanishingSignals.FullInterval
