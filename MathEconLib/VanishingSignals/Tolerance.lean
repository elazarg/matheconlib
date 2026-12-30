/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.ProfileColimit
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Equilibrium as the inverse limit over regret tolerances

For any bound ε, taking the limit over all looser bounds recovers the
profiles at ε. If each apex equilibrium can be attained at every looser
bound, the same limit recovers it from the filtered colimits at those
bounds. The stage may depend on the desired precision.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter MeasureTheory

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v w

namespace PublicGame

variable {X : Type u} {C : Type w} [MetricSpace X] [MetricSpace C]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C] [BorelSpace C]
    [CompactSpace X] [CompactSpace C]

variable {J : Type v} [Category* J] {D : J ⥤ PublicGame X C} (c : Cocone D)
    {ε δ : ℝ}

variable (A : PublicGame X C)

/-- The inverse system as the tolerance decreases to ε. -/
def tolerances (ε : ℝ) : Ioi ε ⥤ Type (max u w) where
  obj d := A.Profile d.val
  map f := ↾(fun p ↦ p.relax (leOfHom f))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- One fixed profile viewed at every looser tolerance. -/
def toleranceCone (ε : ℝ) : Cone (A.tolerances ε) where
  pt := A.Profile ε
  π := { app d := ↾(fun p ↦ p.relax d.property.le), naturality := fun _ _ _ ↦ rfl }

variable {A}

theorem Profile.relax_injective (h : ε ≤ δ) :
    Injective (fun p : A.Profile ε ↦ p.relax h) := by
  intro p q e
  exact Profile.ext (congrArg (fun r : A.Profile δ ↦ r.lottery) e)
    (congrArg (fun r : A.Profile δ ↦ r.plan) e)

variable (A)

/-- Closed incentive inequalities give a genuine limit of sets. -/
def toleranceLimit (ε : ℝ) : IsLimit (A.toleranceCone ε) := by
  apply Nonempty.some
  rw [Types.isLimit_iff]
  intro s hs
  let b : Ioi ε := ⟨ε + 1, lt_add_one _⟩
  have same (d : Ioi ε) :
      (s b).lottery = (s d).lottery ∧ (s b).plan = (s d).plan := by
    have step {i j : Ioi ε} (h : i ≤ j) :
        (s i).lottery = (s j).lottery ∧ (s i).plan = (s j).plan :=
      ⟨congrArg Profile.lottery (hs (homOfLE h)), congrArg Profile.plan (hs (homOfLE h))⟩
    rcases le_total b d with h | h
    · exact step h
    exact ⟨(step h).1.symm, (step h).2.symm⟩
  have he : A.model.Plays A.action (s b).lottery (s b).plan ε := by
    refine ⟨(s b).plays.1, (s b).plays.2.1, fun y ↦ le_of_forall_pos_le_add fun t ht ↦ ?_⟩
    let d : Ioi ε := ⟨ε + t, lt_add_of_pos_right _ ht⟩
    rw [(same d).1, (same d).2]
    exact (s d).plays.2.2 y
  refine ⟨⟨_, _, he⟩, fun d ↦ Profile.ext (same d).1 (same d).2, fun q hq ↦ ?_⟩
  exact Profile.relax_injective b.property.le (hq b)

/-- The two parameters are precision and stage. -/
def regretDiagram (D : J ⥤ PublicGame X C) (ε : ℝ) : Ioi ε ⥤ J ⥤ Type (max u w) where
  obj d := D ⋙ equilibria d.val
  map f := Functor.whiskerLeft D (relaxation (leOfHom f))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Compute the colimit across stages pointwise in the tolerance. -/
def attainedDiagram (ε : ℝ) : Ioi ε ⥤ Type (max u w) where
  obj d := (attainedCocone c d.val).pt
  map f := ↾(fun p ↦ ⟨p.val.relax (leOfHom f), p.property.relax _⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The full diagram of attained profiles, as a cocone across stages. -/
def stageCocone (ε : ℝ) : Cocone (regretDiagram D ε).flip where
  pt := attainedDiagram c ε
  ι := {
    app i := { app d := (attainedCocone c d.val).ι.app i, naturality := fun _ _ _ ↦ rfl }
    naturality := by
      intro i j f
      apply NatTrans.ext
      funext d
      exact (attainedCocone c d.val).w f }

/-- Colimit of the diagrams of profiles, retaining all regret thresholds. -/
def stageColimit [IsFilteredOrEmpty J] (ε : ℝ) : IsColimit (stageCocone c ε) :=
  evaluationJointlyReflectsColimits _ (fun d ↦ attainedColimit c d.val)

/-- Each apex profile at ε can be attained at every looser bound.
The profile must agree exactly, the bound need only hold approximately. -/
def Approximable (ε : ℝ) :=
  ∀ (p : c.pt.Profile ε) (d : Ioi ε), Attained c (p.relax d.property.le)

namespace Approximable

variable {c} (h : Approximable c ε)

/-- Relaxing an apex equilibrium gives a family of elements of the
stage colimits at positive slack. -/
def cone : Cone (attainedDiagram c ε) where
  pt := c.pt.Profile ε
  π := {
    app d := ↾(fun p ↦ ⟨p.relax d.property.le, h p d⟩)
    naturality := fun _ _ _ ↦ rfl }

/-- Take the filtered colimit over stages first, then take the inverse
limit over all tolerances strictly greater than ε. -/
def isLimit : IsLimit h.cone := by
  apply Nonempty.some
  rw [Types.isLimit_iff]
  intro s hs
  have hs' : (fun d ↦ (s d).val) ∈ (c.pt.tolerances ε).sections :=
    fun {i j} f ↦ congrArg (fun q : (attainedDiagram c ε).obj j ↦ q.val) (hs f)
  obtain ⟨p, hp, hu⟩ := (Types.isLimit_iff (c.pt.toleranceCone ε)).mp
    ⟨c.pt.toleranceLimit ε⟩ _ hs'
  refine ⟨p, fun d ↦ Subtype.ext (hp d), fun q hq ↦ hu q fun d ↦ ?_⟩
  exact congrArg (fun z : (attainedDiagram c ε).obj d ↦ z.val) (hq d)

end Approximable

end PublicGame

end MathEconLib.VanishingSignals
