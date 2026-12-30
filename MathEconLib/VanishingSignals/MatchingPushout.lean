/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.VanishingFiber
public import MathEconLib.VanishingSignals.SequentialPreservation

/-!
# The pushout as a test of equilibrium outcomes

Match at an arbitrary continuous response on the full observation
colimit. Allow the physical players to replace it separately for
every lottery. This works exactly when one continuous physical plan
can replace it for all lotteries, as decided by the pushout.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

universe u v w

namespace MathEconLib.VanishingSignals.FullInterval

open MeasureTheory unitInterval Ramp splitSpace Matching IntervalPlay
open scoped MathEconLib.VanishingSignals.Dynamic

set_option synthInstance.maxSize 1024

local instance : CompactSpace K := isCompact_iff_compactSpace.mp Ramp.compact

/-- Draw a label, report the physical coordinate and match at its
prescribed response. The law contains no strategy marks. -/
def matchingLaw (s : C(K, I)) (ρ : ProbabilityMeasure K) :
    ProbabilityMeasure (Followers.Actions I Action) :=
  ρ.map (fun z ↦ (z.val.1, fun _ : Bool ↦ s z))

theorem matching_sequential (s : C(K, I)) (ρ : ProbabilityMeasure K) :
    Followers.SequentialLaw (overPayoff I false) (overPayoff I)
      (physical (0 : I) (1 : I)) (matchingLaw s ρ) 0 := by
  exact ⟨_, (Followers.sequential_iff _ _ (measurable_physical _ _)).mpr
    (ranked_equilibrium (measurable_physical _ _) s.continuous.measurable ρ),
    realized_ranked (measurable_physical _ _) s.continuous.measurable ρ⟩

/-- A single response at the used physical point must agree with
the restriction of the plan to the used observation colimit. -/
theorem pushout_test (s : C(K, I)) :
    (∀ ρ, Followers.SequentialLaw (overPayoff I false) (overPayoff I)
      id (matchingLaw s ρ) 0) ↔
      ∃ r : TopCat.of Unit ⟶ TopCat.of I, usedLabels ≫ TopCat.ofHom s = collapseUsed ≫ r := by
  have h (ρ : ProbabilityMeasure K) :
      matchingLaw s ρ = Followers.realized (ranked (physical (0 : I) (1 : I)) s ρ) :=
    (realized_ranked (measurable_physical _ _) s.continuous.measurable ρ).symm
  simp_rw [h, Followers.sequential_law_iff]
  rw [projection.ranked_iff s.continuous.measurable]
  constructor
  · intro he
    refine ⟨TopCat.ofHom ⟨fun _ ↦ s (usedLabels 1), continuous_const⟩, ?_⟩
    refine ConcreteCategory.hom_ext _ _ fun r ↦ ?_
    apply he (usedLabels r) (usedLabels 1)
    rw [usedLabels_apply, usedLabels_apply]
    rfl
  intro hr
  obtain ⟨g, hg, _⟩ := (descends_iff _).mpr hr
  intro a b hab
  have e (z : K) : g z.val.1 = s z := by
    have hz := ConcreteCategory.congr_hom hg z
    rw [ConcreteCategory.comp_apply, collapseAll_apply] at hz
    exact hz
  exact (e a).symm.trans ((congrArg g hab).trans (e b))

/-- The same strategy can serve all lotteries whenever each lottery
admits some physical sequential equilibrium with the correct outcome. -/
theorem physical_plan_iff (s : C(K, I)) :
    (∀ ρ, Followers.SequentialLaw (overPayoff I false) (overPayoff I)
      id (matchingLaw s ρ) 0) ↔
      ∃! g : TopCat.of I ⟶ TopCat.of I, collapseAll ≫ g = TopCat.ofHom s :=
  (pushout_test s).trans (descends_iff _).symm

end MathEconLib.VanishingSignals.FullInterval
