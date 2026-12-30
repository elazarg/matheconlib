/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.BorelComparison

/-!
# Finite observations separate the Top and Borel tests

Use the diagram of all finite subsets of a metric space.
The topological colimit is discrete. The metric colimit is the
original space. For an infinite countable compact space these agree
as measurable spaces but differ as topological spaces.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

universe u

namespace MathEconLib.VanishingSignals.FiniteSignals

open IntervalPlay Matching
open scoped Rescaling.StageBorel MathEconLib.VanishingSignals.Dynamic

variable (X : Type u) [MetricSpace X]

/-- Finite sets of signals with their original distances. -/
def diagram : Finset X ⥤ MetCat where
  obj s := MetCat.of s
  map {s t} f := (⟨fun a ↦ ⟨a.val, (leOfHom f) a.property⟩,
    fun _ _ ↦ le_rfl⟩ : NonexpandingMap s t)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Every finite stage includes continuously into the discrete copy. -/
def topCocone : Cocone (diagram X ⋙ forget₂ MetCat TopCat) where
  pt := TopCat.discrete.obj X
  ι := {
    app s := TopCat.ofHom (X := ↥s) (Y := TopCat.discrete.obj X)
      ⟨Subtype.val, continuous_of_discreteTopology⟩
    naturality := fun _ _ _ ↦ rfl }

/-- The actual isometric inclusions into the original space. -/
def metricCocone : Cocone (diagram X) where
  pt := MetCat.of X
  ι := {
    app s := (⟨Subtype.val, fun _ _ ↦ le_rfl⟩ : NonexpandingMap s X)
    naturality := fun _ _ _ ↦ rfl }

variable {X}

/-- The canonical representative of a signal on its singleton. -/
def point (x : X) : ↥({x} : Finset X) := ⟨x, Finset.mem_singleton.mpr rfl⟩

/-- Evaluate a topological cocone on the singleton. -/
def topValue (c : Cocone (diagram X ⋙ forget₂ MetCat TopCat)) (x : X) : c.pt :=
  c.ι.app {x} (point x)

/-- Every function out of this set is continuous on every finite stage. -/
def topColimit (X : Type u) [MetricSpace X] : IsColimit (topCocone X) where
  desc c := TopCat.ofHom (X := TopCat.discrete.obj X)
    ⟨topValue c, continuous_of_discreteTopology⟩
  fac c s := by
    refine ConcreteCategory.hom_ext _ _ fun a ↦ ?_
    let x : ↥s := a
    let f : ({x.val} : Finset X) ⟶ s := homOfLE (Finset.singleton_subset_iff.mpr x.property)
    exact (ConcreteCategory.congr_hom (c.w f) (point x.val)).symm
  uniq c g hg := by
    refine ConcreteCategory.hom_ext _ _ fun a ↦ ?_
    let x : X := a
    exact ConcreteCategory.congr_hom (hg {x}) (point x)

/-- Evaluate a metric cocone on the singleton. -/
def metricValue (c : Cocone (diagram X)) (x : X) : c.pt := c.ι.app {x} (point x)

theorem metricValue_eq (c : Cocone (diagram X)) (s : Finset X) (a : ↥s) :
    metricValue c a.val = c.ι.app s a := by
  let f : ({a.val} : Finset X) ⟶ s := homOfLE (Finset.singleton_subset_iff.mpr a.property)
  exact (ConcreteCategory.congr_hom (c.w f) (point a.val)).symm

theorem metricValue_dist_le (c : Cocone (diagram X)) (x y : X) :
    dist (metricValue c x) (metricValue c y) ≤ dist x y := by
  classical
  let s : Finset X := {x, y}
  let a : ↥s := ⟨x, by simp [s]⟩
  let b : ↥s := ⟨y, by simp [s]⟩
  change dist (metricValue c a.val) (metricValue c b.val) ≤ _
  rw [metricValue_eq, metricValue_eq]
  exact (ConcreteCategory.hom (c.ι.app s)).dist_le a b

/-- Nonexpansiveness is detected on two-element subsets. -/
def metricColimit (X : Type u) [MetricSpace X] : IsColimit (metricCocone X) where
  desc c := (⟨metricValue c, metricValue_dist_le c⟩ : NonexpandingMap X c.pt)
  fac c s := ConcreteCategory.hom_ext _ _ (metricValue_eq c s)
  uniq c g hg := by
    refine ConcreteCategory.hom_ext _ _ fun a ↦ ?_
    let x : X := a
    exact ConcreteCategory.congr_hom (hg {x}) (point x)

/-- Both colimits have exactly the same points. -/
theorem physical_eq (x : X) :
    Observation.physical (topColimit X) (metricCocone X) x = x :=
  Observation.physical_leg (topColimit X) (m := metricCocone X) {x} (point x)

theorem physical_injective (X : Type u) [MetricSpace X] :
    Injective (Observation.physical (topColimit X) (metricCocone X)) :=
  fun a b h ↦ (physical_eq (X := X) a).symm.trans (h.trans (physical_eq (X := X) b))

theorem not_top (X : Type u) [MetricSpace X] [Infinite X] [CompactSpace X] :
    ¬ PreservesColimit (diagram X) (forget₂ MetCat TopCat) := by
  intro h
  let c := isColimitOfPreserves (forget₂ MetCat TopCat) (metricColimit X)
  let e : X ≃ₜ TopCat.discrete.obj X :=
    TopCat.homeoOfIso (c.coconePointUniqueUpToIso (topColimit X))
  have : CompactSpace (TopCat.discrete.obj X) := e.compactSpace
  exact (Infinite.not_finite (α := X)) (finite_of_compact_of_discrete (X := TopCat.discrete.obj X))

theorem preserves_meas (X : Type u) [MetricSpace X] [Countable X] :
    PreservesColimit (diagram X) (forget₂ MetCat TopCat ⋙ Borel) := by
  have : ∀ i, CompactSpace ((diagram X).obj i) := fun i ↦ inferInstanceAs (CompactSpace (↥i))
  have : T2Space (topCocone X).pt := inferInstanceAs (T2Space (TopCat.discrete.obj X))
  exact (Observation.preserves_meas_iff (topColimit X) (metricColimit X)).mpr
    (physical_injective X)

theorem no_vanishing_pair (X : Type u) [MetricSpace X] :
    ¬ Observation.VanishingPair (diagram X) := by
  classical
  intro h
  obtain ⟨s, i, a, b, ha, hb, he, hn⟩ := h.collision (topColimit X) (metricColimit X)
  exact hn he

/-- Loss of topology without loss of any sequential equilibrium
law in the matching game. -/
theorem separation (X : Type u) [MetricSpace X] [Countable X] [Infinite X] [CompactSpace X] :
    letI := borel (topCocone X).pt
    ¬ PreservesColimit (diagram X) (forget₂ MetCat TopCat) ∧
    PreservesColimit (diagram X) (forget₂ MetCat TopCat ⋙ Borel) ∧
    ¬ Observation.VanishingPair (diagram X) ∧
    ∀ ν, Followers.SequentialLaw (overPayoff (metricCocone X).pt false)
      (overPayoff (metricCocone X).pt)
      (Observation.physical (topColimit X) (metricCocone X)) ν 0 ↔
      Followers.SequentialLaw (overPayoff (metricCocone X).pt false)
        (overPayoff (metricCocone X).pt) id ν 0 := by
  let := borel (topCocone X).pt
  have : BorelSpace (topCocone X).pt := ⟨rfl⟩
  have : ∀ i, CompactSpace ((diagram X).obj i) := fun i ↦ inferInstanceAs (CompactSpace (↥i))
  have : T2Space (topCocone X).pt := inferInstanceAs (T2Space (TopCat.discrete.obj X))
  have : CompactSpace (metricCocone X).pt := inferInstanceAs (CompactSpace X)
  exact ⟨not_top X, preserves_meas X, no_vanishing_pair X,
    (Observation.preserves_meas_iff_sequential (topColimit X) (metricColimit X)).mp
      (preserves_meas X)⟩

end MathEconLib.VanishingSignals.FiniteSignals
