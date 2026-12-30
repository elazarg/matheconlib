/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.SequentialLimits
public import MathEconLib.VanishingSignals.SequentialPreservation

/-!
# When can the physical colimit compute equilibrium limits?

For compatible profiles with vanishing regret, the metric colimit
suffices for every game precisely when the forgetful functor preserves
the observation colimit. A single matching game detects this property,
even with exact play required at every scale.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v

open MeasureTheory

namespace Rescaling

open scoped MathEconLib.VanishingSignals.Dynamic
open MathEconLib.GameTheory PublicModel

set_option synthInstance.maxSize 1024

open scoped StageBorel

variable {J : Type v} [Preorder J] {K X : Type u} [MetricSpace K] [MeasurableSpace K]
    [BorelSpace K] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {S : Rescaling J K} {q : K → X}

variable [Nonempty J] [IsDirectedOrder J] [CompactSpace K] [CompactSpace X]

namespace Realization

variable (R : S.Realization q)

variable {N : Type*} {A : N → Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)]
    (u : C(Followers.Actions X A, ℝ)) (v : N → C(Followers.Actions X A, ℝ))

/-- Preservation implies that limits of compatible profiles are exactly
the sequential equilibrium laws using only physical observations. -/
theorem physical_limits (hp : PreservesColimit S.diagram (forget₂ MetCat TopCat)) :
    R.sequentialLimits u v = {ν | Followers.SequentialLaw u v id ν 0} := by
  rw [R.sequential_limits_eq]
  exact Set.ext fun ν ↦ R.projection.sequential_laws hp u v ν 0

open Matching IntervalPlay

/-- The original question as an equivalence, for the continuous matching
game over arbitrary compact metric labels and physical states. The
left side is entirely categorical. The right side compares weak limits
of exact equilibrium outcomes and equilibria of the physical game. -/
theorem preserves_iff_exact_matching :
    PreservesColimit S.diagram (forget₂ MetCat TopCat) ↔
    R.exactSequentialLimits (overPayoff X false) (overPayoff X) =
      {ν | Followers.SequentialLaw (overPayoff X false) (overPayoff X) id ν 0} := by
  rw [R.projection.preserves_iff_sequential,
    R.exact_sequential_limits_eq _ _ (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)]
  exact ⟨fun h ↦ Set.ext h, fun h ↦ Set.ext_iff.mp h⟩

/-- Testing any number of continuous public games gives the same
criterion. The tolerance may now tend to zero along the diagram. -/
theorem preserves_iff_all_games :
    PreservesColimit S.diagram (forget₂ MetCat TopCat) ↔
    ∀ {I : Type} {D : I → Type} [Fintype I] [DecidableEq I] [Nonempty I]
      [∀ i, MetricSpace (D i)] [∀ i, CompactSpace (D i)]
      [∀ i, MeasurableSpace (D i)] [∀ i, BorelSpace (D i)]
      (g : C(Followers.Actions X D, ℝ)) (w : I → C(Followers.Actions X D, ℝ)),
      R.sequentialLimits g w = {ν | Followers.SequentialLaw g w id ν 0} := by
  constructor
  · intro hp I D _ _ _ _ _ _ _ g w
    exact R.physical_limits g w hp
  intro h
  have he := h (overPayoff X false) (overPayoff X)
  rw [R.sequential_limits_eq] at he
  exact R.projection.preserves_iff_sequential.mpr (Set.ext_iff.mp he)

end Realization

end Rescaling

end MathEconLib.VanishingSignals
