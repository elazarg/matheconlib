/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.PreservationTest
public import MathEconLib.VanishingSignals.PublicSequential

/-!
# A sequential equilibrium criterion for preservation of the colimit

The action spaces at the two apices are related by the canonical map
from observable labels to physical states. Utilities are evaluated at
the physical state. One continuous game detects exactly when all public
sender games have unchanged sequential equilibrium outcome laws.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v

open MeasureTheory unitInterval IntervalPlay Matching
open scoped MathEconLib.VanishingSignals.Dynamic

set_option synthInstance.maxSize 512

namespace Rescaling.Projection

variable {J : Type v} [Preorder J] [Nonempty J] [IsDirectedOrder J]
    {K X : Type u} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {S : Rescaling J K} {q : K → X} (h : S.Projection q)

include h

/-- Preservation suffices for every compact continuous public game,
including any tolerance and any finite simultaneous continuation. -/
theorem sequential_laws (hp : PreservesColimit S.diagram (forget₂ MetCat TopCat))
    {N : Type*} {A : N → Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, BorelSpace (A i)] (u : C(Followers.Actions X A, ℝ))
    (v : N → C(Followers.Actions X A, ℝ)) (ν : ProbabilityMeasure (Followers.Actions X A))
    (ε : ℝ) :
    Followers.SequentialLaw u v q ν ε ↔ Followers.SequentialLaw u v id ν ε := by
  apply exists_congr
  intro μ
  refine and_congr ?_ Iff.rfl
  rw [Followers.sequential_iff u v h.continuous.measurable,
    Followers.sequential_iff u v measurable_id, h.implements_iff hp]

/-- The converse needs only quadratic matching with two followers, zero
regret and the *realized* actions. Both sides require uniform consistency
under one common sequence of full-support behavioral perturbations. -/
theorem preserves_iff_sequential :
    PreservesColimit S.diagram (forget₂ MetCat TopCat) ↔
    ∀ ν : ProbabilityMeasure (Followers.Actions X Action),
      Followers.SequentialLaw (overPayoff X false) (overPayoff X) q ν 0 ↔
      Followers.SequentialLaw (overPayoff X false) (overPayoff X) id ν 0 := by
  refine ⟨fun hp ν ↦ h.sequential_laws hp _ _ ν 0, fun hi ↦ ?_⟩
  apply h.preserves_iff_matching.mpr
  intro ν
  rw [← Followers.sequential_law_iff, ← hi]
  exact exists_congr fun _ ↦ and_congr
    (Followers.sequential_iff _ _ h.continuous.measurable).symm Iff.rfl

/-- For one continuous family of compatible matching responses this
gives a sharp resolution criterion. The replacement equilibria need
only match the realized laws, and are allowed to depend on the law. -/
theorem modulus_iff_sequential {s : K → I} (hs : Continuous s) :
    S.CommonModulus (fun i ↦ s ∘ (S.code i).symm) ↔
      ∀ ρ : ProbabilityMeasure K, Followers.SequentialLaw (overPayoff X false) (overPayoff X)
        id (Followers.realized (ranked q s ρ)) 0 := by
  simp only [Followers.sequential_law_iff, h.modulus_iff_matching hs]

end Rescaling.Projection

end MathEconLib.VanishingSignals
