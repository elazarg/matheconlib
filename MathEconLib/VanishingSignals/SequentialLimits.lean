/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.ScalePlay
public import MathEconLib.VanishingSignals.SequentialProfile

/-!
# Sequential equilibrium on a directed system of continuous games

Compare realized action laws in a fixed physical space. The lotteries
are pushed forward and plans pulled back along the arrows. With this
compatibility, exact equilibrium at the observation colimit characterizes
the weak limits at vanishing regret. When all direct message effects are
absent the profiles at the stages can be exact too.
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

namespace Evaluation

variable (R : S.Evaluation q)

variable {N : Type*} {A : N → Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)]
    (u : C(Followers.Actions X A, ℝ)) (v : N → C(Followers.Actions X A, ℝ))

/-- Limits of compatible sequential profiles with eventually arbitrarily
small regret, at *all* information sets. -/
def sequentialLimits : Set (ProbabilityMeasure (Followers.Actions X A)) :=
  {z | ∃ (ν : ∀ i, ProbabilityMeasure (S.stage i))
    (t : ∀ i, S.stage i → StrategicGame.MixedStrategy A),
    S.Coherent ν ∧ S.Compatible t ∧
    (∀ ε > 0, ∀ᶠ i in atTop, Followers.SequentialProfile u v (R.action i) (ν i) (t i) ε) ∧
    Tendsto (fun i ↦ Followers.realized (markedLaw (R.action i) (ν i) (t i))) atTop (𝓝 z)}

/-- Require exact sequential equilibrium at every scale. -/
def exactSequentialLimits : Set (ProbabilityMeasure (Followers.Actions X A)) :=
  {z | ∃ (ν : ∀ i, ProbabilityMeasure (S.stage i))
    (t : ∀ i, S.stage i → StrategicGame.MixedStrategy A),
    S.Coherent ν ∧ S.Compatible t ∧
    (∀ i, Followers.SequentialProfile u v (R.action i) (ν i) (t i) 0) ∧
    Tendsto (fun i ↦ Followers.realized (markedLaw (R.action i) (ν i) (t i))) atTop (𝓝 z)}

omit [MeasurableSpace K] [BorelSpace K] [Nonempty J] [IsDirectedOrder J] in
theorem profile_iff (i : J) (ν : ProbabilityMeasure (S.stage i))
    (t : S.stage i → StrategicGame.MixedStrategy A) (ε : ℝ) :
    Followers.SequentialProfile u v (R.action i) ν t ε ↔
      (Followers.sender u v).model.Plays (R.action i) ν t ε := by
  have : CompactSpace (S.stage i) := (S.code i).compactSpace
  exact Followers.profile_iff u v (R.measurable i)

omit [MeasurableSpace K] [BorelSpace K] [Nonempty J] [IsDirectedOrder J] in
theorem sequential_eq :
    R.sequentialLimits u v = R.limits (Followers.sender u v).model Followers.realized := by
  unfold sequentialLimits limits
  simp_rw [R.profile_iff]

omit [MeasurableSpace K] [BorelSpace K] [Nonempty J] [IsDirectedOrder J] in
theorem exact_sequential_eq :
    R.exactSequentialLimits u v =
      R.exactLimits (Followers.sender u v).model Followers.realized := by
  unfold exactSequentialLimits exactLimits
  simp_rw [R.profile_iff]

include R in
theorem colimit_laws :
    Followers.realized '' {μ | (Followers.sender u v).model.Implements q μ 0} =
      {ν | Followers.SequentialLaw u v q ν 0} := by
  ext ν
  exact exists_congr fun _ ↦ and_congr
    (Followers.sequential_iff _ _ R.measurable_limit).symm Iff.rfl

/-- Compatible vanishing-regret limits are exactly the realized sequential
equilibrium laws on the observation colimit. -/
theorem sequential_limits_eq :
    R.sequentialLimits u v = {ν | Followers.SequentialLaw u v q ν 0} := by
  exact (R.sequential_eq u v).trans ((R.limits_eq (G := (Followers.sender u v).model)
    (Followers.continuous_realized (X := X) (A := A))).trans (R.colimit_laws u v))

omit [MeasurableSpace K] [BorelSpace K] [Nonempty J] [IsDirectedOrder J] in
theorem exact_sequential_subset : R.exactSequentialLimits u v ⊆ R.sequentialLimits u v := by
  rw [R.sequential_eq, R.exact_sequential_eq]
  exact R.exact_subset

/-- For message-independent games this is an equality for limits of
compatible *exact* equilibria. -/
theorem exact_sequential_limits_eq (hu : ∀ x y a, u (x, a) = u (y, a))
    (hv : ∀ i x y a, v i (x, a) = v i (y, a)) :
    R.exactSequentialLimits u v = {ν | Followers.SequentialLaw u v q ν 0} := by
  exact (R.exact_sequential_eq u v).trans ((R.exact_limits_eq
    (Followers.continuous_realized (X := X) (A := A))
    (Followers.message_independent u v hu hv)).trans
    (R.colimit_laws u v))

end Evaluation

end Rescaling

end MathEconLib.VanishingSignals
