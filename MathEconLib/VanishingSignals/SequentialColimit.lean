/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.GameRescaling
public import MathEconLib.VanishingSignals.SequentialLimits

/-!
# The categorical comparison for sequential equilibrium

The objects being compared are exactly the behavioral profiles admitting
a consistent assessment at the specified regret bound. A profile belongs
to the source of the comparison iff it is optimal at that same bound
eventually, on an entire tail of the system. Its realized laws converge
weakly to the law computed on the observation colimit.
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

namespace Evaluation.Decreasing

open PublicGame

variable {R : S.Evaluation q}

variable {N : Type*} {A : N → Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)]
    {u : C(Followers.Actions X A, ℝ)} {v : N → C(Followers.Actions X A, ℝ)}

variable (h : R.Decreasing (Followers.sender u v).model) {ε : ℝ}

omit [Nonempty J] [IsDirectedOrder J] in
/-- At every finite scale, the profile functor on the game diagram
uses exactly the sequential profiles. -/
theorem stage_profile (i : J) (p : (h.games.obj i).Profile ε) :
    Followers.SequentialProfile u v (R.action i) p.lottery p.plan ε := by
  have : CompactSpace (S.stage i) := (S.code i).compactSpace
  exact (Followers.profile_iff u v (R.measurable i)).mpr p.plays

/-- Sequential interpretation at the observation colimit. -/
theorem apex_profile (p : h.cocone.pt.Profile ε) :
    Followers.SequentialProfile u v q p.lottery p.plan ε :=
  (Followers.profile_iff u v h.measurable).mpr p.plays

/-- Every sequential profile at the apex is an element of the functor. -/
def ofSequential {ρ : ProbabilityMeasure K} {s : K → StrategicGame.MixedStrategy A}
    (hp : Followers.SequentialProfile u v q ρ s ε) : h.cocone.pt.Profile ε :=
  ⟨ρ, s, (Followers.profile_iff u v h.measurable).mp hp⟩

/-- In a monotone diagram, passing the tests once is equivalent to
passing them at every sufficiently late scale. -/
theorem attained_sequential_iff (p : h.cocone.pt.Profile ε) :
    Attained h.cocone p ↔ ∀ᶠ i in atTop,
      Followers.SequentialProfile u v (R.action i) (p.lottery.map (S.code i))
        (p.plan ∘ (S.code i).symm) ε := by
  have e (i : J) :
      Followers.SequentialProfile u v (R.action i) (p.lottery.map (S.code i))
        (p.plan ∘ (S.code i).symm) ε ↔
        (Followers.sender u v).model.Plays (R.action i ∘ S.code i) p.lottery p.plan ε := by
    have : CompactSpace (S.stage i) := (S.code i).compactSpace
    exact (Followers.profile_iff u v (R.measurable i)).trans
      (plays_reindex (S.code i).toMeasurableEquiv (R.measurable i) p.plays.1)
  rw [h.attained_iff]
  refine ⟨?_, fun hs ↦ (hs.mono fun i hi ↦ (e i).mp hi).exists⟩
  rintro ⟨i, hi⟩
  refine (eventually_ge_atTop i).mono fun j hj ↦ (e j).mpr
    ⟨p.plays.1, p.plays.2.1, fun a ↦ ?_⟩
  exact (h.antitone p.lottery p.plan p.plays.1 a hj).trans (hi.2.2 a)

/-- Realized play, after drawing mixed actions independently. -/
def outcome (p : h.cocone.pt.Profile ε) :=
  Followers.realized (markedLaw q p.lottery p.plan)

omit [CompactSpace K] in
/-- Outcome laws converge weakly along the compatible profile. -/
theorem tendsto_outcome (p : h.cocone.pt.Profile ε) :
    Tendsto (fun i ↦ Followers.realized (markedLaw (R.action i)
      (p.lottery.map (S.code i)) (p.plan ∘ (S.code i).symm))) atTop (𝓝 (h.outcome p)) := by
  have e (i : J) : markedLaw (R.action i) (p.lottery.map (S.code i))
      (p.plan ∘ (S.code i).symm) = markedLaw (R.action i ∘ S.code i) p.lottery p.plan :=
    marked_reindex (S.code i).toMeasurableEquiv (R.measurable i) p.plays.1 p.lottery
  simp_rw [e]
  exact (Followers.continuous_realized.tendsto _).comp (tendsto_markedLaw
    (fun i ↦ (R.measurable i).comp (S.code i).measurable)
    h.measurable R.converges p.lottery p.plays.1)

/-- The target of interchange records exactly the sequential laws of
the observation game. -/
theorem range_outcome (ε : ℝ) :
    range (h.outcome (ε := ε)) = {ν | Followers.SequentialLaw u v q ν ε} := by
  ext ν
  change _ ↔ Followers.SequentialLaw u v q ν ε
  rw [Followers.law_iff_profile]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, _, h.apex_profile p, rfl⟩
  rintro ⟨ρ, s, hp, rfl⟩
  exact ⟨h.ofSequential hp, rfl⟩

/-- The source of interchange records precisely the limits of compatible
profiles satisfying the *fixed* regret bound on a tail. -/
theorem attained_outcome_iff (ν : ProbabilityMeasure (Followers.Actions X A)) :
    (∃ p : h.cocone.pt.Profile ε, Attained h.cocone p ∧ h.outcome p = ν) ↔
      ∃ (ρ : ∀ i, ProbabilityMeasure (S.stage i))
        (s : ∀ i, S.stage i → StrategicGame.MixedStrategy A),
        S.Coherent ρ ∧ S.Compatible s ∧
        (∀ᶠ i in atTop, Followers.SequentialProfile u v (R.action i) (ρ i) (s i) ε) ∧
        Tendsto (fun i ↦ Followers.realized (markedLaw (R.action i) (ρ i) (s i))) atTop (𝓝 ν) := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    let σ : ProbabilityMeasure K := p.lottery
    let t : K → StrategicGame.MixedStrategy A := p.plan
    exact ⟨_, _, S.coherent_map σ, S.compatible_plan t,
      (h.attained_sequential_iff p).mp hp, h.tendsto_outcome p⟩
  rintro ⟨ρ, s, hc, hs, he, ht⟩
  obtain ⟨σ, hσ, _⟩ := hc.lottery
  have hh : ρ = fun i ↦ σ.map (S.code i) := funext hσ
  subst ρ
  obtain ⟨i, hi⟩ := he.exists
  obtain ⟨t, hm, rfl⟩ := hs.measurable_plan ⟨i, hi.1⟩
  have : CompactSpace (S.stage i) := (S.code i).compactSpace
  let p : (h.games.obj i).Profile ε := ⟨_, _, (Followers.profile_iff u v (R.measurable i)).mp hi⟩
  let z := p.transport (h.cocone.ι.app i)
  refine ⟨z, ⟨i, p, rfl⟩, ?_⟩
  have hl : z.lottery = σ := by
    change (σ.map (S.code i)).map (S.code i).symm = σ
    rw [map_comp (S.code i).symm.measurable (S.code i).measurable,
      show (S.code i).symm ∘ S.code i = id from funext (S.code i).symm_apply_apply,
      PublicGame.map_id]
  have hz : z.plan = t := funext fun a ↦ congrArg t ((S.code i).symm_apply_apply a)
  have hu := h.tendsto_outcome z
  erw [hl, hz] at hu
  exact tendsto_nhds_unique hu ht

end Evaluation.Decreasing

end Rescaling

end MathEconLib.VanishingSignals
