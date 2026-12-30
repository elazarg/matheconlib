/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.SequentialEntanglement
public import MathEconLib.VanishingSignals.EquilibriumComparison

/-!
# Compatible equilibrium limits for the full action interval

Every stage is the same continuous game in different physical units.
The physical map uses the actual scale, including all unused deviations.
Passing through the vertical arm of the observation colimit explains
which equilibrium laws can persist after the signals have shrunk.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v

namespace FullInterval

open unitInterval Ramp splitSpace

open MeasureTheory IntervalPlay Matching PublicModel
open scoped Rescaling.StageBorel MathEconLib.VanishingSignals.Dynamic

set_option synthInstance.maxSize 1024

local instance : CompactSpace K := isCompact_iff_compactSpace.mp Ramp.compact

/-- Each entire stage is a copy of the sender's physical action interval. -/
def toPhysical (i : ℕ) : system.stage i ≃ₜ I := (scale i).symm

/-- This is the game using the actual signal in all payoffs. Its
evaluation approaches the physical comparison uniformly on all actions. -/
def realization : system.Realization (physical (0 : I) (1 : I)) where
  projection := projection
  action i := toPhysical i
  measurable i := (toPhysical i).measurable
  converges := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
    filter_upwards [width_zero.eventually (gt_mem_nhds hε)] with n hn z
    change dist z.val.1 (action n (chart n z)) < ε
    rw [action_chart, dist_comm]
    exact (moved _ _).trans_lt hn

/-- In the costless game every distribution of the public rank can be
implemented by compatible *exact* equilibrium strategies. -/
theorem exact_free_rank (μ : ProbabilityMeasure I) :
    actions μ 0 ∈ realization.exactSequentialLimits (utility 0) followers := by
  have hu : ∀ x y a, utility 0 (x, a) = utility 0 (y, a) := by
    intro x y a
    simp [utility, followers]
  rw [realization.exact_sequential_limits_eq _ _ hu (fun _ _ _ _ ↦ rfl)]
  exact ⟨_, (Followers.sequential_iff _ _ (measurable_physical _ _)).mpr
    (ShrinkingInterval.split_play μ), realized_marks _ _⟩

variable {κ : ℝ}

/-- For all nonnegative signal prices the same diagonal belongs to the
limits with vanishing regret. -/
theorem approximate_rank (hk : 0 ≤ κ) (μ : ProbabilityMeasure I) :
    actions μ 0 ∈ realization.sequentialLimits (utility κ) followers := by
  rw [realization.sequential_limits_eq]
  exact ⟨_, (Followers.sequential_iff _ _ (measurable_physical _ _)).mpr
    (ShrinkingInterval.split_play_priced hk μ), realized_marks _ _⟩

/-- A compatible exact limit is in particular a weak limit of exact
profiles on the literal physical game. -/
theorem physical_sequence {ν : ProbabilityMeasure Outcome}
    (h : ν ∈ realization.exactSequentialLimits (utility κ) followers) :
    ∃ ξ : ℕ → ProbabilityMeasure Mark, Tendsto (Followers.realized ∘ ξ) atTop (𝓝 ν) ∧
      ∀ n, (game κ).model.Implements id (ξ n) 0 := by
  rw [realization.exact_sequential_eq] at h
  obtain ⟨ρ, s, _, _, he, ht⟩ := h
  refine ⟨_, ht, fun i ↦ ?_⟩
  refine (PublicModel.reindex measurable_id (toPhysical i).toMeasurableEquiv).mp ?_
  exact (implements_iff_plays (realization.measurable i)).mpr ⟨ρ i, s i, he i, rfl⟩

/-- A constant rank is always attained by playing zero and matching it
with the prescribed constant response at every observation. -/
theorem exact_constant (hk : 0 ≤ κ) (r : I) :
    actions (diracProba r) 0 ∈ realization.exactSequentialLimits (utility κ) followers := by
  rw [realization.exact_sequential_eq]
  let ρ : ProbabilityMeasure K := diracProba (fiber 0 1 0)
  let s : K → Profile := fun _ ↦ matchAt r
  have hs : Measurable s := measurable_const
  have e (n) : markedLaw (realization.action n ∘ system.code n) ρ s =
      diracProba ((0 : I), matchAt r) := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (fun z : K ↦ (action n (chart n z), matchAt r))
      (Measure.dirac (fiber 0 1 0)) = _
    rw [Measure.map_dirac, action_chart, encode_fiber, mul_zero]
    rfl
  refine ⟨_, _, system.coherent_map ρ, system.compatible_plan s, fun n ↦ ?_, ?_⟩
  · refine (plays_reindex (system.code n).toMeasurableEquiv
      (realization.measurable n) hs).mpr ⟨hs, mem_univ _, fun z ↦ ?_⟩
    erw [e, Sender.loss_iff]
    let x := (realization.action n ∘ system.code n) z
    change (game κ).regret (x, matchAt r) = 0 ∧ (game κ).payoff (x, matchAt r) ≤ (game κ).value _
    refine ⟨(regret_zero κ _).mpr ⟨_, rfl⟩, ?_⟩
    rw [Sender.value, show (diracProba ((0 : I), matchAt r) : Measure Mark) =
      Measure.dirac (0, matchAt r) from rfl, integral_dirac, payoff_match, payoff_match]
    simpa using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) x.2.1
  refine (tendsto_const_nhds (x := actions (diracProba r) 0)).congr fun i ↦ ?_
  have h := marked_reindex (system.code i).toMeasurableEquiv (realization.measurable i) hs ρ
  exact (diagonal_dirac r).trans
    ((congrArg Followers.realized (h.trans (e i))).trans (realized_match r)).symm

/-- Sharp distinction for one and the same diagram and one fixed
recording of outcomes. -/
theorem exact_rank_iff (hk : 0 ≤ κ) (μ : ProbabilityMeasure I) :
    actions μ 0 ∈ realization.exactSequentialLimits (utility κ) followers ↔
      κ = 0 ∨ ∃ r, μ = diracProba r := by
  refine ⟨fun h ↦ (exact_actions_iff hk μ).mp (physical_sequence h), ?_⟩
  rintro (rfl | ⟨r, rfl⟩)
  · exact exact_free_rank μ
  exact exact_constant hk _

/-- The classification of vanishing coordination for every rank law.
A nonconstant rank survives as an exact limit only at zero price. The
physical colimit alone permits only the constant ranks at any price. -/
theorem vanishing_coordination (hk : 0 ≤ κ) (μ : ProbabilityMeasure I) :
    actions μ 0 ∈ realization.sequentialLimits (utility κ) followers ∧
    Followers.SequentialLaw (utility κ) followers (physical (0 : I) (1 : I)) (actions μ 0) 0 ∧
    (actions μ 0 ∈ realization.exactSequentialLimits (utility κ) followers ↔
      κ = 0 ∨ ∃ r, μ = diracProba r) ∧
    (Followers.SequentialLaw (utility κ) followers id (actions μ 0) 0 ↔
      ∃ r, μ = diracProba r) := by
  have h := approximate_rank hk μ
  refine ⟨h, ?_, exact_rank_iff hk μ,
    (Followers.sequential_law_iff _ _).trans (Matching.implements_iff hk μ)⟩
  rwa [realization.sequential_limits_eq] at h

/-- At every positive price the same example separates exact and
vanishing-regret sequential limits, even on realized action laws. -/
theorem strict_price (hk : 0 < κ) :
    realization.exactSequentialLimits (utility κ) followers ⊂
      realization.sequentialLimits (utility κ) followers := by
  refine ⟨realization.exact_sequential_subset _ _, fun h ↦ ?_⟩
  rcases (exact_rank_iff hk.le uniform).mp (h (approximate_rank hk.le uniform)) with
    he | ⟨r, hr⟩
  · exact hk.ne' he
  exact uniform_diffuse r hr

end FullInterval

end MathEconLib.VanishingSignals
