/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.CompatibleLottery
public import MathEconLib.VanishingSignals.FixedPlay

/-!
# Compatible equilibrium limits on the observation colimit

At each scale, physical payoffs may use a different realization of
the signal. It suffices that these realizations converge uniformly to
the comparison. Compatible sender lotteries and follower plans with
vanishing regret then give precisely exact play on the observation
colimit, even after any continuous recording of the law.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v

open MeasureTheory

namespace Rescaling

open scoped StageBorel

variable {J : Type v} [Preorder J] {K X : Type u} [MetricSpace K] [MeasurableSpace K]
    [BorelSpace K] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {S : Rescaling J K} {q : K → X}

/-- A physical evaluation of all available choices, including deviations.
The limit may take values in a larger space than its image. -/
structure Evaluation (S : Rescaling J K) (q : K → X) where
  /-- Stage-dependent physical action. -/
  action : ∀ i, S.stage i → X
  measurable : ∀ i, Measurable (action i)
  converges : TendstoUniformly (fun i ↦ action i ∘ S.code i) q atTop

/-- An evaluation whose limit presents the metric colimit. The individual
physical maps need not form a cocone. -/
structure Realization (S : Rescaling J K) (q : K → X) extends Evaluation S q where
  projection : S.Projection q

variable [Nonempty J] [IsDirectedOrder J] [CompactSpace X]
    {C : Type*} [MetricSpace C] [CompactSpace C] [MeasurableSpace C] [BorelSpace C]
    {W : Type*} [TopologicalSpace W] [T2Space W]
    {G : PublicModel X C} {record : ProbabilityMeasure (X × C) → W}

open PublicModel

namespace Evaluation

variable (R : S.Evaluation q)

omit [BorelSpace X] [Nonempty J] [IsDirectedOrder J] [CompactSpace X] in
theorem measurable_action (i : J) : Measurable (R.action i ∘ S.code i) :=
  (R.measurable i).comp (S.code i).measurable

omit [CompactSpace X] in
include R in
/-- Uniform convergence makes the limiting evaluation Borel even for
an uncountably directed family of measurable actions. -/
theorem measurable_limit : Measurable q := by
  obtain ⟨δ, _, hp, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose j hj using fun n ↦ (Metric.tendstoUniformly_iff.mp R.converges _ (hp n)).exists
  refine measurable_of_tendsto_metrizable (fun n ↦ R.measurable_action (j n))
    (tendsto_pi_nhds.mpr fun a ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  rw [dist_comm]
  exact (hj n a).trans hn

/-- The laws induced by one compatible profile converge, even when its
response is discontinuous. -/
theorem tendsto (ρ : ProbabilityMeasure K) {s : K → C} (hs : Measurable s) :
    Tendsto (fun i ↦ markedLaw (R.action i) (ρ.map (S.code i)) (s ∘ (S.code i).symm))
      atTop (𝓝 (markedLaw q ρ s)) := by
  have e (i : J) : markedLaw (R.action i) (ρ.map (S.code i)) (s ∘ (S.code i).symm) =
      markedLaw (R.action i ∘ S.code i) ρ s :=
    marked_reindex (S.code i).toMeasurableEquiv (R.measurable i) hs ρ
  simp_rw [e]
  exact tendsto_markedLaw R.measurable_action R.measurable_limit R.converges ρ hs

/-- Pointwise in the *entire profile*, with one regret bound uniform
over all sender deviations and continuation histories. -/
theorem plays_iff {ρ : ProbabilityMeasure K} {s : K → C} (hs : Measurable s) :
    G.Plays q ρ s 0 ↔ ∀ ε > 0, ∀ᶠ i in atTop,
      G.Plays (R.action i) (ρ.map (S.code i)) (s ∘ (S.code i).symm) ε := by
  have e (i : J) (ε : ℝ) :
      G.Plays (R.action i) (ρ.map (S.code i)) (s ∘ (S.code i).symm) ε ↔
      G.Plays (R.action i ∘ S.code i) ρ s ε :=
    plays_reindex (S.code i).toMeasurableEquiv (R.measurable i) hs
  simp_rw [e]
  exact plays_iff_limit R.measurable_action R.measurable_limit R.converges

/-- The set of limits from compatible profiles. Compatibility is imposed
on the original stage spaces in opposite directions for lotteries and
response plans. The recorded outcomes can forget all strategy marks. -/
def limits (G : PublicModel X C) (record : ProbabilityMeasure (X × C) → W) : Set W :=
  {z | ∃ (ν : ∀ i, ProbabilityMeasure (S.stage i)) (t : ∀ i, S.stage i → C),
    S.Coherent ν ∧ S.Compatible t ∧
    (∀ ε > 0, ∀ᶠ i in atTop, G.Plays (R.action i) (ν i) (t i) ε) ∧
    Tendsto (fun i ↦ record (markedLaw (R.action i) (ν i) (t i))) atTop (𝓝 z)}

/-- For compatible profiles, equilibrium at the observation colimit
is equivalent to the limit of equilibrium inequalities. -/
theorem limits_eq (hc : Continuous record) :
    R.limits G record = record '' {μ | G.Implements q μ 0} := by
  ext z
  constructor
  · rintro ⟨ν, t, hν, ht, he, hz⟩
    obtain ⟨ρ, hρ, _⟩ := hν.lottery
    obtain ⟨i, hi⟩ := (he 1 one_pos).exists
    obtain ⟨s, hs, rfl⟩ := ht.measurable_plan ⟨i, hi.1⟩
    have hv : ν = fun i ↦ ρ.map (S.code i) := funext hρ
    subst ν
    exact ⟨_, (implements_iff_plays R.measurable_limit).mpr
      ⟨ρ, s, (R.plays_iff hs).mpr he, rfl⟩,
      tendsto_nhds_unique ((hc.tendsto _).comp (R.tendsto ρ hs)) hz⟩
  rintro ⟨μ, hμ, rfl⟩
  obtain ⟨ρ, s, hp, rfl⟩ := (implements_iff_plays R.measurable_limit).mp hμ
  exact ⟨_, _, S.coherent_map ρ, S.compatible_plan s, (R.plays_iff hp.1).mp hp,
    (hc.tendsto _).comp (R.tendsto ρ hp.1)⟩

/-- Weak limits requiring zero regret at every scale. -/
def exactLimits (G : PublicModel X C) (record : ProbabilityMeasure (X × C) → W) : Set W :=
  {z | ∃ (ν : ∀ i, ProbabilityMeasure (S.stage i)) (t : ∀ i, S.stage i → C),
    S.Coherent ν ∧ S.Compatible t ∧
    (∀ i, G.Plays (R.action i) (ν i) (t i) 0) ∧
    Tendsto (fun i ↦ record (markedLaw (R.action i) (ν i) (t i))) atTop (𝓝 z)}

omit [MeasurableSpace K] [BorelSpace K] [Nonempty J] [IsDirectedOrder J] [T2Space W] in
theorem exact_subset : R.exactLimits G record ⊆ R.limits G record := by
  rintro z ⟨ν, t, hν, ht, he, hz⟩
  refine ⟨ν, t, hν, ht, fun ε hε ↦ .of_forall fun i ↦ ?_, hz⟩
  exact ⟨(he i).1, (he i).2.1, fun a ↦ ((he i).2.2 a).trans hε.le⟩

/-- Exact equilibria suffice when messages have no direct effects on
incentives. The compatibility requirements on both sides are identical. -/
theorem exact_limits_eq (hc : Continuous record) (hg : G.MessageIndependent) :
    R.exactLimits G record = record '' {μ | G.Implements q μ 0} := by
  refine Set.Subset.antisymm (R.exact_subset.trans (R.limits_eq hc).subset) ?_
  rintro _ ⟨μ, hμ, rfl⟩
  obtain ⟨ρ, s, hp, rfl⟩ := (implements_iff_plays R.measurable_limit).mp hμ
  refine ⟨_, _, S.coherent_map ρ, S.compatible_plan s, fun i ↦ ?_,
    (hc.tendsto _).comp (R.tendsto ρ hp.1)⟩
  exact (plays_reindex (S.code i).toMeasurableEquiv (R.measurable i) hp.1).mpr
    (hp.at_scale hg R.measurable_limit (R.measurable_action i))

end Evaluation

end Rescaling

end MathEconLib.VanishingSignals
