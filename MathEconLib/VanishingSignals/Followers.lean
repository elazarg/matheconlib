/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.Sender
public import MathEconLib.VanishingSignals.Outcomes
public import MathEconLib.GameTheory.Strategic.Existence
public import MathEconLib.GameTheory.Strategic.Mixed.PureDeviations
public import MathEconLib.ForMathlib.MeasureTheory.Barycenter

/-!
# Public continuations with simultaneous followers

The continuation mark is the profile of independent mixed strategies.
Its regret is the largest unilateral gain over all mixed deviations.
The realized actions are retained after players draw from these strategies.
-/

@[expose] public section

open Set MeasureTheory Topology Filter Function Metric MathEconLib.GameTheory
open scoped MathEconLib.VanishingSignals.Dynamic

noncomputable section

namespace MathEconLib.VanishingSignals.Followers

variable {I X : Type*} {A : I → Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [MetricSpace X] [∀ i, MetricSpace (A i)]
    [CompactSpace X] [∀ i, CompactSpace (A i)]
    [MeasurableSpace X] [∀ i, MeasurableSpace (A i)]
    [BorelSpace X] [∀ i, BorelSpace (A i)]

set_option synthInstance.maxSize 512

local notation "Z" => X × StrategicGame.MixedStrategy A

/-- A public signal and the realized followers’ actions. -/
abbrev Actions (X : Type*) (A : I → Type*) := X × (∀ i, A i)

local notation "W" => Actions X A

variable (u : C(X × (∀ i, A i), ℝ)) (v : I → C(X × (∀ i, A i), ℝ))

/-- The game played by the followers after one public observation. -/
def game (x : X) : StrategicGame I A ℝ where
  payoff i a := v i (x, a)

omit [Fintype I] [DecidableEq I] [Nonempty I] [CompactSpace X] [∀ (i : I), CompactSpace (A i)]
  [MeasurableSpace X] [BorelSpace X] [∀ (i : I), BorelSpace (A i)]
  [(i : I) → MeasurableSpace (A i)] in
theorem continuous_payoff (x : X) (i : I) : Continuous ((game v x).payoff i) :=
  (v i).continuous.comp (continuous_const.prodMk continuous_id)

/-- Ex ante utility on a marked public signal. -/
def expected (z : Z) :=
  ∫ a, u (z.1, a) ∂(ProbabilityMeasure.pi z.2 : Measure (∀ i, A i))

omit [DecidableEq I] [Nonempty I] in
theorem continuous_expected : Continuous (expected u) :=
  Dynamic.continuous_mean (μ := fun z : Z ↦ ProbabilityMeasure.pi z.2)
    (g := fun p : Z × (∀ i, A i) ↦ u (p.1.1, p.2))
    (ProbabilityMeasure.continuous_pi.comp continuous_snd)
    (u.continuous.comp (continuous_fst.fst.prodMk continuous_snd))

/-- Utility gain from replacing one mixed response after the signal. -/
def gain (i : I) (z : Z) (τ : ProbabilityMeasure (A i)) :=
  expected (v i) (z.1, update z.2 i τ) - expected (v i) z

omit [Nonempty I] in
theorem continuous_gain (i : I) : Continuous (uncurry (gain v i)) :=
  ((continuous_expected (v i)).comp
    (continuous_fst.fst.prodMk (continuous_fst.snd.update i continuous_snd))).sub
      ((continuous_expected (v i)).comp continuous_fst)

/-- Largest deviation gain, including the option to keep playing. -/
def regret (z : Z) :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ sSup (gain v i z '' univ)

theorem continuous_regret : Continuous (regret v) := by
  have h := Continuous.finset_sup' (f := fun i z ↦ sSup (gain v i z '' univ))
    Finset.univ_nonempty fun i _ ↦
      isCompact_univ.continuous_sSup (f := gain v i) (continuous_gain v i)
  refine h.congr fun x ↦ ?_
  rw [Finset.sup'_apply]
  rfl

theorem regret_le (z : Z) (ε : ℝ) :
    regret v z ≤ ε ↔ ∀ i τ, gain v i z τ ≤ ε := by
  simp only [regret, Finset.sup'_le_iff, Finset.mem_univ, true_implies]
  apply forall_congr'
  intro i
  have hc : Continuous (gain v i z) :=
    (continuous_gain v i).comp (continuous_const.prodMk continuous_id)
  have hne : (gain v i z '' univ).Nonempty := ⟨_, z.2 i, mem_univ _, rfl⟩
  rw [csSup_le_iff (isCompact_univ.image hc).bddAbove hne]
  simp

theorem nonneg (z : Z) : 0 ≤ regret v z := by
  obtain ⟨i⟩ := ‹Nonempty I›
  simpa [gain] using (regret_le v z _).mp le_rfl i (z.2 i)

/-- Public sender with continuous payoffs for finitely many simultaneous
followers with heterogeneous compact action spaces. -/
def sender : Sender X (StrategicGame.MixedStrategy A) where
  payoff := expected u
  regret := regret v
  continuous_payoff := continuous_expected u
  continuous_regret := continuous_regret v
  nonneg := nonneg v

omit [Nonempty I] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem integrable (z : Z) : (game v z.1).MixedDeviationsIntegrable z.2 :=
  fun i _ ↦ (continuous_payoff v z.1 i).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem regret_zero (z : Z) : regret v z = 0 ↔ (game v z.1).IsMixedNash z.2 := by
  rw [show regret v z = 0 ↔ regret v z ≤ 0 from
    ⟨Eq.le, fun h ↦ le_antisymm h (nonneg v z)⟩, regret_le,
    StrategicGame.isMixedNash_iff_forall_update_le_of_integrable _ _ (integrable v z)]
  simp only [gain, sub_nonpos]
  rfl

/-- The realization kernel attaches independent private draws at a mark. -/
def draw (z : Z) : ProbabilityMeasure W :=
  (diracProba z.1).prod (ProbabilityMeasure.pi z.2)

omit [DecidableEq I] [Nonempty I] in
theorem continuous_draw : Continuous (draw (X := X) (A := A)) :=
  ProbabilityMeasure.continuous_prod.comp ((continuous_diracProba.comp continuous_fst).prodMk
    (ProbabilityMeasure.continuous_pi.comp continuous_snd))

/-- Joint law of the physical signal and the realized actions. -/
def realized (μ : ProbabilityMeasure Z) : ProbabilityMeasure W :=
  (μ.map draw).join

omit [DecidableEq I] [Nonempty I] in
theorem continuous_realized : Continuous (realized (X := X) (A := A)) :=
  ProbabilityMeasure.continuous_join_map continuous_draw.measurable continuous_draw

omit [DecidableEq I] [Nonempty I] in
theorem integral_realized (μ : ProbabilityMeasure Z) :
    ∫ w, u w ∂(realized μ : Measure W) = ∫ z, expected u z ∂(μ : Measure Z) := by
  unfold realized
  rw [ProbabilityMeasure.integral_join_map continuous_draw.measurable
    (u.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
  apply integral_congr_ae
  filter_upwards with z
  rw [draw, ProbabilityMeasure.toMeasure_prod,
    show (diracProba z.1 : Measure X) = Measure.dirac z.1 from rfl, Measure.dirac_prod,
    integral_map measurable_prodMk_left.aemeasurable u.continuous.aestronglyMeasurable]
  rfl

omit [DecidableEq I] [Nonempty I] in
theorem realized_signal (μ : ProbabilityMeasure Z) :
    (realized μ).map Prod.fst = μ.map Prod.fst := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable,
    integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable]
  have he := integral_realized (⟨_, g.continuous.comp continuous_fst⟩ : C(W, ℝ)) μ
  simpa [expected] using he

omit [DecidableEq I] [Nonempty I] in
theorem realized_dirac (z : Z) : realized (diracProba z) = draw z := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  refine (integral_realized g.toContinuousMap (diracProba z)).trans ?_
  rw [show (diracProba z : Measure Z) = Measure.dirac z
    from rfl, integral_dirac, draw, ProbabilityMeasure.toMeasure_prod,
    show (diracProba z.1 : Measure X) = Measure.dirac z.1 from rfl, Measure.dirac_prod,
    integral_map measurable_prodMk_left.aemeasurable g.continuous.aestronglyMeasurable]
  rfl

end MathEconLib.VanishingSignals.Followers
