/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.ConditionalProduct
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Two followers with interval actions

The same action spaces and marginal-mean calculation apply both to
quadratic matching and to comparing observations with physical actions.
-/

@[expose] public section

open MeasureTheory Set Topology Filter Function unitInterval MathEconLib.GameTheory
open scoped MathEconLib.VanishingSignals.Dynamic

noncomputable section

namespace MathEconLib.VanishingSignals.IntervalPlay

/-- Two interval action spaces. -/
abbrev Action (_ : Bool) : Type := I

/-- An independently randomized interval action for each player. -/
abbrev Profile := StrategicGame.MixedStrategy Action

/-- A mixed response profile at a public signal. -/
abbrev Mark := I × Profile

/-- A public signal followed by two realized actions. -/
abbrev Outcome := Followers.Actions I Action

/-- Common action under pure matching. -/
def matchAt (r : I) : Profile := fun _ ↦ diracProba r

theorem continuous_matchAt : Continuous matchAt :=
  continuous_pi fun _ ↦ continuous_diracProba

theorem pi_matchAt (r : I) :
    (ProbabilityMeasure.pi (matchAt r) : Measure (Bool → I)) = Measure.dirac (fun _ ↦ r) :=
  Measure.pi_dirac _

/-- The mean of a lottery on the interval, as a feasible action. -/
def mean (μ : ProbabilityMeasure I) : I :=
  ⟨∫ x, (x : ℝ) ∂(μ : Measure I), integral_nonneg fun x ↦ x.2.1, by
    have hi : Integrable (fun x : I ↦ (x : ℝ)) (μ : Measure I) :=
      continuous_subtype_val.integrable_of_hasCompactSupport (.of_compactSpace _)
    simpa using integral_mono hi (integrable_const (1 : ℝ)) (fun x ↦ x.2.2)⟩

theorem mean_dirac (r : I) : mean (diracProba r) = r := by
  apply Subtype.ext
  change (∫ x, (x : ℝ) ∂(Measure.dirac r)) = _
  rw [integral_dirac]

/-- Marginal expectation under independent behavioral randomization. -/
theorem eval (α : Profile) (i : Bool) (f : I → ℝ) (hf : Continuous f) :
    (∫ a, f (a i) ∂(ProbabilityMeasure.pi α : Measure (Bool → I))) =
      ∫ b, f b ∂(α i : Measure I) :=
  integral_comp_eval (X := Action) (μ := fun j ↦ (α j : Measure (Action j)))
    (i := i) hf.aestronglyMeasurable

theorem eval_mean (α : Profile) (i : Bool) :
    (∫ a, (a i : ℝ) ∂(ProbabilityMeasure.pi α : Measure (Bool → I))) = mean (α i) :=
  eval α i _ continuous_subtype_val

theorem expected_match {X : Type*} [MetricSpace X] (r : I) (x : X)
    (u : C(Followers.Actions X Action, ℝ)) :
    Followers.expected u (x, matchAt r) = u (x, fun _ ↦ r) := by
  unfold Followers.expected
  dsimp only
  rw [pi_matchAt, integral_dirac]

/-- The signal source in the public matching game. -/
def uniform : ProbabilityMeasure I := ⟨volume, inferInstance⟩

theorem uniform_full : (uniform : Measure I).IsOpenPosMeasure := by
  refine ⟨fun U ho hn ↦ ?_⟩
  obtain ⟨a, b, hab, hs⟩ := ho.exists_Ioo_subset hn
  apply ne_of_gt
  refine lt_of_lt_of_le ?_ (measure_mono hs)
  change 0 < volume (Ioo a b)
  rw [unitInterval.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

theorem mean_uniform : (mean uniform : ℝ) = 1 / 2 := by
  have hc : Continuous (fun r : I ↦ (r : ℝ)) := continuous_subtype_val
  have hi := hc.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
  have he : (∫ r : I, (r : ℝ)) = ∫ r : I, (1 : ℝ) - r := by
    conv => lhs; rw [← unitInterval.measurePreserving_symm.map_eq]
    rw [integral_map unitInterval.measurePreserving_symm.measurable.aemeasurable
      hc.aestronglyMeasurable]
    rfl
  rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul] at he
  change (∫ r : I, (r : ℝ)) = 1 / 2
  linarith

end MathEconLib.VanishingSignals.IntervalPlay
