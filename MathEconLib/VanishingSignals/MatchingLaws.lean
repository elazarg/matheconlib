/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.Matching
public import MathEconLib.VanishingSignals.Ramp

/-!
# Continuous implementation of arbitrary diagonal lotteries

The slope of the public response goes to infinity at the origin.
Each response is optimal at every signal. The sender's exact regret
is the product of the cost coefficient, width and mean rank.
-/

@[expose] public section

open MeasureTheory Set Topology Filter Function unitInterval MathEconLib.GameTheory
open scoped MathEconLib.VanishingSignals.Dynamic

noncomputable section

namespace MathEconLib.VanishingSignals.Matching

open IntervalPlay

open Ramp

set_option synthInstance.maxSize 512

/-- Prescribed marks at the current scale, including at width zero. -/
def marks (μ : ProbabilityMeasure I) (a : I) : ProbabilityMeasure Mark :=
  μ.map fun r ↦ (a * r, matchAt r)

/-- The common realized draw, together with its scaled signal. -/
def actions (μ : ProbabilityMeasure I) (a : I) : ProbabilityMeasure Outcome :=
  μ.map fun r ↦ (a * r, fun _ ↦ r)

theorem realized_marks (μ : ProbabilityMeasure I) (a : I) :
    Followers.realized (marks μ a) = actions μ a := by
  have hc : Continuous (fun r : I ↦ (a * r, matchAt r)) :=
    (continuous_const.mul continuous_id).prodMk continuous_matchAt
  have hd : Continuous (fun r : I ↦ (a * r, fun _ : Bool ↦ r)) :=
    (continuous_const.mul continuous_id).prodMk (continuous_pi fun _ ↦ continuous_id)
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  refine (Followers.integral_realized g.toContinuousMap (marks μ a)).trans ?_
  rw [marks, actions, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    integral_map hc.measurable.aemeasurable
      (Followers.continuous_expected g.toContinuousMap).aestronglyMeasurable,
    integral_map hd.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun r ↦ expected_match _ _ _)

theorem value (κ : ℝ) (μ : ProbabilityMeasure I) (a : I) :
    (game κ).value (marks μ a) = -κ * a * mean μ := by
  have hc : Continuous (fun r : I ↦ (a * r, matchAt r)) :=
    (continuous_const.mul continuous_id).prodMk continuous_matchAt
  rw [Sender.value, marks, ProbabilityMeasure.toMeasure_map,
    integral_map hc.measurable.aemeasurable (game κ).continuous_payoff.aestronglyMeasurable]
  simp_rw [payoff_match]
  change (∫ r, -κ * ((a : ℝ) * r) ∂(μ : Measure I)) = _
  rw [integral_const_mul, integral_const_mul, ← mul_assoc]
  rfl

theorem loss (κ : ℝ) (μ : ProbabilityMeasure I) (a x r : I) :
    (game κ).model.loss (marks μ a) (x, matchAt r) =
      max 0 (κ * a * mean μ - κ * x) := by
  have he := (regret_zero κ (x, matchAt r)).mpr ⟨r, rfl⟩
  change max ((game κ).regret (x, matchAt r))
    ((game κ).payoff (x, matchAt r) - (game κ).value (marks μ a)) = _
  rw [he, payoff_match, value]
  congr 1
  ring

/-- Every signal induces an exact Nash continuation. The largest sender
gain is attained by moving to zero. -/
theorem continuous_plan {κ : ℝ} (hk : 0 ≤ κ) (μ : ProbabilityMeasure I)
    {a : I} (ha : 0 < (a : ℝ)) :
    Continuous (matchAt ∘ reply a) ∧
      (game κ).model.Implements id (marks μ a) (κ * a * mean μ) ∧
      (game κ).model.loss (marks μ a) (0, matchAt (reply a 0)) = κ * a * mean μ := by
  have hc := continuous_matchAt.comp (continuous_reply a)
  have hn := mul_nonneg (mul_nonneg hk ha.le) (mean μ).2.1
  refine ⟨hc, ⟨mem_univ _, μ.map (a * ·), _, hc.measurable, ?_, ?_⟩, ?_⟩
  · apply ProbabilityMeasure.toMeasure_injective
    rw [marks, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map,
      Measure.map_map (measurable_id.prodMk hc.measurable) (show Measurable (a * ·) from
        (continuous_const.mul continuous_id).measurable)]
    congr 1
    funext r
    simp [reply_mul ha]
  · intro x
    rw [id, comp_apply, loss]
    exact max_le hn (sub_le_self _ (mul_nonneg hk x.2.1))
  · rw [loss]
    change max 0 (κ * (a : ℝ) * mean μ - κ * 0) = _
    rw [mul_zero, sub_zero, max_eq_right hn]

theorem marks_zero (μ : ProbabilityMeasure I) :
    Tendsto (fun n ↦ marks μ (width n)) atTop (𝓝 (marks μ 0)) := by
  apply tendsto_map_of_tendsto_ae μ
    (fun n ↦ ((continuous_const.mul continuous_id).prodMk continuous_matchAt).measurable)
    ((continuous_const.mul continuous_id).prodMk continuous_matchAt).measurable
  filter_upwards with r
  have ht : Tendsto width atTop (𝓝 (0 : I)) := tendsto_subtype_rng.mpr width_zero
  exact (ht.mul tendsto_const_nhds).prodMk_nhds tendsto_const_nhds

theorem exact_free (μ : ProbabilityMeasure I) : (game 0).ExactLimit (marks μ 0) := by
  exact ⟨_, marks_zero μ, fun n ↦ by
    simpa using (continuous_plan le_rfl μ (width_pos n)).2.1⟩

theorem uniform_regret {κ : ℝ} (hk : 0 ≤ κ) (n : ℕ) :
    (game κ).model.Implements id (marks uniform (width n)) (κ / (2 * ((n : ℝ) + 2))) := by
  have h := (continuous_plan hk uniform (width_pos n)).2.1
  rw [mean_uniform] at h
  convert h using 1
  simp only [width]
  have : 0 < (n : ℝ) + 2 := by positivity
  field_simp

end MathEconLib.VanishingSignals.Matching
