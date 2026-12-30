/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.SequentialColimit
public import MathEconLib.VanishingSignals.SequentialEntanglement

/-!
# An incentive test monotone in the width of the signal space

Followers play the same continuous quadratic matching game. The sender
pays only for the signal. At every profile the deviation loss is weakly
decreasing along the shrinking intervals. The price is visible even at
the smallest positive scale, but completely disappears at the apex.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter MeasureTheory

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v w

namespace ShrinkingInterval

open unitInterval IntervalPlay Matching PublicModel
open scoped Rescaling.StageBorel MathEconLib.VanishingSignals.Dynamic

set_option synthInstance.maxSize 1024

/-- Include each small physical interval in the ambient interval.
The metric colimit maps to the point zero there. -/
def evaluation : system.Evaluation (fun _ ↦ (0 : I)) where
  action n x := action x
  measurable n := by
    apply Continuous.measurable
    exact (show Continuous (@action n) from continuous_subtype_val.subtype_mk _)
  converges := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
    filter_upwards [width_zero.eventually (gt_mem_nhds hε)] with n hn a
    change dist (0 : I) (action (send n a)) < ε
    rw [dist_comm, Subtype.dist_eq, Real.dist_eq, show ((0 : I) : ℝ) = 0 from rfl, sub_zero,
      abs_of_nonneg (action (send n a)).property.1]
    exact (send n a).property.2.trans_lt hn

namespace Price

/-- The sender values only the cost of the message. -/
def charge (κ : ℝ) : C(Outcome, ℝ) :=
  ⟨fun w ↦ -κ * w.1, by fun_prop⟩

/-- The followers' payoffs are continuous and the sender exits. -/
def charged (κ : ℝ) := Followers.sender (charge κ) followers

lemma payoff (κ : ℝ) (x : I) (s : Profile) : (charged κ).payoff (x, s) = -κ * x := by
  change (∫ _ : Bool → I, -κ * x ∂(ProbabilityMeasure.pi s : Measure (Bool → I))) = _
  simp

lemma value (κ : ℝ) (w : I) (μ : ProbabilityMeasure I) {s : I → Profile} (hs : Measurable s) :
    (charged κ).value (markedLaw (fun a ↦ w * a) μ s) = -κ * w * mean μ := by
  have hw : Measurable (fun a : I ↦ w * a) := (continuous_const.mul continuous_id).measurable
  rw [Sender.value, markedLaw, ProbabilityMeasure.toMeasure_map, integral_map
    (hw.prodMk hs).aemeasurable
    (charged κ).continuous_payoff.aestronglyMeasurable]
  simp_rw [payoff]
  change (∫ a, -κ * ((w : ℝ) * a) ∂(μ : Measure I)) = _
  rw [integral_const_mul, integral_const_mul, ← mul_assoc]
  rfl

lemma loss (κ : ℝ) (w : I) (μ : ProbabilityMeasure I) {s : I → Profile}
    (hs : Measurable s) (a : I) :
    (charged κ).model.loss (markedLaw (fun r ↦ w * r) μ s) (w * a, s a) =
      max (Followers.regret followers (0, s a)) (w * (κ * (mean μ - (a : ℝ)))) := by
  change max (Followers.regret followers (0, s a))
    ((charged κ).payoff (w * a, s a) - (charged κ).value _) = _
  rw [payoff, value κ w μ hs]
  change max _ (-κ * ((w : ℝ) * a) - _) = _
  congr 1
  ring

variable {κ ε : ℝ}

/-- Only the sender's expected price and the followers' pointwise
regrets constrain play. Zero is available as a deviation at every scale. -/
theorem plays_iff (hk : 0 ≤ κ) (w : I) (μ : ProbabilityMeasure I) (s : I → Profile) :
    (charged κ).model.Plays (fun r ↦ w * r) μ s ε ↔
      Measurable s ∧ (∀ a, Followers.regret followers (0, s a) ≤ ε) ∧
        (w : ℝ) * (κ * mean μ) ≤ ε := by
  constructor
  · rintro ⟨hs, _, hl⟩
    simp_rw [loss κ w μ hs, max_le_iff] at hl
    exact ⟨hs, fun a ↦ (hl a).1, by simpa using (hl 0).2⟩
  rintro ⟨hs, hr, hp⟩
  refine ⟨hs, mem_univ _, fun a ↦ ?_⟩
  rw [loss κ w μ hs]
  exact max_le (hr a) ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_self _ a.property.1) hk) w.property.1).trans hp)

/-- The cost may favor either direction. A negative deviation gain is
always dominated by nonnegative follower regret. -/
theorem decreasing (κ : ℝ) :
    evaluation.Decreasing (Followers.sender (charge κ) followers).model := by
  refine ⟨measurable_const, fun μ s hs a i j hij ↦ ?_⟩
  let f (w : I) := (charged κ).model.loss (markedLaw (fun r ↦ w * r) μ s) (w * a, s a)
  change f (width j) ≤ f (width i)
  unfold f
  rw [loss κ _ μ hs, loss κ _ μ hs]
  apply max_le (le_max_left _ _)
  rcases le_total 0 (κ * ((mean μ : ℝ) - a)) with h | h
  · have hw : (width j : ℝ) ≤ width i :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    exact (mul_le_mul_of_nonneg_right hw h).trans (le_max_right _ _)
  exact (mul_nonpos_of_nonneg_of_nonpos (width_pos _).le h).trans
    ((Followers.nonneg followers _).trans (le_max_left _ _))

theorem mean_zero_iff (μ : ProbabilityMeasure I) :
    (mean μ : ℝ) = 0 ↔ μ = diracProba 0 := by
  refine ⟨fun h ↦ ?_, fun e ↦ by rw [e, mean_dirac]; rfl⟩
  have hc : Continuous (fun r : I ↦ (r : ℝ)) := continuous_subtype_val
  have hz := (integral_eq_zero_iff_of_nonneg (fun r : I ↦ r.property.1)
    (hc.integrable_of_hasCompactSupport (μ := (μ : Measure I)) (.of_compactSpace _))).mp h
  apply ProbabilityMeasure.toMeasure_injective
  have he : id =ᵐ[(μ : Measure I)] (fun _ ↦ (0 : I)) :=
    hz.mono fun _ hy ↦ Subtype.ext hy
  have hm := Measure.map_congr (mβ := inferInstance) he
  rw [Measure.map_id, Measure.map_const, measure_univ, one_smul] at hm
  exact hm

end Price

end ShrinkingInterval

end MathEconLib.VanishingSignals
