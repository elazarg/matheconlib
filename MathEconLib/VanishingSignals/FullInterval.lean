/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.ShrinkingInterval

/-!
# The diagram with all sender deviations

At width `w = 1/(n+2)`, measure length in units of `1-w`. Then the
horizontal arm has length one and the shrinking arm has length `1/(n+1)`.
This normalization makes the arrows nonexpansive. Normalizing back to
the physical interval recovers exactly the capped replies of the game.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v

namespace FullInterval

open unitInterval Ramp splitSpace

/-- The full signal interval in horizontal units. -/
abbrev Stage (n : ℕ) := ↥(Icc (0 : ℝ) (1 / (1 - (width n : ℝ))))

theorem endpoint (n : ℕ) :
    1 / (1 - (width n : ℝ)) = 1 + (ShrinkingInterval.width n : ℝ) := by
  rw [div_eq_iff (sub_pos.mpr (width_lt n)).ne']
  simp only [width, ShrinkingInterval.width]
  field_simp
  ring

/-- Convert the entire physical action interval to horizontal units. -/
def scale (n : ℕ) : I ≃ₜ Stage n :=
  let hp := sub_pos.mpr (width_lt n)
  { toFun := fun x ↦ ⟨(x : ℝ) / (1 - (width n : ℝ)), div_nonneg x.2.1 hp.le,
      div_le_div_of_nonneg_right x.2.2 hp.le⟩
    invFun := fun x ↦ ⟨(x : ℝ) * (1 - (width n : ℝ)), mul_nonneg x.2.1 hp.le,
      (le_div_iff₀ hp).mp x.2.2⟩
    left_inv := fun _ ↦ Subtype.ext (div_mul_cancel₀ _ hp.ne')
    right_inv := fun _ ↦ Subtype.ext (mul_div_cancel_right₀ _ hp.ne')
    continuous_toFun := (continuous_subtype_val.div_const _).subtype_mk _
    continuous_invFun := (continuous_subtype_val.mul continuous_const).subtype_mk _ }

/-- Send the two arms to consecutive subintervals, meeting once. -/
def chart (n : ℕ) : K ≃ₜ Stage n :=
  (homeomorph (width_pos n) (width_lt n)).trans (scale n)

theorem chart_distance (n : ℕ) (z w : K) :
    dist (chart n z) (chart n w) = Collapse.gap (pulled n) z w := by
  change dist (scale n (encode (width n) z)) (scale n (encode (width n) w)) =
    dist (encode (width n) z) (encode (width n) w) / (1 - (width n : ℝ))
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  change |(encode (width n) z : ℝ) / _ - (encode (width n) w : ℝ) / _| = _
  rw [← sub_div, abs_div, abs_of_pos (sub_pos.mpr (width_lt n))]

/-- A shrinking initial segment followed by the full set of deviations. -/
def system : Rescaling ℕ K where
  stage n := MetCat.of (Stage n)
  code := chart
  decreasing := by
    intro z w i j hij
    change dist (chart j z) (chart j w) ≤ dist (chart i z) (chart i w)
    rw [chart_distance, chart_distance]
    exact decreasing z w hij

/-- The metric colimit is the whole physical interval. -/
theorem projection : system.Projection (physical (0 : I) (1 : I)) := by
  refine ⟨onto _ _, fun z w ↦ ?_⟩
  change Tendsto (fun n ↦ dist (chart n z) (chart n w)) atTop (𝓝 (dist z.val.1 w.val.1))
  simp_rw [chart_distance, gap]
  simpa using (tendsto_const_nhds (x := dist z.val.1 w.val.1)).add
    (tendsto_one_div_add_atTop_nhds_zero_nat.mul
      (tendsto_const_nhds (x := dist z.val.2 w.val.2)))

theorem not_preserved : ¬ PreservesColimit system.diagram (forget₂ MetCat TopCat) :=
  projection.not_preserved fun hi ↦ zero_ne_one
    (congrArg (fun z : K ↦ z.val.2) (hi (a₁ := fiber 0 1 0) (a₂ := fiber 0 1 1) rfl))

/-- Return from the stage to the action actually available in the game. -/
def action (n : ℕ) : Stage n → I := (scale n).symm

theorem action_chart (n : ℕ) (z : K) : action n (chart n z) = encode (width n) z :=
  (scale n).symm_apply_apply _

/-- The capped decoder, including unused signals, is exactly the second
coordinate of the topological colimit leg. -/
theorem reply_leg (n : ℕ) (x : Stage n) :
    reply (width n) (action n x) = ((system.topCocone.ι.app n x : K).val.2) := by
  obtain ⟨z, rfl⟩ := (chart n).surjective x
  change _ = ((chart n).symm (chart n z)).val.2
  rw [action_chart, reply_encode (width_pos n), Homeomorph.symm_apply_apply]

theorem compatible (n m : ℕ) (x : Stage n) :
    reply (width m) (action m (system.rescale n m x)) = reply (width n) (action n x) := by
  refine (reply_leg m _).trans (Eq.trans ?_ (reply_leg n x).symm)
  exact congrArg (fun z : K ↦ z.val.2) (system.decode_rescale n m x)

/-- The actual physical action is uniformly close to the metric cocone
leg at every signal, on or off the path. -/
theorem action_bound (n : ℕ) (x : Stage n) :
    dist (action n x) (projection.metricCocone.ι.app n x : I) ≤ (width n : ℝ) := by
  obtain ⟨z, rfl⟩ := (chart n).surjective x
  change dist _ ((chart n).symm (chart n z)).val.1 ≤ _
  rw [action_chart, Homeomorph.symm_apply_apply]
  exact moved _ _

end FullInterval

end MathEconLib.VanishingSignals
