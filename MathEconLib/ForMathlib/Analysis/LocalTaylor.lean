/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.Morse.Face
public import MathEconLib.ForMathlib.Analysis.QuadraticBounds
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# A quadratic bound on Taylor remainders

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

/-! Quadratic Taylor bound measured in the sum of the coordinate squares. -/
noncomputable section
namespace MathEconLib
open Finset Filter Topology
open scoped ContDiff
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem norm_sq_le (z : I → ℝ) : ‖z‖^2 ≤ sq z := by
  have hp := sq_pos z
  have hn : ‖z‖ ≤ Real.sqrt (sq z) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (single_le_sum (f := fun j => z j ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i))
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (Real.sq_sqrt hp)

/-- Coordinates of the derivative in the standard basis. -/
def gradient (V : (I → ℝ) → ℝ) (w : I → ℝ) (i : I) := fderiv ℝ V w (Pi.single i 1)

theorem local_taylor {V : (I → ℝ) → ℝ} (h : ContDiff ℝ ∞ V) (w : I → ℝ) :
    ∃ r L : ℝ, 0 < r ∧ 0 ≤ L ∧ ∀ z, ‖z‖ ≤ r →
      |V (w + z) - V w - tilt (gradient V w) z| ≤ L * sq z := by
  have dif : ContDiff ℝ 1 (fderiv ℝ V) := h.fderiv_right (by simp)
  obtain ⟨L, T, ht, lip⟩ := (dif.contDiffAt (x := w)).exists_lipschitzOnWith
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨r/2, L, half_pos hr, L.coe_nonneg, ?_⟩
  intro z hz
  have hsub : Metric.closedBall w ‖z‖ ⊆ T :=
    (Metric.closedBall_subset_ball (hz.trans_lt (half_lt_self hr))).trans sub
  have hm := Metric.mem_closedBall_self (x := w) (norm_nonneg z)
  have he : w + z ∈ Metric.closedBall w ‖z‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have bd (y) (hy : y ∈ Metric.closedBall w ‖z‖) :
      ‖fderiv ℝ V y - fderiv ℝ V w‖ ≤ L * ‖z‖ := by
    apply (lip.norm_sub_le (hsub hy) (hsub hm)).trans
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hy) L.coe_nonneg
  have mv := (convex_closedBall w ‖z‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun y _ => h.differentiable (by simp) y) bd hm he
  rw [Real.norm_eq_abs, add_sub_cancel_left, Morse.expand, mul_assoc, ← pow_two] at mv
  exact mv.trans (mul_le_mul_of_nonneg_left (norm_sq_le z) L.coe_nonneg)

end MathEconLib
