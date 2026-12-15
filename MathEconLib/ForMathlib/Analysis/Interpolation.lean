/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Continuous real interpolation

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

noncomputable section
namespace MathEconLib
/-- Linear transition from zero at `r` to one at `2*r`, for positive `r`. -/
def ramp (r e : ℝ) : ℝ := max 0 (min 1 (e/r-1))

theorem ramp_mem (r e : ℝ) : ramp r e ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem ramp_zero {r e : ℝ} (hr : 0 < r) (he : e ≤ r) : ramp r e = 0 :=
  max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr ((div_le_one hr).mpr he)))

theorem ramp_one {r e : ℝ} (hr : 0 < r) (he : 2 * r ≤ e) : ramp r e = 1 := by
  have t := (le_div_iff₀ hr).mpr he
  rw [ramp,min_eq_left (by linarith),max_eq_right zero_le_one]

/-- Affine interpolation with weight `z` on the second endpoint. -/
def interp (z a b : ℝ) : ℝ := (1-z)*a + z*b

theorem interp_zero (a b : ℝ) : interp 0 a b = a := by simp [interp]
theorem interp_one (a b : ℝ) : interp 1 a b = b := by simp [interp]
theorem interp_self (z a : ℝ) : interp z a a = a := by unfold interp; ring

theorem interp_le {z a b c : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (ha : a ≤ c) (hb : b ≤ c) :
    interp z a b ≤ c := by
  calc
    _ ≤ interp z c c := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hz.2))
      (mul_le_mul_of_nonneg_left hb hz.1)
    _ = _ := interp_self _ _

theorem le_interp {z a b c : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (ha : c ≤ a) (hb : c ≤ b) :
    c ≤ interp z a b := by
  calc
    _ = interp z c c := (interp_self _ _).symm
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hz.2))
      (mul_le_mul_of_nonneg_left hb hz.1)

variable {P : Type*} [TopologicalSpace P]
theorem cont_ramp {r e : P → ℝ} (hr : Continuous r) (he : Continuous e) (h : ∀ v, 0 < r v) :
    Continuous (fun v => ramp (r v) (e v)) :=
  continuous_const.max (continuous_const.min
    ((he.div hr (fun v => (h v).ne')).sub continuous_const))

theorem cont_interp {r a b : P → ℝ} (hr : Continuous r) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun v => interp (r v) (a v) (b v)) :=
  ((continuous_const.sub hr).mul ha).add (hr.mul hb)

end MathEconLib
