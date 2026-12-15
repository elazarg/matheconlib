/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.Morse.Generic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.Ring

/-!
# Morse Face

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

noncomputable section
namespace MathEconLib.Morse
open Filter Set Topology
open scoped ContDiff
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "E" => I → ℝ

/-- The linear functional with coefficients p. -/
def linear (p : E) : (E) →L[ℝ] ℝ := ∑ i, p i • ContinuousLinearMap.proj i

omit [DecidableEq I] in
@[simp] theorem linear_apply (p x : E) : linear p x = ∑ i, p i * x i := by
  simp [linear]

theorem linear_single (p : E) (i : I) : linear p (Pi.single i 1) = p i := by
  simp [Pi.single_apply]

theorem linear_injective : Function.Injective (linear (I := I)) := by
  intro p q he
  funext i
  exact (linear_single p i).symm.trans ((DFunLike.congr_fun he _).trans (linear_single q i))

theorem expand (L : (E) →L[ℝ] ℝ) (x : E) :
    L x = ∑ i, L (Pi.single i 1) * x i := by
  calc
    _ = L (∑ i, Pi.single i (x i)) := congrArg L (Finset.univ_sum_single x).symm
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have h : (Pi.single i (x i) : E) = x i • (Pi.single i 1 : E) := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [h, map_smul, smul_eq_mul, mul_comm]

/-- Every state uses the same p. -/
def tilt (U : (E) → ℝ) (p x : E) : ℝ := U x + ∑ i, p i * x i

omit [DecidableEq I] in
theorem tilt_smooth {U : (E) → ℝ} (h : ContDiff ℝ ∞ U) (p : E) :
    ContDiff ℝ ∞ (tilt U p) := by
  unfold tilt
  simpa only [linear_apply] using h.add (linear p).contDiff

omit [DecidableEq I] in
theorem tilt_fderiv {U : (E) → ℝ} (h : ContDiff ℝ ∞ U) (p x : E) :
    fderiv ℝ (tilt U p) x = fderiv ℝ U x + linear p := by
  have he : tilt U p = U + (linear p : (E) → ℝ) := by
    funext y
    simp [tilt]
  rw [he, fderiv_add (h.differentiable (by simp) x)
    ((linear p).differentiableAt), (linear p).hasFDerivAt.fderiv]

omit [DecidableEq I] in
theorem tilt_hessian {U : (E) → ℝ} (h : ContDiff ℝ ∞ U) (p x : E) :
    fderiv ℝ (fderiv ℝ (tilt U p)) x = fderiv ℝ (fderiv ℝ U) x := by
  rw [show fderiv ℝ (tilt U p) = fun z => fderiv ℝ U z + linear p from
    funext (tilt_fderiv h p), fderiv_add_const]

/-- Vanishing of all partial derivatives in the free coordinates. -/
def Critical (V : (E) → ℝ) (a : Finset I) (x : E) : Prop :=
  ∀ i ∈ a, fderiv ℝ V x (Pi.single i 1) = 0

/-- Trivial kernel of the Hessian on the tangent space to the face. -/
def Nondegenerate (V : (E) → ℝ) (a : Finset I) (x : E) : Prop :=
  ∀ d : E, (∀ i, i ∉ a → d i = 0) →
    (∀ i ∈ a, fderiv ℝ (fderiv ℝ V) x d (Pi.single i 1) = 0) → d = 0

/-- Free coordinates vary and all others are set equal to b. -/
def label (a : Finset I) (b x : E) : E := fun i => if i ∈ a then x i else b i

/-- Projection onto the directions parallel to a coordinate face. -/
def tangent (a : Finset I) : (E) →L[ℝ] (E) :=
  ContinuousLinearMap.pi fun i => if i ∈ a then ContinuousLinearMap.proj i else 0

omit [Fintype I] in
@[simp] theorem tangent_apply (a : Finset I) (h : E) (i : I) :
    tangent a h i = if i ∈ a then h i else 0 := by
  by_cases hi : i ∈ a <;> simp [tangent, hi]

theorem label_diff (a : Finset I) (b x : E) : HasFDerivAt (label a b) (tangent a) x := by
  unfold label tangent
  apply hasFDerivAt_pi.mpr
  intro i
  by_cases hi : i ∈ a
  · simpa only [hi, ite_true] using hasFDerivAt_apply (𝕜 := ℝ) i x
  · simpa only [hi, ite_false] using hasFDerivAt_const (𝕜 := ℝ) (b i) x

theorem label_smooth (a : Finset I) (b : E) : ContDiff ℝ 1 (label a b) := by
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i ∈ a
  · simp only [label, hi, ite_true]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).contDiff
  · simp only [label, hi, ite_false]
    exact contDiff_const

/-- The parameter map on the ambient space equals the negative tangent
gradient on free coordinates and the identity on the others. -/
def parameter (U : (E) → ℝ) (a : Finset I) (b x : E) : E :=
  fun i => if i ∈ a then -fderiv ℝ U (label a b x) (Pi.single i 1) else x i

omit [DecidableEq I] in
theorem gradient_smooth {U : (E) → ℝ} (h : ContDiff ℝ ∞ U) :
    ContDiff ℝ 1 (fderiv ℝ U) :=
  h.fderiv_right (by simp)

theorem parameter_smooth {U : (E) → ℝ} (h : ContDiff ℝ ∞ U) (a : Finset I) (b : E) :
    ContDiff ℝ 1 (parameter U a b) := by
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i ∈ a
  · simp only [parameter, hi, ite_true]
    exact (((gradient_smooth h).comp (label_smooth a b)).clm_apply contDiff_const).neg
  · simp only [parameter, hi, ite_false]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).contDiff

theorem parameter_deriv {U : (E) → ℝ} (h : ContDiff ℝ ∞ U) (a : Finset I) (b x d : E)
    (i : I) :
    fderiv ℝ (parameter U a b) x d i =
      if i ∈ a then -fderiv ℝ (fderiv ℝ U) (label a b x) (tangent a d) (Pi.single i 1)
      else d i := by
  have hd := (parameter_smooth h a b).differentiable one_ne_zero x
  have he := DFunLike.congr_fun (fderiv_apply hd i) d
  change _ = fderiv ℝ (parameter U a b) x d i at he
  rw [← he]
  by_cases hi : i ∈ a
  · have h₁ := ((gradient_smooth h).differentiable one_ne_zero (label a b x)).hasFDerivAt
    have h₂ := (h₁.comp x (label_diff a b x)).clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) (Pi.single i 1 : E) x)
    have h₃ : HasFDerivAt (fun y => parameter U a b y i)
        (-(fderiv ℝ U (label a b x) ∘L (0 : (E) →L[ℝ] (E)) +
          ((fderiv ℝ (fderiv ℝ U) (label a b x)).comp (tangent a)).flip (Pi.single i 1))) x := by
      simp only [parameter, hi, ite_true]
      exact h₂.neg
    rw [h₃.fderiv, ite_eq_left hi]
    simp
  · simp only [parameter, hi, ite_false, (hasFDerivAt_apply (𝕜 := ℝ) i x).fderiv]
    rfl

theorem regular_nondegenerate {U : (E) → ℝ} (h : ContDiff ℝ ∞ U)
    (a : Finset I) (b x p : E) (hd : (fderiv ℝ (parameter U a b) x).det ≠ 0) :
    Nondegenerate (tilt U p) a (label a b x) := by
  intro d ht hz
  have he : tangent a d = d := by
    funext j
    by_cases hj : j ∈ a <;> simp [hj, ht]
  have h0 : fderiv ℝ (parameter U a b) x d = 0 := by
    funext j
    rw [parameter_deriv h, he]
    by_cases hj : j ∈ a
    · have h' := hz j hj
      rw [tilt_hessian h] at h'
      simp [hj, h']
    · simp [hj, ht]
  let e := (fderiv ℝ (parameter U a b) x).toContinuousLinearEquivOfDetNeZero hd
  apply e.injective
  rw [map_zero]
  exact h0

/-- The perturbed height evaluated on the critical graph. -/
def height (U : (E) → ℝ) (a : Finset I) (b x : E) :=
  tilt U (parameter U a b x) (label a b x)

/-- Differentiating the critical height leaves only its label paired with the
parameter variation. The other derivative terms cancel by stationarity. -/
theorem height_deriv {U : (E) → ℝ} (h : ContDiff ℝ ∞ U) (a : Finset I) (b x : E) :
    HasFDerivAt (height U a b)
      ((linear (label a b x)).comp (fderiv ℝ (parameter U a b) x)) x := by
  let F := parameter U a b
  let V := label a b
  let P (i : I) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i)
  have h₁ := (h.differentiable (by simp) (V x)).hasFDerivAt.comp x (label_diff a b x)
  have h₂ (i : I) : HasFDerivAt (fun z => F z i * V z i)
      (F x i • ((P i).comp (tangent a)) + V x i • ((P i).comp (fderiv ℝ F x))) x :=
    (((P i).hasFDerivAt.comp x
      ((parameter_smooth h a b).differentiable one_ne_zero x).hasFDerivAt).mul
      ((P i).hasFDerivAt.comp x (label_diff a b x)))
  have h₃ := h₁.add (HasFDerivAt.fun_sum (u := Finset.univ) (A := fun i z => F z i * V z i)
    (fun i _ => h₂ i))
  have he : (fderiv ℝ U (V x)).comp (tangent a) +
      (∑ i, (F x i • ((P i).comp (tangent a)) + V x i • ((P i).comp (fderiv ℝ F x)))) =
      (linear (V x)).comp (fderiv ℝ F x) := by
    ext d
    simp only [add_apply, ContinuousLinearMap.comp_apply, sum_apply,
      smul_apply, smul_eq_mul, linear_apply]
    rw [expand (fderiv ℝ U (V x)), ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ a
    · simp [P, F, V, parameter, hi]
    · simp [P, hi]
  rw [he] at h₃
  exact h₃

theorem critical_parameter {U : (E) → ℝ} (h : ContDiff ℝ ∞ U)
    {a : Finset I} {b x p : E} (hb : ∀ i, i ∉ a → x i = b i)
    (hc : Critical (tilt U p) a x) :
    label a b (label a p x) = x ∧ parameter U a b (label a p x) = p := by
  have he : label a b (label a p x) = x := by
    funext j
    by_cases hj : j ∈ a <;> simp [label, hj, hb]
  refine ⟨he, ?_⟩
  funext j
  rw [parameter, he]
  by_cases hj : j ∈ a
  · have hh := hc j hj
    rw [tilt_fderiv h, add_apply, linear_single] at hh
    simp only [hj, ite_true]
    exact (neg_eq_of_add_eq_zero_right hh)
  · simp [label, hj]

end MathEconLib.Morse
