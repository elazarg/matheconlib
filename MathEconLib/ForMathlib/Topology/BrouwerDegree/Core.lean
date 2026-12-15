/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Topology.BrouwerDegree.Heinz
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Brouwer degree via smooth homotopy

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25012846).
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace MathEconLib.Brouwer

variable {n : ℕ}

/-- The bump function of Heinz's formula. -/
def bump (n : ℕ) : (Fin n → ℝ) → ℝ :=
  (⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : Fin n → ℝ)).normed volume

lemma contDiff_bump : ContDiff ℝ ∞ (bump n) :=
  ContDiffBump.contDiff_normed _

lemma integral_bump : ∫ x, bump n x = 1 :=
  ContDiffBump.integral_normed _

lemma bump_eq_zero {y : Fin n → ℝ} (hy : 1 / 2 ≤ ‖y‖) : bump n y = 0 := by
  have h := ContDiffBump.support_normed_eq
    (⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : Fin n → ℝ)) (μ := volume)
  rw [bump, ← Function.notMem_support, h]
  simpa using hy

/-- Heinz's integral `∫_Ω φ(F x) det DF(x) dx`. -/
def J (F : (Fin n → ℝ) → Fin n → ℝ) (Ω : Set (Fin n → ℝ)) : ℝ :=
  ∫ x in Ω, bump n (F x) * (fderiv ℝ F x).det

/-- **Smooth homotopy invariance** of Heinz's integral. -/
theorem J_homotopy {H : ℝ × (Fin n → ℝ) → Fin n → ℝ} (hH : ContDiff ℝ ∞ H)
    {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hfr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, 1 ≤ ‖H (t, x)‖) :
    J (fun x => H (0, x)) Ω = J (fun x => H (1, x)) Ω :=
  BrouwerDegree.Heinz.J_homotopy
    ⟨bump n, contDiff_bump, fun h ↦ bump_eq_zero h⟩ hH hΩ hb hfr

end MathEconLib.Brouwer
