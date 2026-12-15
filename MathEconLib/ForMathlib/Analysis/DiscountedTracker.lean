/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.FiniteDimensionalImports

/-!
# Arithmetic of a decreasing discount schedule

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

/-! Arithmetic of the discount schedule in weighted exits §1.

Scale the running balance by the largest possible one-stage increment.
A step then crosses at most one integer, and the primitive of the
piecewise constant discount is a finite sum plus one fractional cell.
For a negative balance, the natural-number floor stays at zero, so
the primitive continues to the left with its initial slope. -/
noncomputable section
namespace MathEconLib
open Finset

/-- Step sizes with total mass bounded by `ρ`. -/
structure Schedule (ρ : ℝ) where
  /-- Step size at each integer time. -/
  γ : ℕ → ℝ
  pos : ∀ k, 0 < γ k
  sums : ∀ n, ∑ k ∈ range n, γ k ≤ ρ
  slow : ∀ k, |γ (k + 1) - γ k| ≤ ρ * γ k
  small : ρ ≤ 1 / 2
  nonneg : 0 ≤ ρ

namespace Schedule
variable {ρ : ℝ} (D : Schedule ρ) {u v : ℝ}

private theorem neighbors (hc : |v - u| ≤ 1) :
    ⌊v⌋₊ = ⌊u⌋₊ ∨ 0 ≤ v ∧ (⌊v⌋₊ = ⌊u⌋₊ + 1 ∨ ⌊u⌋₊ = ⌊v⌋₊ + 1) := by
  obtain ⟨a, b⟩ := abs_sub_le_iff.mp hc
  by_cases h : 0 ≤ u ∧ 0 ≤ v
  · have h₁ := Nat.floor_mono (show v ≤ u + 1 by linarith)
    have h₂ := Nat.floor_mono (show u ≤ v + 1 by linarith)
    rw [Nat.floor_add_one h.1] at h₁
    rw [Nat.floor_add_one h.2] at h₂
    exact or_iff_not_imp_left.mpr fun hn => ⟨h.2, by omega⟩
  push Not at h
  exact Or.inl ((Nat.floor_eq_zero.mpr (show v < 1 by grind)).trans
    (Nat.floor_eq_zero.mpr (show u < 1 by grind)).symm)

/-- Convert the one-sided adjacent modulus into a bound relative to
the current parameter, for either direction of travel. -/
theorem close {f : ℕ → ℝ} (hf : ∀ k, |f (k + 1) - f k| ≤ ρ * D.γ k)
    (hc : |v - u| ≤ 1) :
    |f ⌊v⌋₊ - f ⌊u⌋₊| ≤ 2 * ρ * D.γ ⌊u⌋₊ := by
  have hp := mul_nonneg D.nonneg (D.pos ⌊u⌋₊).le
  rcases neighbors hc with eq | ⟨hv, eq | eq⟩
  · rw [eq, sub_self, abs_zero]
    linarith
  · rw [eq]
    linarith only [hf ⌊u⌋₊, hp]
  · have hb := mul_le_mul_of_nonneg_right D.small (D.pos ⌊v⌋₊).le
    have hg : D.γ ⌊v⌋₊ ≤ 2 * D.γ ⌊u⌋₊ := by
      rw [eq]
      linarith only [hb, (abs_le.mp (D.slow ⌊v⌋₊)).1]
    rw [abs_sub_comm]
    have aux := hf ⌊v⌋₊
    rw [← eq] at aux
    linarith only [aux, mul_le_mul_of_nonneg_left hg D.nonneg]

/-- Piecewise linear interpolation of cumulative step sizes. -/
def F (u : ℝ) := (∑ j ∈ range ⌊u⌋₊, D.γ j) + (u - ⌊u⌋₊) * D.γ ⌊u⌋₊

@[simp] theorem F_zero : D.F 0 = 0 := by simp [F]

theorem F_left (hu : u ≤ 0) : D.F u = u * D.γ 0 := by
  simp [F, Nat.floor_eq_zero.mpr (hu.trans_lt zero_lt_one)]

theorem F_bound (u : ℝ) : D.F u ≤ ρ := by
  have hs := D.sums (⌊u⌋₊ + 1)
  rw [sum_range_succ] at hs
  refine le_trans (add_le_add le_rfl ?_) hs
  exact mul_le_of_le_one_left (D.pos _).le (by linarith only [Nat.lt_floor_add_one u])

private theorem weighted_lower {r t M : ℝ} (h : |t| ≤ M) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    -M ≤ r * t := by
  apply neg_le_of_abs_le
  rw [abs_mul, abs_of_nonneg hr]
  exact (mul_le_of_le_one_left (abs_nonneg _) hr').trans h

theorem F_step (hc : |v - u| ≤ 1) :
    D.γ ⌊u⌋₊ * (v - u) - 2 * ρ * D.γ ⌊u⌋₊ ≤ D.F v - D.F u := by
  have hg := D.close D.slow hc
  unfold F
  rcases neighbors hc with eq | ⟨hv, eq | eq⟩
  · rw [eq]
    linarith only [mul_nonneg D.nonneg (D.pos ⌊u⌋₊).le]
  · have h := weighted_lower (r := v - ⌊v⌋₊) hg (sub_nonneg.mpr (Nat.floor_le hv))
      (by linarith only [Nat.lt_floor_add_one v])
    rw [eq, Nat.cast_add, Nat.cast_one] at h
    rw [eq, sum_range_succ, Nat.cast_add, Nat.cast_one]
    linarith only [h]
  · rw [abs_sub_comm] at hg
    have hr : 0 ≤ (⌊u⌋₊ : ℝ) - v := by
      rw [eq, Nat.cast_add, Nat.cast_one]
      linarith only [Nat.lt_floor_add_one v]
    have hr' : (⌊u⌋₊ : ℝ) - v ≤ 1 := by
      rw [eq, Nat.cast_add, Nat.cast_one]
      linarith only [Nat.floor_le hv]
    have h := weighted_lower hg hr hr'
    rw [eq, Nat.cast_add, Nat.cast_one] at h
    rw [eq, sum_range_succ, Nat.cast_add, Nat.cast_one]
    linarith only [h]

end Schedule
end MathEconLib
