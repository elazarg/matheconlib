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
piecewise constant discount is a finite sum plus one fractional cell. -/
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
variable {ρ : ℝ} (D : Schedule ρ) {u v L x : ℝ}

/-- The balance is measured in units of L, an upper bound on |x|. -/
def advance (L u x : ℝ) := max 0 (u + x / L)

/-- Amount added by the lower barrier, in reward units. -/
def refund (L u x : ℝ) := L * (advance L u x - u) - x

theorem advance_nonneg (L u x : ℝ) : 0 ≤ advance L u x := le_max_left _ _

theorem advance_close (hL : 0 < L) (hu : 0 ≤ u) (hx : |x| ≤ L) :
    |advance L u x - u| ≤ 1 := by
  have hb : |x / L| ≤ 1 := by
    rwa [abs_div, abs_of_pos hL, div_le_iff₀ hL, one_mul]
  obtain ⟨hl, hr⟩ := abs_le.mp hb
  refine abs_le.mpr ⟨?_, ?_⟩
  · unfold advance
    linarith only [hl, le_max_right 0 (u + x / L)]
  · exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))

theorem refund_nonneg (hL : 0 < L) (u x : ℝ) : 0 ≤ refund L u x := by
  have h : x / L ≤ advance L u x - u := by
    rw [le_sub_iff_add_le, add_comm]
    exact le_max_right _ _
  rw [refund, sub_nonneg, mul_comm]
  exact (div_le_iff₀ hL).mp h

/-- Only steps from the initial cell can receive a positive refund. -/
theorem split_step (hL : 0 < L) (hu : 0 ≤ u) (hx : |x| ≤ L) :
    D.γ ⌊u⌋₊ * (L * (advance L u x - u)) =
      D.γ ⌊u⌋₊ * x + D.γ 0 * refund L u x := by
  by_cases hk : ⌊u⌋₊ = 0
  · rw [hk, refund]
    ring
  have h1 : (1 : ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have hlo : -1 ≤ x / L := (le_div_iff₀ hL).mpr (by linarith only [(abs_le.mp hx).1])
  have eq : L * (advance L u x - u) = x := by
    rw [advance, max_eq_right (by linarith only [h1, hlo, Nat.floor_le hu]),
      add_sub_cancel_left, mul_div_cancel₀ _ hL.ne']
  rw [refund, eq, sub_self, mul_zero, add_zero]

private theorem neighbors (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : |v - u| ≤ 1) :
    ⌊v⌋₊ = ⌊u⌋₊ ∨ ⌊v⌋₊ = ⌊u⌋₊ + 1 ∨ ⌊u⌋₊ = ⌊v⌋₊ + 1 := by
  obtain ⟨a, b⟩ := abs_sub_le_iff.mp hc
  have h₁ := Nat.floor_mono (show v ≤ u + 1 by linarith)
  have h₂ := Nat.floor_mono (show u ≤ v + 1 by linarith)
  rw [Nat.floor_add_one hu] at h₁
  rw [Nat.floor_add_one hv] at h₂
  omega

/-- Convert the one-sided adjacent modulus into a bound relative to
the current parameter, for either direction of travel. -/
theorem close {f : ℕ → ℝ} (hf : ∀ k, |f (k + 1) - f k| ≤ ρ * D.γ k)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : |v - u| ≤ 1) :
    |f ⌊v⌋₊ - f ⌊u⌋₊| ≤ 2 * ρ * D.γ ⌊u⌋₊ := by
  have hp := mul_nonneg D.nonneg (D.pos ⌊u⌋₊).le
  rcases neighbors hu hv hc with eq | eq | eq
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

theorem F_step (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : |v - u| ≤ 1) :
    D.γ ⌊u⌋₊ * (v - u) - 2 * ρ * D.γ ⌊u⌋₊ ≤ D.F v - D.F u := by
  have hg := D.close D.slow hu hv hc
  unfold F
  rcases neighbors hu hv hc with eq | eq | eq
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
