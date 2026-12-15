/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.FiniteDimensionalImports

/-!
# From long averages to patient discounted sums

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

/-! Uniform passage from finite-horizon averages to normalized discounted payoffs. -/

open Finset

namespace MathEconLib
noncomputable section

/-- The average over the first `n` dates, starting at zero. -/
def avg (u : ℕ → ℝ) (n : ℕ) : ℝ := (∑ t ∈ range n, u t) / n

/-- The normalized geometric sum. A smaller `q` puts more weight on later dates. -/
def disc (u : ℕ → ℝ) (q : ℝ) : ℝ := ∑' t : ℕ, q * (1 - q)^t * u t

private theorem hasSum_const (c : ℝ) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1) :
    HasSum (fun t : ℕ => q * (1 - q)^t * c) c := by
  have hg := hasSum_geometric_of_lt_one (sub_nonneg.mpr hq') (sub_lt_self 1 hq)
  simpa only [sub_sub_cancel, mul_inv_cancel₀ hq.ne', one_mul] using
    (hg.mul_left q).mul_right c

theorem disc_const (c : ℝ) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1) :
    disc (fun _ => c) q = c :=
  (hasSum_const c hq hq').tsum_eq

private theorem hasSum_disc {u : ℕ → ℝ} {B q : ℝ}
    (hu : ∀ t, |u t| ≤ B) (hq : 0 < q) (hq' : q ≤ 1) :
    HasSum (fun t : ℕ => q * (1 - q)^t * u t) (disc u q) := by
  apply Summable.hasSum
  apply Summable.of_abs
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_
    (hasSum_const B hq hq').summable
  intro t
  have hw := mul_nonneg hq.le (pow_nonneg (sub_nonneg.mpr hq') t)
  rw [abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (hu t) hw

/-- Sum by parts, retaining the nonnegative contribution of the unused prefix bound. -/
private theorem weighted_prefix {f : ℕ → ℝ} {C q : ℝ}
    (h : ∀ n : ℕ, ∑ t ∈ range n, f t ≤ C) (hq : 0 < q) (hq' : q ≤ 1) (n : ℕ) :
    ∑ t ∈ range n, q * (1 - q)^t * f t ≤ q * C := by
  have hw (k : ℕ) := mul_nonneg hq.le (pow_nonneg (sub_nonneg.mpr hq') k)
  have aux (k : ℕ) :
      (∑ t ∈ range k, q * (1 - q)^t * f t) +
        q * (1 - q)^k * (C - ∑ t ∈ range k, f t) ≤ q * C := by
    induction k with
    | zero => simp
    | succ k ih =>
      have step := mul_nonneg (mul_nonneg (hw k) hq.le) (sub_nonneg.mpr (h (k + 1)))
      rw [sum_range_succ] at step
      rw [sum_range_succ, sum_range_succ, pow_succ]
      linarith only [ih, step]
  exact (le_add_of_nonneg_right (mul_nonneg (hw n) (sub_nonneg.mpr (h n)))).trans (aux n)

/-- The discount threshold depends only on the common bound, horizon and tolerance. -/
theorem abel {B : ℝ} (hB : 0 ≤ B) (N : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ 1 ∧ ∀ (u v : ℕ → ℝ),
      (∀ t, |u t| ≤ B) → (∀ t, |v t| ≤ B) →
      (∀ n ≥ N, avg u n ≤ avg v n + e) →
      ∀ q : ℝ, 0 < q → q ≤ q₀ → disc u q ≤ disc v q + 2 * e := by
  let C : ℝ := N * (2 * B)
  have hC : 0 ≤ C := by unfold C; positivity
  have hp : 0 < C + 1 := by positivity
  refine ⟨min 1 (e / (C + 1)), lt_min zero_lt_one (div_pos he hp), min_le_left _ _, ?_⟩
  intro u v hu hv hav q hq hq₀
  have hq' := hq₀.trans (min_le_left _ _)
  have hsmall := (le_div_iff₀ hp).mp (hq₀.trans (min_le_right _ _))
  have pref (n : ℕ) : ∑ t ∈ range n, (u t - v t - e) ≤ C := by
    by_cases hn : N ≤ n
    · by_cases hz : n = 0
      · simpa [hz] using hC
      have hn' : 0 < (n : ℝ) := by positivity
      have ha := hav n hn
      unfold avg at ha
      rw [div_add' _ _ _ hn'.ne', div_le_div_iff_of_pos_right hn'] at ha
      rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      linarith only [ha, hC]
    · calc
        _ ≤ ∑ _t ∈ range n, (2 * B) := by
          apply sum_le_sum
          intro t _
          linarith only [(abs_le.mp (hu t)).2, (abs_le.mp (hv t)).1, he]
        _ = (n : ℝ) * (2 * B) := by rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ C := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_not_ge hn)) (by positivity)
  have hs := ((hasSum_disc hu hq hq').sub (hasSum_disc hv hq hq')).sub
    (hasSum_const e hq hq')
  have bound : disc u q - disc v q - e ≤ q * C := by
    refine le_of_tendsto' hs.tendsto_sum_nat fun n => ?_
    simpa only [mul_sub] using weighted_prefix pref hq hq' n
  linarith only [bound, hsmall, hq]

end
theorem avg_constant (c : ℝ) {n : ℕ} (hn : 0 < n) :
    avg (fun _ => c) n = c := by
  rw [avg, sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀]
  exact_mod_cast hn.ne'

theorem avg_bound {u : ℕ → ℝ} {B : ℝ} (hb : ∀ t, |u t| ≤ B)
    {n : ℕ} (hn : 0 < n) : |avg u n| ≤ B := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [avg, abs_div, abs_of_pos pos, div_le_iff₀ pos, mul_comm B]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    (sum_le_sum (s := range n) (fun t _ => hb t))

end MathEconLib
