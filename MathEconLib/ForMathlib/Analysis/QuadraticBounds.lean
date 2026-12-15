/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.FiniteDimensionalImports

/-!
# Quadratic Bounds

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

noncomputable section
namespace MathEconLib
open Finset
variable {I : Type} [Fintype I]

/-- Squared Euclidean length. -/
def sq (u : I → ℝ) : ℝ := ∑ i, u i ^ 2
/-- Linear perturbation with coefficients `p`. -/
def tilt (p u : I → ℝ) : ℝ := ∑ i, p i * u i
/-- Quadratic correction plus a linear perturbation. -/
def quad (c : ℝ) (p u : I → ℝ) : ℝ := c * sq u + tilt p u

theorem sq_step (u v : I → ℝ) :
    sq v = sq u + 2 * tilt u (fun i => v i - u i) +
      sq (fun i => v i - u i) := by
  simp only [sq,tilt,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem sq_bound {u : I → ℝ} {R : ℝ} (h : ∀ i, |u i| ≤ R) :
    sq u ≤ Fintype.card I * R^2 := by
  have hn := sum_le_sum (s := univ) (f := fun i => u i ^ 2) (g := fun _ => R^2)
    (fun i _ => sq_le_sq.mpr ((h i).trans (le_abs_self R)))
  simpa only [sq,sum_const,card_univ,nsmul_eq_mul] using hn

theorem sq_pos (u : I → ℝ) : 0 ≤ sq u := sum_nonneg fun _ _ => sq_nonneg _

theorem sq_eq_zero {u : I → ℝ} (h : sq u ≤ 0) : u = 0 := by
  funext i
  have hi : u i ^ 2 ≤ 0 :=
    (single_le_sum (f := fun j => u j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans h
  exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))

/-- A finite nonempty menu of bounded vectors admits strictly positive weights
selecting a unique vector. Translate to the open positive orthant and use the
radius vector at a farthest point as the normal of a supporting hyperplane. -/
theorem exists_positive_exposure {S : Type*} {H : Finset S} (hne : H.Nonempty)
    {m : S → I → ℝ} {R : ℝ} (bound : ∀ s ∈ H, ∀ i, |m s i| ≤ R) :
    ∃ s ∈ H, ∃ l : I → ℝ, (∀ i, 0 < l i) ∧
      ∀ t ∈ H, m t ≠ m s → tilt l (m t - m s) < 0 := by
  let f (t : S) (i : I) := m t i + R + 1
  obtain ⟨s, hs, far⟩ := H.exists_max_image (fun t => sq (f t)) hne
  refine ⟨s, hs, f s, fun i => by unfold f; linarith [(abs_le.mp (bound s hs i)).1],
    fun t ht neq => ?_⟩
  have step := sq_step (f s) (f t)
  rw [show (fun i => f t i - f s i) = m t - m s by
    funext i; simp [f]] at step
  by_contra! h
  exact neq (sub_eq_zero.mp (sq_eq_zero (by linarith only [step, far t ht, h])))

/-- A positive linear functional can expose a single vector while strictly
separating it from any benchmark beaten in at least one coordinate. -/
theorem exists_positive_exposure_above {S : Type*} {H : Finset S}
    {m : S → I → ℝ} {R : ℝ} (bound : ∀ s ∈ H, ∀ i, |m s i| ≤ R)
    {b : I → ℝ} {s : S} (hs : s ∈ H) {k : I} (hk : b k < m s k) :
    ∃ u ∈ H, ∃ l : I → ℝ, (∀ i, 0 < l i) ∧ tilt l (b - m u) < 0 ∧
      ∀ t ∈ H, m t ≠ m u → tilt l (m t - m u) < 0 := by
  classical
  let f (v : I → ℝ) (i : I) := v i + R + 1
  obtain ⟨z,hz,large⟩ := exists_gt (max 0 (sq (f b) / (m s k - b k))) |>.imp
    (fun _ h => max_lt_iff.mp h)
  let F (v : I → ℝ) := sq (f v) + 2 * z * v k
  have better : F b < F (m s) := by
    unfold F
    have gap := (div_lt_iff₀ (sub_pos.mpr hk)).mp large
    nlinarith only [gap, sq_pos (f (m s)), mul_pos hz (sub_pos.mpr hk)]
  obtain ⟨u,hu,far⟩ := H.exists_max_image (fun t => F (m t)) ⟨s,hs⟩
  let l := fun i => f (m u) i + if i = k then z else 0
  have strict (v : I → ℝ) (low : F v ≤ F (m u)) (ne : v ≠ m u) : tilt l (v - m u) < 0 := by
    have step := sq_step (f (m u)) (f v)
    rw [show (fun i => f v i - f (m u) i) = v - m u by funext i; simp [f]] at step
    rw [show tilt l (v - m u) = tilt (f (m u)) (v - m u) + z * (v k - m u k) by
      simp [tilt,l,add_mul,sum_add_distrib,ite_mul]]
    by_contra! h
    unfold F at low
    exact ne (sub_eq_zero.mp (sq_eq_zero (by linarith only [step,low,h])))
  have lower := better.trans_le (far s hs)
  refine ⟨u,hu,l,fun i => ?_,strict b lower.le (fun h => lower.ne (congrArg F h)),
    fun t ht => strict _ (far t ht)⟩
  exact add_pos_of_pos_of_nonneg (by unfold f; linarith [(abs_le.mp (bound u hu i)).1])
    (by split <;> first | exact hz.le | exact le_rfl)

theorem quad_lower {c : ℝ} (hc : 0 < c) {p : I → ℝ} (hp : ∀ i, |p i| ≤ c) (u : I → ℝ) :
    -(Fintype.card I : ℝ) * c ≤ quad c p u := by
  simp only [quad, sq, tilt, mul_sum, ← sum_add_distrib]
  calc
    _ = ∑ _i : I, -c := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      have hu : |u i| ≤ (u i)^2 + 1 := by
        nlinarith [sq_nonneg (|u i| - 1), sq_abs (u i), abs_nonneg (u i)]
      have he := (neg_le_abs (p i * u i)).trans ((abs_mul _ _).le.trans
        (mul_le_mul (hp i) hu (abs_nonneg _) hc.le))
      linarith

theorem quad_upper {c B : ℝ} (hc : 0 < c) {p u : I → ℝ} (hp : ∀ i, |p i| ≤ c)
    (hu : ∀ i, |u i| ≤ B) :
    quad c p u ≤ Fintype.card I * (c * (B^2 + B)) := by
  simp only [quad, sq, tilt, mul_sum, ← sum_add_distrib]
  calc
    _ ≤ ∑ _i : I, c * (B^2 + B) := by
      apply sum_le_sum
      intro i _
      rw [mul_add]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ hc.le) ?_
      · nlinarith [sq_abs (u i), abs_nonneg (u i), hu i]
      · exact (le_abs_self _).trans ((abs_mul _ _).le.trans
          (mul_le_mul (hp i) (hu i) (abs_nonneg _) hc.le))
    _ = _ := by simp

end MathEconLib
