/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Topology.BrouwerDegree.Degree

/-!
# Block diagonal linear maps

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

/-! Block diagonal determinants for a finite product of spaces of
possibly different dimensions. Split off a single coordinate and use
invariance of determinant under change of basis. -/
noncomputable section
namespace MathEconLib.BrouwerDegree
open Finset
open scoped Classical ContDiff
variable {J : Type} [Fintype J] {d : J → ℕ}

/-- Finite product of real coordinate spaces with variable block size. -/
abbrev Blocks (d : J → ℕ) := ∀ j, Vec (d j)

private def applyBlocks (f : ∀ j, Vec (d j) →ₗ[ℝ] Vec (d j)) (t : Finset J) :
    Blocks d →ₗ[ℝ] Blocks d :=
  LinearMap.pi fun j => (if j ∈ t then f j else LinearMap.id).comp (LinearMap.proj j)

omit [Fintype J] in
private theorem component (f : ∀ j, Vec (d j) →ₗ[ℝ] Vec (d j)) (t : Finset J)
    (x : Blocks d) (j : J) :
    applyBlocks f t x j = if j ∈ t then f j (x j) else x j := by
  simp only [applyBlocks, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  split <;> rfl

private def splitAt (d : J → ℕ) (j : J) :
    Blocks d ≃ₗ[ℝ] Vec (d j) × (∀ k : {k // k ≠ j}, Vec (d k)) where
  toEquiv := Equiv.piSplitAt j (fun i => Vec (d i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem det_one_block (f : ∀ j, Vec (d j) →ₗ[ℝ] Vec (d j)) (j : J) :
    (applyBlocks f {j}).det = (f j).det := by
  let e := splitAt d j
  have eq : e.toLinearMap.comp ((applyBlocks f {j}).comp e.symm.toLinearMap) =
      LinearMap.prodMap (f j) LinearMap.id := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    change e (applyBlocks f {j} (e.symm (e y))) = _
    rw [e.symm_apply_apply]
    apply Prod.ext
    · change applyBlocks f {j} y j = f j (y j)
      simp [component]
    · funext k
      change applyBlocks f {j} y k.val = y k.val
      simp [component, k.property]
  rw [← LinearMap.det_conj _ e, eq, LinearMap.det_prodMap, LinearMap.det_id, mul_one]

private theorem det_blocks (f : ∀ j, Vec (d j) →ₗ[ℝ] Vec (d j)) (t : Finset J) :
    (applyBlocks f t).det = ∏ j ∈ t, (f j).det := by
  induction t using Finset.induction_on with
  | empty =>
    have eq : applyBlocks f ∅ = LinearMap.id := by
      apply LinearMap.ext
      intro x
      funext k
      simp [component]
    rw [eq, LinearMap.det_id, prod_empty]
  | @insert j t hj ih =>
    have eq : applyBlocks f (insert j t) = (applyBlocks f {j}).comp (applyBlocks f t) := by
      apply LinearMap.ext
      intro x
      funext k
      by_cases hk : k = j
      · subst k
        simp [component, hj]
      · simp [component, hk]
    rw [eq, LinearMap.det_comp, det_one_block, ih, prod_insert hj]

/-- Map acting independently on each block. -/
def productMap (f : ∀ j, Vec (d j) → Vec (d j)) (x : Blocks d) : Blocks d :=
  fun j => f j (x j)

theorem product_smooth {f : ∀ j, Vec (d j) → Vec (d j)}
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) : ContDiff ℝ ∞ (productMap f) :=
  contDiff_pi.mpr fun j => (hf j).comp (contDiff_apply ℝ (fun j => Vec (d j)) j)

theorem product_det {f : ∀ j, Vec (d j) → Vec (d j)} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (x : Blocks d) :
    (fderiv ℝ (productMap f) x).det = ∏ j, (fderiv ℝ (f j) (x j)).det := by
  let L (j : J) := fderiv ℝ (f j) (x j)
  have he : fderiv ℝ (productMap f) x = ContinuousLinearMap.pi
      (fun j => (L j).comp (ContinuousLinearMap.proj j)) := by
    apply HasFDerivAt.fderiv
    exact hasFDerivAt_pi.mpr fun j =>
      (((hf j).differentiable (by simp) (x j)).hasFDerivAt.comp x (hasFDerivAt_apply j x))
  have eq : (fderiv ℝ (productMap f) x).toLinearMap =
      applyBlocks (fun j => (L j).toLinearMap) univ := by
    rw [he]
    apply LinearMap.ext
    intro y
    funext j
    rw [component, ite_eq_left (mem_univ _)]
    rfl
  rw [ContinuousLinearMap.det, eq, det_blocks]

end MathEconLib.BrouwerDegree
