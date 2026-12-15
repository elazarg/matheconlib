/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.ForMathlib.Analysis.QuadraticBounds
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Analysis.Convex.Cone.Extension

/-!
# A common target for signed linear objectives

For each alternative `x`, the possible adjustments `D x f` are linear in a shared
parameter `f`. Consider affine functions of rewards that dominate some adjusted,
nonnegatively weighted surplus. They form a cone containing no negative constant.
Extend evaluation of constants to a positive functional on this cone. Its values
on coordinate functions give the target.
-/

@[expose] public section

namespace MathEconLib
open Finset

/-- Turn a lower guarantee against nonnegative prices into a target for all signed prices. -/
theorem target_of_no_loss {X F : Type*} {I : Type} [Fintype I]
    [AddCommGroup F] [Module ℝ F] (r : X → I → ℝ) (D : X → F →ₗ[ℝ] ℝ)
    {c : I → ℝ} {B : ℝ} (bound : ∀ x i, |r x i| ≤ B)
    (no : ∀ f w e, 0 ≤ w → 0 < e → (∀ x, tilt w (r x - c) + D x f < -e) → False) :
    ∃ b : I → ℝ, c ≤ b ∧ (∀ i, |b i| ≤ B) ∧
      ∀ (u : I → ℝ) (f : F) (e : ℝ), (∀ x, e ≤ tilt u (r x - b) + D x f) → e ≤ 0 := by
  classical
  let K : PointedCone ℝ ((I → ℝ) × ℝ) :=
    { carrier := {p | ∃ f w, 0 ≤ w ∧ ∀ x, tilt w (r x - c) + D x f ≤ tilt p.1 (r x) + p.2}
      zero_mem' := ⟨0, 0, le_rfl, by simp [tilt]⟩
      add_mem' := by
        rintro a b ⟨f, w, hw, h⟩ ⟨g, z, hz, k⟩
        refine ⟨f + g, w + z, add_nonneg hw hz, fun x => ?_⟩
        simpa only [map_add, Prod.fst_add, Prod.snd_add, tilt, Pi.add_apply, add_mul,
          sum_add_distrib, add_add_add_comm] using add_le_add (h x) (k x)
      smul_mem' := by
        rintro ⟨a, ha⟩ p ⟨f, w, hw, h⟩
        refine ⟨a • f, a • w, fun i => mul_nonneg ha (hw i), fun x => ?_⟩
        change _ ≤ tilt (a • p.1) (r x) + a * p.2
        simpa only [map_smul, tilt, Pi.smul_apply, smul_eq_mul, mul_add,
          mul_sum, mul_assoc] using mul_le_mul_of_nonneg_left (h x) ha }
  let L := (LinearMap.snd ℝ (I → ℝ) ℝ).toPMap (LinearMap.fst ℝ (I → ℝ) ℝ).ker
  obtain ⟨g, fix, good⟩ := riesz_extension K L (by
    rintro ⟨⟨u, t⟩, hu⟩ ⟨f, w, hw, h⟩
    change u = 0 at hu
    subst u
    change 0 ≤ t
    by_contra! ht
    refine no f w (-t / 2) hw (by linarith) (fun x => (h x).trans_lt ?_)
    simp [tilt]; linarith) (by
    rintro ⟨u, t⟩
    refine ⟨⟨(0, (∑ i, |u i| * B) - t), rfl⟩, 0, 0, le_rfl, fun x => ?_⟩
    have hn : |tilt u (r x)| ≤ ∑ i, |u i| * B :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left (bound x i) (abs_nonneg _)))
    simp [tilt] at hn ⊢
    linarith [abs_le.mp hn])
  let b := fun i => g (Pi.single i 1, 0)
  have eval (u : I → ℝ) (t : ℝ) : g (u, t) = tilt u b + t := by
    have h : (u, t) = (∑ i, u i • ((Pi.single i 1, 0) : (I → ℝ) × ℝ)) + (0, t) := by
      ext <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    rw [h, map_add, map_sum, show g (0, t) = t from fix ⟨(0, t), rfl⟩]
    simp only [map_smul, smul_eq_mul, tilt, b]
  have test (u : I → ℝ) (f : F) (e : ℝ) (h : ∀ x, e ≤ tilt u (r x - b) + D x f) : e ≤ 0 := by
    have k := good (u, -tilt u b - e) ⟨-f, 0, le_rfl, fun x => by
      have a := h x
      simp [tilt, mul_sub, sum_sub_distrib] at a ⊢
      linarith⟩
    rw [eval] at k
    linarith
  refine ⟨b, fun i => ?_, fun i => ?_, test⟩
  · have h := good (Pi.single i 1, -c i) ⟨0, Pi.single i 1,
      Pi.single_nonneg.mpr zero_le_one,
      fun x => by simp [tilt, Pi.single_apply, ite_mul, sub_eq_add_neg]⟩
    rw [eval] at h
    simpa [tilt, Pi.single_apply, ite_mul] using h
  · refine abs_le.mpr ⟨sub_nonpos.mp ?_, sub_nonpos.mp ?_⟩
    · exact test (Pi.single i 1) 0 (-B - b i) fun x => by
        simpa [tilt, Pi.single_apply, ite_mul] using (abs_le.mp (bound x i)).1
    · exact test (-Pi.single i 1) 0 (b i - B) fun x => by
        simp [tilt, Pi.single_apply, ite_mul, neg_mul]
        linarith [(abs_le.mp (bound x i)).2]

end MathEconLib
