/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Asymptotic nonnegativity relative to a scale

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

namespace MathEconLib
open Filter Finset Topology

variable {Y : Type} {p f g : Y → ℝ} {l : Filter Y}

/-- Asymptotic lower bound up to an arbitrarily small multiple of the scale. -/
def AsymptoticallyNonneg (l : Filter Y) (p f : Y → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ y in l, -ε * p y ≤ f y

theorem AsymptoticallyNonneg.zero (hp : ∀ y, 0 ≤ p y) : AsymptoticallyNonneg l p (fun _ => 0) :=
  fun _ he => Eventually.of_forall fun y => mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr he.le) (hp y)

theorem AsymptoticallyNonneg.add (hf : AsymptoticallyNonneg l p f)
    (hg : AsymptoticallyNonneg l p g) :
    AsymptoticallyNonneg l p (fun y => f y + g y) := by
  intro ε he
  filter_upwards [hf _ (half_pos he),hg _ (half_pos he)] with y h₁ h₂
  linarith

theorem AsymptoticallyNonneg.sum {J : Type} (hp : ∀ y, 0 ≤ p y) (Z : Finset J)
    {F : J → Y → ℝ} (h : ∀ j ∈ Z, AsymptoticallyNonneg l p (F j)) :
    AsymptoticallyNonneg l p (fun y => ∑ j ∈ Z, F j y) := by
  classical
  induction Z using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (AsymptoticallyNonneg.zero (l := l) hp)
  | @insert j Z hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun _ hn => h _ (Finset.mem_insert_of_mem hn))

theorem AsymptoticallyNonneg.mono (hf : AsymptoticallyNonneg l p f) (h : ∀ᶠ y in l, f y ≤ g y) :
    AsymptoticallyNonneg l p g := by
  intro ε he
  exact ((hf _ he).and h).mono fun _ hh => hh.1.trans hh.2

theorem AsymptoticallyNonneg.comp {X : Type} {u : X → Y} {k : Filter X}
    (hf : AsymptoticallyNonneg l p f) (h : Tendsto u k l) :
    AsymptoticallyNonneg k (fun x => p (u x)) (fun x => f (u x)) :=
  fun ε he => h.eventually (hf ε he)

theorem AsymptoticallyNonneg.smul (hf : AsymptoticallyNonneg l p f) {c : ℝ} (hc : 0 < c) :
    AsymptoticallyNonneg l p (fun y => c * f y) := by
  intro ε he
  filter_upwards [hf _ (div_pos he hc)] with y hy
  exact le_trans (by field_simp; exact le_rfl) (mul_le_mul_of_nonneg_left hy hc.le)

/-- If the scale dominates a nonnegative weight times a strictly positive
continuous factor, a continuous coefficient nonnegative at the base point
gives the required lower bound after multiplication by the weight. -/
theorem AsymptoticallyNonneg.of_mul [TopologicalSpace Y] {y : Y} {w r : Y → ℝ}
    (hw : ∀ z, 0 ≤ w z) (bound : ∀ z, w z * r z ≤ p z)
    (hr : Continuous r) (pos : 0 < r y) (hf : Continuous f) (hy : 0 ≤ f y) :
    AsymptoticallyNonneg (𝓝 y) p (fun z => w z * f z) := by
  intro ε he
  have lt : -ε * r y < f y := (mul_neg_of_neg_of_pos (neg_neg_of_pos he) pos).trans_le hy
  filter_upwards [isOpen_lt (continuous_const.mul hr) hf |>.mem_nhds lt] with z hz
  exact (mul_le_mul_of_nonpos_left (bound z) (neg_nonpos.mpr he.le)).trans
    ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left (le_of_lt hz) (hw z)))

end MathEconLib
