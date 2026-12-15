/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.CalculusImports
public import MathEconLib.ForMathlib.Analysis.DiscountedTracker

/-!
# Summable schedules along curves of bounded variation

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

/-! Weighted exits §1, constructing a summable small-step schedule.

The increasing coordinate used here is the parameter plus the sum of
the coordinatewise signed variations, based at 1. Its increments control
all the required changes. Step down by a fixed small multiple of the
current parameter in that coordinate. The budget then telescopes. -/
noncomputable section
namespace MathEconLib
open Filter Finset Topology
variable {S : Type} [Fintype S]

namespace Arc
variable (f : ℝ → S → ℝ)

/-- Time plus accumulated coordinate variation since time one. -/
def length (x : ℝ) :=
  x + ∑ s, variationOnFromTo (fun t => f t s) (Set.Ioi 0) 1 x

variable {f} (hb : ∀ s, BoundedVariationOn (fun t => f t s) (Set.Ioi 0))

include hb

theorem increments {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    x - y ≤ length f x - length f y ∧
      ∀ s, |f y s - f x s| ≤ length f x - length f y := by
  let v (s : S) := variationOnFromTo (fun t => f t s) (Set.Ioi 0) 1
  have hx := hy.trans_le hyx
  have hi (s : S) : |f x s - f y s| ≤ v s x - v s y :=
    variationOnFromTo.abs_sub_le_sub_of_le (hb s).locallyBoundedVariationOn
      (show (0 : ℝ) < 1 from zero_lt_one) hy hx hyx
  have hp (s : S) (_ : s ∈ univ) : 0 ≤ v s x - v s y := (abs_nonneg _).trans (hi s)
  change x - y ≤ (x + ∑ s, v s x) - (y + ∑ s, v s y) ∧
    ∀ s, |f y s - f x s| ≤ (x + ∑ s, v s x) - (y + ∑ s, v s y)
  rw [add_sub_add_comm, ← sum_sub_distrib]
  refine ⟨le_add_of_nonneg_right (sum_nonneg hp), fun s => ?_⟩
  rw [abs_sub_comm]
  exact ((hi s).trans (single_le_sum hp (mem_univ s))).trans
    (le_add_of_nonneg_left (sub_nonneg.mpr hyx))

theorem bounded : BddBelow (length f '' Set.Ioi 0) := by
  refine ⟨∑ s, -(eVariationOn (fun t => f t s) (Set.Ioi 0)).toReal, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (sum_le_sum (fun s _ => neg_le_of_abs_le
    (variationOnFromTo.abs_le_eVariationOn (a := 1) (b := x) (hb s)))).trans
      (le_add_of_nonneg_left (le_of_lt hx))

theorem continuous (hc : ∀ t : ℝ, 0 < t → ContinuousAt f t) :
    ContinuousOn (length f) (Set.Ioi 0) := by
  refine continuousOn_id.add (continuousOn_finsetSum _ fun s _ => ?_)
  intro x hx
  exact ((hb s).continuousWithinAt_variationOnFromTo_iff
    (show (0 : ℝ) < 1 from zero_lt_one) hx).mpr
      (((continuous_apply s).continuousAt.comp (hc x hx)).continuousWithinAt)

theorem step (hc : ∀ t : ℝ, 0 < t → ContinuousAt f t)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) {x : ℝ} (hx : 0 < x) :
    ∃ y : ℝ, 0 < y ∧ y ≤ x ∧ length f x - length f y = r * x := by
  have hp := half_pos hx
  have hs : Set.Icc (x / 2) x ⊆ Set.Ioi 0 := fun _ h => hp.trans_le h.1
  have hle : x / 2 ≤ x := by linarith
  have target : length f x - r * x ∈ Set.Icc (length f (x / 2)) (length f x) := by
    refine ⟨?_, sub_le_self _ (mul_pos hr hx).le⟩
    linarith only [(increments hb hp hle).1, mul_le_mul_of_nonneg_right hr' hx.le]
  obtain ⟨y, hy, eq⟩ := intermediate_value_Icc hle ((continuous hb hc).mono hs) target
  exact ⟨y, hs hy, hy.2, by linarith only [eq]⟩

theorem sequence (hc : ∀ t : ℝ, 0 < t → ContinuousAt f t)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ γ : ℕ → ℝ, (∀ k, 0 < γ k) ∧ (∀ n, ∑ k ∈ range n, γ k ≤ ρ) ∧
      (∀ k, γ k < δ) ∧ (∀ k, |γ (k + 1) - γ k| ≤ ρ * γ k) ∧
      (∀ k s, |f (γ (k + 1)) s - f (γ k) s| ≤ ρ * γ k) := by
  let r := min ρ (1/2 : ℝ)
  have hr : 0 < r := lt_min hρ (by norm_num)
  have hr' : r ≤ 1 / 2 := min_le_right _ _
  let M := sInf (length f '' Set.Ioi 0)
  have lower (x : ℝ) (hx : 0 < x) : M ≤ length f x :=
    csInf_le (bounded hb) ⟨x, hx, rfl⟩
  have ne : (length f '' Set.Ioi 0).Nonempty := ⟨length f 1, 1, (zero_lt_one : (0 : ℝ) < 1), rfl⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hnear⟩ := exists_lt_of_csInf_lt ne
    (show M < M + r * ρ from lt_add_of_pos_right _ (mul_pos hr hρ))
  let a := min x (δ / 2)
  have ha : 0 < a := lt_min hx (half_pos hδ)
  have had : a < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hax : a ≤ x := min_le_left _ _
  have budget : length f a ≤ M + r * ρ := by
    linarith only [hnear, hax, (increments hb ha hax).1]
  let X := {x : ℝ // 0 < x}
  have next (t : X) : ∃ y : X, y.val ≤ t.val ∧ length f t.val - length f y.val = r * t.val := by
    obtain ⟨b, hb', hbt, heq⟩ := step hb hc hr hr' t.property
    exact ⟨⟨b, hb'⟩, hbt, heq⟩
  choose next hnext using next
  let path : ℕ → X := Nat.rec (motive := fun _ => X) ⟨a, ha⟩ (fun _ x => next x)
  let γ : ℕ → ℝ := fun k => (path k).val
  have pos (k : ℕ) : 0 < γ k := (path k).property
  have dec (k : ℕ) : γ (k + 1) ≤ γ k := (hnext (path k)).1
  have eq (k : ℕ) : length f (γ k) - length f (γ (k + 1)) = r * γ k := (hnext (path k)).2
  have bd (k : ℕ) : length f (γ k) - length f (γ (k + 1)) ≤ ρ * γ k :=
    (eq k).trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (pos k).le)
  refine ⟨γ, pos, ?_, ?_, ?_, ?_⟩
  · intro n
    apply le_of_mul_le_mul_left _ hr
    rw [mul_sum]
    calc
      _ = ∑ k ∈ range n, (length f (γ k) - length f (γ (k + 1))) :=
        sum_congr rfl fun k _ => (eq k).symm
      _ = length f a - length f (γ n) := sum_range_sub' (fun k => length f (γ k)) n
      _ ≤ r * ρ := by linarith only [budget, lower (γ n) (pos n)]
  · exact fun k => (antitone_nat_of_succ_le dec (Nat.zero_le k)).trans_lt had
  · intro k
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (dec k))]
    exact (increments hb (pos (k + 1)) (dec k)).1.trans (bd k)
  · exact fun k s => ((increments hb (pos (k + 1)) (dec k)).2 s).trans (bd k)

end Arc

end MathEconLib
