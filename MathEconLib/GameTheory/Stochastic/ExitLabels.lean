/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.ExitKernel

/-!
# Exit Labels

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

/-!
For a product with infrequent exits, compensate each player's conditional
exit payoff by a label adjustment on stays. The adjustment uses only that
player's publicly observed action. An exceptional player may have a
certain exit under some actions, provided her excess vanishes on support.
-/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Finset Correction Discounted Occupation

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A) {s : S}

/-- Coordinate difference from the reference promise. -/
def offset (w : I → ℝ) (u : S → I → ℝ) (i : I) (t : S) := u t i - w i

/-- Adjustment to continuation labels on paths staying inside. -/
def adjust (C : Finset S) (x : Mix A s) (w : I → ℝ) (u : S → I → ℝ)
    (a : Joint A s) (i : I) : ℝ :=
  (G.kernel C x i).h (offset w u i) (a i)

/-- Mean correction conditional on remaining in the set. -/
def shiftMean (C : Finset S) (x : Mix A s) (w : I → ℝ) (u : S → I → ℝ) (i : I) : ℝ :=
  (G.kernel C x i).total (offset w u i)

open Classical in
/-- Continuation labels after compensating for exit payoffs. -/
def corrected (C : Finset S) (x : Mix A s) (w : I → ℝ) (u : S → I → ℝ)
    (a : Joint A s) (t : S) : I → ℝ :=
  if t ∈ C then w + G.adjust C x w u a else u t

/-- Rare exit with the required accuracy and incentive estimates. -/
structure Rare (D : G.Data) (η : ℝ) (C : Finset S) (x : Mix A s)
    (w : I → ℝ) (u : S → I → ℝ) (ρ : Law S) (q δ : ℝ) : Prop where
  positive : 0 < q
  upper : q ≤ δ
  small : δ ≤ 1 / 2
  law : G.Exit C x q ρ
  adm : ∀ i, (G.kernel C x i).Admissible (offset w u i) δ
  safe : ∀ i d, G.ordinary s D.m x i d ≤ w i + 5 * η

variable {G} {C : Finset S} {x : Mix A s} {q δ η B : ℝ} {D : G.Data}
    {ρ : Law S} {w : I → ℝ} {u : S → I → ℝ}

omit [Fintype S] in
theorem supported_coord {a : Joint A s} (ha : 0 < (joint x).mass a) (i : I) :
    0 < (x i).mass (a i) := by
  refine lt_of_le_of_ne ((x i).pos _) (Ne.symm ?_)
  intro e
  exact ha.ne' (prod_eq_zero (mem_univ i) e)

theorem Rare.adjust_bound (h : G.Rare D η C x w u ρ q δ)
    (hB : 0 ≤ B) (bd : ∀ i t, |offset w u i t| ≤ B)
    {a : Joint A s} (ha : 0 < (joint x).mass a) (i : I) :
    |G.adjust C x w u a i| ≤ 4 * B * δ :=
  (G.kernel C x i).uniform_bound hB (bd i) (h.positive.le.trans h.upper)
    h.small (h.adm i) _ (supported_coord ha i)

theorem Rare.shift_bound (h : G.Rare D η C x w u ρ q δ)
    (hB : 0 ≤ B) (bd : ∀ i t, |offset w u i t| ≤ B) (i : I) :
    |G.shiftMean C x w u i| ≤ 4 * B * δ := by
  have b := (G.kernel C x i).total_bound (bd i)
  rw [(G.kernel C x i).q_of_exitLaw (h.law.law i)] at b
  exact b.trans (by nlinarith only [h.positive, h.upper, hB])

open Classical in
theorem Rare.feasible (h : G.Rare D η C x w u ρ q δ)
    (ha : ∀ t ∈ C, ¬ G.Statewise t) (hbox : ∀ t ∈ C, w ∈ D.box η t)
    (hη : 0 ≤ η) (lη : η ≤ 1) (hu : D.Inputs η u)
    (hB : 0 ≤ B) (bd : ∀ i t, |offset w u i t| ≤ B)
    (tiny : 4 * B * δ ≤ η) :
    G.Feasible D.m η x (G.corrected C x w u) (w + G.shiftMean C x w u) := by
  constructor
  · intro a hp t
    by_cases ht : t ∈ C
    · rw [corrected, ite_eq_left ht]
      refine ⟨fun hs => (ha t ht hs).elim, fun _ i => ?_⟩
      have hb := (h.adjust_bound hB bd hp i).trans tiny
      have bw := D.box_abs lη (hbox t ht) i
      rw [Pi.add_apply]
      exact ⟨by linarith only [(hbox t ht i).1, hη, (abs_le.mp hb).1],
        (abs_add_le _ _).trans (by linarith only [hb, bw, lη])⟩
    rw [corrected, ite_eq_right ht]
    exact hu.label hη lη t
  · intro i d hd
    simp only [corrected, ite_apply, Pi.add_apply, adjust]
    rw [kernel_split C x i d (fun b => w i + (G.kernel C x i).h (offset w u i) b)
      (fun t => u t i)]
    exact (G.kernel C x i).conditional_ic (fun t => u t i) (w i)
      (by linarith only [h.small] : δ < 1) (h.adm i) d hd
  intro i d _
  rw [Pi.add_apply]
  have hb := (h.shift_bound hB bd i).trans tiny
  exact (h.safe i d).trans (by linarith only [(abs_le.mp hb).1])

open Classical in
theorem corrected_variance (C : Finset S) (x : Mix A s) (w : I → ℝ) (u : S → I → ℝ) :
    G.forecast x (fun a t => sq (G.corrected C x w u a t - (w + G.shiftMean C x w u))) =
      ∑ i, (G.kernel C x i).variance (offset w u i) := by
  simp only [sq, Pi.sub_apply]
  rw [forecast_sum _ _ _ (fun i a t =>
    (G.corrected C x w u a t i - (w + G.shiftMean C x w u) i)^2)]
  apply sum_congr rfl
  intro i _
  let f := offset w u i
  let K := G.kernel C x i
  let d := K.total f
  rw [G.forecast_congr x (g := fun a t =>
    if t ∈ C then (K.h f (a i) - d)^2 else (f t - d)^2) ?_]
  · exact forecast_split C x i (fun b => (K.h f b - d)^2) (fun t => (f t - d)^2)
  intro a _ t
  simp only [corrected, ite_apply, Pi.add_apply, adjust, K, d, f, shiftMean, offset]
  split <;> ring

end MathEconLib.GameTheory.Stochastic.Game
