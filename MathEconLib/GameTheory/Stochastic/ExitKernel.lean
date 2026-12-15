/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.Probability.Correction
public import MathEconLib.GameTheory.Stochastic.Potential

/-!
# Exit Kernel

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

/-! Conditional exit laws derived from the game's actual transition
kernel under independent actions. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Finset Correction Discounted Occupation
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A) {s : S}

/-- Next-state law conditional on a specified unilateral action. -/
def response (x : Mix A s) (i : I) (d : A s i) : Law S :=
  transition G (Function.update x i (pointMass d))

theorem response_mean (x : Mix A s) (i : I) (d : A s i) (f : S → ℝ) :
    (G.response x i d).mean f = (play i x d).mean fun a => (G.move s a).mean f :=
  transition_mean _ _

/-- Kernel retaining only transitions out of the given set. -/
def kernel (C : Finset S) (x : Mix A s) (i : I) : Kernel (A s i) S where
  x := x i
  exit d t := if t ∈ C then 0 else (G.response x i d).mass t
  pos d t := by split <;> [exact le_rfl; exact (G.response x i d).pos _]
  subprob d := by
    refine le_trans (sum_le_sum (g := (G.response x i d).mass) ?_) (G.response x i d).total.le
    intro t _
    split
    · exact (G.response x i d).pos t
    · exact le_rfl

/-- Positive exit probability and conditional distribution of the destination. -/
def Exit (C : Finset S) (x : Mix A s) (q : ℝ) (ρ : Law S) : Prop :=
  ∀ t, (if t ∈ C then 0 else (transition G x).mass t) = q * ρ.mass t

variable {G} {C : Finset S} {x : Mix A s} {q : ℝ} {ρ : Law S}

theorem Exit.law (hx : G.Exit C x q ρ) (i : I) : (G.kernel C x i).ExitLaw q ρ := by
  intro t
  rw [← hx t]
  by_cases ht : t ∈ C
  · simp only [kernel, ht, ↓reduceIte, Law.const]
  simp only [kernel, ht, ↓reduceIte]
  exact (disintegrate i x (fun a => (G.move s a).mass t)).symm

theorem Exit.mean (hx : G.Exit C x q ρ) (f : S → ℝ) :
    G.forecast x (fun _ t => if t ∈ C then 0 else f t) = q * ρ.mean f := by
  change (joint x).mean (fun a => (G.move s a).mean
    (fun t => if t ∈ C then 0 else f t)) = _
  rw [← transition_mean, Law.mean, Law.mean, mul_sum]
  apply sum_congr rfl
  intro t _
  rw [← mul_assoc, ← hx]
  split <;> simp

theorem Exit.stay (hx : G.Exit C x q ρ) (c : ℝ) :
    G.forecast x (fun _ t => if t ∈ C then c else 0) = (1 - q) * c := by
  have eq (t : S) : (if t ∈ C then c else 0) = c - (if t ∈ C then 0 else c) := by
    split <;> simp
  simp only [eq]
  rw [forecast_sub, forecast_const, hx.mean, ρ.const, sub_mul, one_mul]

theorem kernel_split (C : Finset S) (x : Mix A s) (i : I)
    (d : A s i) (g : A s i → ℝ) (u : S → ℝ) :
    (play i x d).mean (fun a => (G.move s a).mean (fun t =>
      if t ∈ C then g (a i) else u t)) =
      (1 - (G.kernel C x i).p d) * g d + (G.kernel C x i).row u d := by
  have hc : (play i x d).mean (fun a => (G.move s a).mean (fun t =>
      if t ∈ C then g (a i) else u t)) =
      (G.response x i d).mean (fun t => if t ∈ C then g d else u t) := by
    rw [response_mean]
    refine Law.congr_support _ ?_
    intro a ha
    rw [(supported_play ha).1]
  rw [hc, sub_mul, one_mul]
  conv_rhs =>
    lhs
    lhs
    rw [← (G.response x i d).const (g d)]
  simp only [Kernel.p, Kernel.row, kernel, Law.mean, sum_mul, ← sum_sub_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  split <;> ring

theorem forecast_split (C : Finset S) (x : Mix A s) (i : I)
    (g : A s i → ℝ) (u : S → ℝ) :
    G.forecast x (fun a t => if t ∈ C then g (a i) else u t) =
      (x i).mean fun d => (1 - (G.kernel C x i).p d) * g d +
        (G.kernel C x i).row u d := by
  rw [forecast, disintegrate i]
  simp only [kernel_split]

theorem forecast_stay (C : Finset S) (x : Mix A s) (i : I) (g : A s i → ℝ) :
    G.forecast x (fun a t => if t ∈ C then g (a i) else 0) =
      (x i).mean fun d => (1 - (G.kernel C x i).p d) * g d := by
  rw [forecast_split C x i g (fun _ => 0)]
  simp [Kernel.row]

end MathEconLib.GameTheory.Stochastic.Game
