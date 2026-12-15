/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.ExitTaylor

/-!
# Direction

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

/-! The directional inequality for departures with a fixed conditional
exit law. The local estimates apply to the actual unilateral incentive
constraints, including actions of arbitrarily small positive mass. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Finset Correction Discounted

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C : Finset S} {η c : ℝ} {D : G.Data}
    {ρ : Law S} {w : I → ℝ} {u : S → I → ℝ} {V : S → (I → ℝ) → ℝ}

theorem Rare.enlarge {x : Mix A s} {q δ ε : ℝ} (h : G.Rare D η C x w u ρ q δ)
    (le : δ ≤ ε) (sm : ε ≤ 1 / 2) : G.Rare D η C x w u ρ q ε := by
  refine ⟨h.positive, h.upper.trans le, sm, h.law, fun i => ?_, h.safe⟩
  rcases h.adm i with small | indifferent
  · exact Or.inl fun a ha => (small a ha).trans le
  exact Or.inr indifferent

/-- Exit distribution attainable by arbitrarily accurate rare departures. -/
def Departure (G : Game A) (D : G.Data) (η : ℝ) (C : Finset S) (s : S)
    (w : I → ℝ) (u : S → I → ℝ) (ρ : Law S) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (x : Mix A s) (q δ : ℝ), δ ≤ ε ∧ G.Rare D η C x w u ρ q δ

/-- At every communicating common quote the variance inequality persists
in the limit per unit exit probability. -/
theorem Potential.direction (hV : G.Potential D.m η c V)
    (ha : ∀ t ∈ C, ¬ G.Statewise t) (hbox : ∀ t ∈ C, w ∈ D.box η t)
    (hη : 0 < η) (lη : η ≤ 1) (hu : D.Inputs η u)
    (conn : G.Communicates D.m w (3 * η) C) (hs : s ∈ C)
    (dep : G.Departure D η C s w u ρ) :
    (∑ i, gradient (V s) w i * ρ.mean (offset w u i)) +
      c * (ρ.mean G.killed + ρ.mean (fun t => sq (u t - w))) ≤
        ρ.mean (fun t => G.live V t (u t)) - V s w := by
  let B := 2 * (G.B + 1)
  have bp : 0 < B := by unfold B; linarith [G.nonneg]
  have bd (i t) : |offset w u i t| ≤ B :=
    (abs_sub _ _).trans (by
      unfold B
      linarith only [D.box_abs lη (hu.box hη.le t) i, D.box_abs lη (hbox s hs) i])
  obtain ⟨r, L, pr, pl, taylor⟩ := local_taylor (hV.smooth s) w
  refine Correction.directional (D := A s) (V := V s w) hV.positive.le pl ρ
    (fun t => G.live V t (u t)) G.killed (gradient (V s) w) (offset w u) bd ?_
  intro ε hp he
  let b := min η r / (4 * B)
  have hb : 0 < b := div_pos (lt_min hη pr) (by positivity)
  obtain ⟨x, q, δ, hd, hx⟩ := dep (min ε b) (lt_min hp hb)
  have de := hd.trans (min_le_left _ _)
  have tiny : 4 * B * δ ≤ min η r := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 4 * B)).mp (hd.trans (min_le_right _ _))
  have small := tiny.trans (min_le_right _ _)
  let Y := V s (w + G.shiftMean C x w u)
  let S' := G.staysMean C x (fun a => V s (w + G.adjust C x w u a))
  refine ⟨G.kernel C x, q, Y, S', hx.positive, hx.upper.trans de, hx.law.law,
    (hx.enlarge de he).adm, ?_, ?_,
    hx.potential hV ha hbox hη.le lη hu conn hs bp.le bd (tiny.trans (min_le_left _ _))⟩
  · have hy : ‖G.shiftMean C x w u‖ ≤ r :=
      (pi_norm_le_iff_of_nonneg pr.le).mpr fun i => by
        rw [Real.norm_eq_abs]
        exact (hx.shift_bound bp.le bd i).trans small
    have low := (abs_le.mp (taylor _ hy)).1
    change V s w + tilt (gradient (V s) w) (G.shiftMean C x w u) -
      L * sq (G.shiftMean C x w u) ≤ V s (w + G.shiftMean C x w u)
    linarith only [low]
  apply hx.law.taylor
  intro a pa
  have hh : ‖G.adjust C x w u a‖ ≤ r :=
    (pi_norm_le_iff_of_nonneg pr.le).mpr fun i => by
      rw [Real.norm_eq_abs]
      exact (hx.adjust_bound bp.le bd pa i).trans small
  linarith only [(abs_le.mp (taylor _ hh)).2]

end MathEconLib.GameTheory.Stochastic.Game
