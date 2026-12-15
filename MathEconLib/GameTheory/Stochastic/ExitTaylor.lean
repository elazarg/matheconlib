/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.ExitLabels
public import MathEconLib.ForMathlib.Analysis.LocalTaylor

/-!
# Exit Taylor

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

/-! Transfer from the actual stage law to the conditional Taylor bounds.
Here the resolved-state indicator and the exterior potential use the
same conditional exit law as every player's correction. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Finset Correction Discounted Occupation
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A) {s : S}

/-- Expectation weighted by the event of remaining inside. -/
def staysMean (C : Finset S) (x : Mix A s) (f : Joint A s → ℝ) :=
  G.forecast x (fun a t => if t ∈ C then f a else 0)

theorem stays_add (C : Finset S) (x : Mix A s) (f g : Joint A s → ℝ) :
    G.staysMean C x (fun a => f a + g a) = G.staysMean C x f + G.staysMean C x g := by
  unfold staysMean
  rw [← forecast_add]
  exact G.forecast_congr x fun a _ t => by split <;> simp

theorem stays_mul (C : Finset S) (x : Mix A s) (k : ℝ) (f : Joint A s → ℝ) :
    G.staysMean C x (fun a => k * f a) = k * G.staysMean C x f := by
  unfold staysMean
  rw [← forecast_mul]
  exact G.forecast_congr x fun a _ t => by split <;> simp

theorem stays_sum (C : Finset S) (x : Mix A s) (f : I → Joint A s → ℝ) :
    G.staysMean C x (fun a => ∑ i, f i a) = ∑ i, G.staysMean C x (f i) := by
  unfold staysMean
  rw [← forecast_sum _ _ _ (fun i a t => if t ∈ C then f i a else 0)]
  exact G.forecast_congr x fun a _ t => by by_cases ht : t ∈ C <;> simp [ht]

theorem stays_linear (C : Finset S) (x : Mix A s) (w g : I → ℝ) (u : S → I → ℝ) :
    G.staysMean C x (fun a => tilt g (G.adjust C x w u a)) =
      linearStay (G.kernel C x) (offset w u) g := by
  unfold tilt linearStay
  rw [stays_sum _ _ _ (fun i a => g i * G.adjust C x w u a i)]
  apply sum_congr rfl
  intro i _
  rw [stays_mul]
  exact congrArg (g i * ·)
    (forecast_stay C x i (G.kernel C x i |>.h (offset w u i)))

theorem stays_quadratic (C : Finset S) (x : Mix A s) (w : I → ℝ) (u : S → I → ℝ) :
    G.staysMean C x (fun a => sq (G.adjust C x w u a)) =
      energy (G.kernel C x) (offset w u) := by
  unfold sq energy
  rw [stays_sum _ _ _ (fun i a => G.adjust C x w u a i ^ 2)]
  apply sum_congr rfl
  intro i _
  exact forecast_stay C x i (fun d => ((G.kernel C x i).h (offset w u i) d)^2)

variable {G} {C : Finset S} {x : Mix A s} {q δ η B c : ℝ} {D : G.Data}
    {ρ : Law S} {w : I → ℝ} {u : S → I → ℝ} {V : S → (I → ℝ) → ℝ}

theorem Exit.taylor {g : I → ℝ} {L : ℝ} (h : G.Exit C x q ρ)
    (step : ∀ a, 0 < (joint x).mass a →
      V s (w + G.adjust C x w u a) ≤ V s w + tilt g (G.adjust C x w u a) +
        L * sq (G.adjust C x w u a)) :
    G.staysMean C x (fun a => V s (w + G.adjust C x w u a)) ≤
      (1-q) * V s w + linearStay (G.kernel C x) (offset w u) g +
        L * energy (G.kernel C x) (offset w u) := by
  have cmp : G.staysMean C x (fun a => V s (w + G.adjust C x w u a)) ≤
      G.staysMean C x (fun a => V s w + tilt g (G.adjust C x w u a) +
        L * sq (G.adjust C x w u a)) := by
    refine G.forecast_mono x ?_
    intro a ha t
    split
    · exact step a ha
    · exact le_rfl
  rw [stays_add, stays_add, stays_mul, stays_linear, stays_quadratic,
    show G.staysMean C x (fun _ => V s w) = _ from h.stay (V s w)] at cmp
  exact cmp

theorem Exit.corrected_mean (h : G.Exit C x q ρ)
    (ha : ∀ t ∈ C, ¬ G.Statewise t)
    (common : ∀ a, 0 < (joint x).mass a → ∀ t ∈ C,
      V t (w + G.adjust C x w u a) = V s (w + G.adjust C x w u a)) :
    G.forecast x (fun a t => G.live V t (G.corrected C x w u a t)) =
      G.staysMean C x (fun a => V s (w + G.adjust C x w u a)) +
        q * ρ.mean (fun t => G.live V t (u t)) := by
  rw [← h.mean, staysMean, ← forecast_add]
  refine G.forecast_congr x ?_
  intro a hp t
  by_cases ht : t ∈ C
  · simp [ht, corrected, live, ha t ht, common a hp t ht]
  simp [corrected, ht]

theorem Exit.killed (h : G.Exit C x q ρ) (ha : ∀ t ∈ C, ¬ G.Statewise t) :
    G.forecast x (fun _ => G.killed) = q * ρ.mean G.killed := by
  rw [← h.mean]
  refine G.forecast_congr x ?_
  intro a _ t
  by_cases ht : t ∈ C
  · simp [Game.killed, ht, ha t ht]
  simp [ht]

theorem Rare.potential (h : G.Rare D η C x w u ρ q δ)
    (hV : G.Potential D.m η c V)
    (ha : ∀ t ∈ C, ¬ G.Statewise t) (hbox : ∀ t ∈ C, w ∈ D.box η t)
    (hη : 0 ≤ η) (lη : η ≤ 1) (hu : D.Inputs η u)
    (conn : G.Communicates D.m w (3 * η) C) (hs : s ∈ C)
    (hB : 0 ≤ B) (bd : ∀ i t, |offset w u i t| ≤ B)
    (tiny : 4 * B * δ ≤ η) :
    V s (w + G.shiftMean C x w u) + c * (q * ρ.mean G.killed +
      ∑ i, (G.kernel C x i).variance (offset w u i)) ≤
      G.staysMean C x (fun a => V s (w + G.adjust C x w u a)) +
        q * ρ.mean (fun t => G.live V t (u t)) := by
  have common (a) (hp : 0 < (joint x).mass a) (t) (ht : t ∈ C) :
      V t (w + G.adjust C x w u a) = V s (w + G.adjust C x w u a) := by
    apply hV.common_at ha hbox hη lη _ conn ht hs
    intro i
    rw [Pi.add_apply, add_sub_cancel_left]
    exact (h.adjust_bound hB bd hp i).trans tiny
  have drop := hV.drop s x _ _ (h.feasible ha hbox hη lη hu hB bd tiny)
  rwa [forecast_add, h.law.killed ha, corrected_variance, h.law.corrected_mean ha common] at drop

end MathEconLib.GameTheory.Stochastic.Game
