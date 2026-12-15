/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.ExitLabels
public import MathEconLib.ForMathlib.Analysis.Morse.Face

/-!
# First-order estimate for rare exits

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

variable {G} {C : Finset S} {x : Mix A s} {q δ η B : ℝ} {D : G.Data}
    {ρ : Law S} {w : I → ℝ} {u : S → I → ℝ} {V : S → (I → ℝ) → ℝ}

/-- On stays the linear change cancels exactly. The first-order remainder
is small compared to the exit probability, even for simultaneous exits. -/
theorem Rare.stays_bound (h : G.Rare D η C x w u ρ q δ)
    (bd : ∀ i t, |offset w u i t| ≤ B) (L : (I → ℝ) →L[ℝ] ℝ) {ε : ℝ} (he : 0 < ε)
    (step : ∀ a, 0 < (joint x).mass a →
      V s (w + G.adjust C x w u a) ≤ V s w + L (G.adjust C x w u a) +
        ε * ‖G.adjust C x w u a‖) :
    G.staysMean C x (fun a => V s (w + G.adjust C x w u a)) ≤
      (1 - q) * V s w + ε * (Fintype.card I * (2 * (q * B))) := by
  have small : δ < 1 := h.small.trans_lt (by norm_num)
  let z := G.adjust C x w u
  have cmp : G.staysMean C x (fun a => V s (w + z a)) ≤
      G.staysMean C x (fun a => V s w + L (z a) + ε * ∑ i, |z a i|) := by
    refine G.forecast_mono x fun a ha t => ?_
    split
    · refine (step a ha).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ he.le) _)
      refine (pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)).mpr fun i => ?_
      rw [Real.norm_eq_abs]
      exact single_le_sum (f := fun i => |z a i|) (fun _ _ => abs_nonneg _) (mem_univ i)
    exact le_rfl
  have zero : G.staysMean C x (fun a => L (z a)) = 0 := by
    rw [show (fun a => L (z a)) = _ from funext (fun a => Morse.expand L (z a))]
    rw [stays_sum _ _ _ (fun i a => L (Pi.single i 1) * z a i)]
    refine sum_eq_zero fun i _ => ?_
    rw [stays_mul, show G.staysMean C x (fun a => z a i) = 0 from
      (forecast_stay C x i ((G.kernel C x i).h (offset w u i))).trans
        ((G.kernel C x i).stay_mean small (h.adm i)), mul_zero]
  rw [stays_add, stays_add, stays_mul, zero, add_zero,
    show G.staysMean C x (fun _ => V s w) = _ from h.law.stay (V s w),
    stays_sum _ _ _ (fun i a => |z a i|)] at cmp
  refine cmp.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ he.le) _)
  calc
    _ ≤ ∑ _i : I, 2 * (q * B) := by
      refine sum_le_sum fun i _ => ?_
      have ht := (G.kernel C x i).stay_abs small (h.adm i) (bd i)
      rw [(G.kernel C x i).q_of_exitLaw (h.law.law i)] at ht
      exact (forecast_stay C x i (fun d => |(G.kernel C x i).h (offset w u i) d|)).trans_le ht
    _ = _ := by simp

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

end MathEconLib.GameTheory.Stochastic.Game
