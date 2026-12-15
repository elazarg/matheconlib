/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Continuation

/-!
# Uniform equilibrium payoffs

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

/-!
# From long averages at individual states to a single uniform equilibrium payoff

Fix the target by compactness, glue the strategies according to the initial state, then
use the *same* comparison for a horizon or a discount. The discount threshold depends only
on the common bound on rewards, the horizon cutoff and the requested accuracy.
-/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Finset

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A)

/-- Starting at any state, the plan delivers the target payoff and no player can
gain more than the tolerance by unilaterally replacing their entire strategy. -/
def Delivers (v : S → I → ℝ) (σ : Profile A) (ε : ℝ) (eval : (ℕ → ℝ) → ℝ) : Prop :=
  ∀ s i, |eval (G.stream s σ i) - v s i| ≤ ε ∧
    ∀ τ : Strategy A i, eval (G.stream s (Function.update σ i τ) i) ≤ eval (G.stream s σ i) + ε

/-- The target precedes the accuracy. Both cutoffs and the common profile precede the
initial state, the evaluation parameter, the player and the deviation. -/
def IsUniformEquilibriumPayoff (v : S → I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (σ : Profile A) (N : ℕ) (q₀ : ℝ), 0 < N ∧ 0 < q₀ ∧ q₀ < 1 ∧
    (∀ n ≥ N, G.Delivers v σ ε (fun u ↦ avg u n)) ∧
    (∀ q : ℝ, 0 < q → q ≤ q₀ → G.Delivers v σ ε (fun u ↦ disc u q))

/-- Uniform implementation from separate certificates for each initial state. -/
theorem uniform_of_statewise (h : ∀ s, G.Statewise s) :
    ∃ v, (∀ s i, |v s i| ≤ G.B) ∧ G.IsUniformEquilibriumPayoff v := by
  choose v bv fixed using fun s ↦ G.fixed_target (h s)
  refine ⟨v, bv, fun ε pos ↦ ?_⟩
  let e := ε / 4
  have pe : 0 < e := by unfold e; positivity
  have four : 4 * e = ε := by unfold e; ring
  choose σ cutoff pc ok using fun s ↦ fixed s e pe
  let N := max 1 (univ.sup cutoff)
  have pn : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have mx (s : S) : cutoff s ≤ N :=
    (le_sup (f := cutoff) (mem_univ s)).trans (le_max_right _ _)
  obtain ⟨q₀, pq, uq, ab⟩ := abel G.nonneg N pe
  have pass (E : (ℕ → ℝ) → ℝ) (s : S) (i : I)
      (lo : v s i ≤ E (G.stream s (σ s) i) + 2 * e)
      (hi : ∀ ρ, Deviation (σ s) ρ i → E (G.stream s ρ i) ≤ v s i + 2 * e) :
      |E (G.stream s (glue σ) i) - v s i| ≤ ε ∧
        ∀ τ : Strategy A i, E (G.stream s (Function.update (glue σ) i τ) i) ≤
          E (G.stream s (glue σ) i) + ε := by
    rw [G.continuation_eq]
    have self := hi (σ s) (fun _ _ ↦ rfl)
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, fun τ ↦ ?_⟩
    obtain ⟨ρ, hd, eq⟩ := G.continuation_dev σ
      (ρ := Function.update (glue σ) i τ) (i := i) (fun j hj ↦ Function.update_of_ne hj _ _) s
    rw [eq]
    linarith [hi ρ hd]
  refine ⟨glue σ, N, q₀ / 2, pn, half_pos pq, by linarith, ?_, ?_⟩
  · intro n hn s i
    obtain ⟨lo, hi⟩ := ok s n ((mx s).trans hn) i
    apply pass (fun u ↦ avg u n)
    · linarith
    · intro ρ hd; linarith [hi ρ hd]
  intro q hq hq₀ s i
  have le := hq₀.trans (half_le_self pq.le)
  have const := disc_const (v s i) hq (le.trans uq)
  apply pass (fun u ↦ disc u q)
  · have lo := ab (fun _ ↦ v s i) (G.stream s (σ s) i)
      (fun _ ↦ bv s i) (G.stream_bound s (σ s) i) (fun n hn ↦ by
        rw [avg_constant _ (pn.trans_le hn)]
        exact (ok s n ((mx s).trans hn) i).1) q hq le
    rwa [const] at lo
  · intro ρ hd
    rw [← const]
    exact ab _ (fun _ ↦ v s i) (G.stream_bound s ρ i) (fun _ ↦ bv s i) (fun n hn ↦ by
      rw [avg_constant _ (pn.trans_le hn)]
      exact (ok s n ((mx s).trans hn) i).2 ρ hd) q hq le

end MathEconLib.GameTheory.Stochastic.Game
