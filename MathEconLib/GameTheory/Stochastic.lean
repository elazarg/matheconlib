/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.GameTheory.Stochastic.Existence
public import MathEconLib.GameTheory.Stochastic.Exposed

/-!
# Uniform equilibrium in finite stochastic games

At each date the players independently choose actions given the public state and history.
Everyone observes the joint action and successor state. Rewards are arbitrary real numbers.

* `Game.ofTables` builds a game from a transition kernel and rewards.
* `Game.uniform_equilibrium` gives a fixed payoff vector at every starting state.
* `Game.IsUniformEquilibriumPayoff` spells out the order of the quantifiers. Given an
  accuracy, one profile works for all sufficiently long averages and all sufficiently
  patient geometric discounts. The deviation may replace a player's entire strategy.
* `Game.Data.hardest_states` isolates the equality case that prevents a direct
  backward induction.
* `Game.exists_statewise_of_closed` solves one state of every nonempty closed set.
* `Game.uniform_of_common_exit` allows the probability of leaving to depend on the moves
  while keeping the conditional destination law fixed. This gives direct proofs of
  `Game.uniform_of_two_states` and `Game.uniform_of_closed_subsets`.

This adapts the Lean proof of Theorem 1.1 in Yannik Ole Schiffner (2026),
[*Uniform equilibrium in finite stochastic games*][1]. It allows any uniform bound
on the absolute rewards. The main reduction is `Game.uniform_of_statewise`. Finding statewise
certificates uses the potential in `Stochastic.Potential`, the equilibrium index
in `Stochastic.Index` and the descent argument completed in `Stochastic.Existence`.
This version tests safe long-run frequencies by linear separation in
`Stochastic.Occupation.Prices`. It controls rare exits by the first moment of
the adjustment in `Stochastic.Direction`.
All proofs are in this library and its existing Mathlib dependency.

[1]: https://doi.org/10.5281/zenodo.25130585
-/

@[expose] public section

namespace MathEconLib.GameTheory.Stochastic

open Probability Finset

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

/-- A finite reward table automatically has a common bound, even for empty index types. -/
noncomputable def Game.ofTables (move : ∀ s, Joint A s → FinDist S)
    (reward : ∀ s, Joint A s → I → ℝ) : Game A where
  move := move
  reward := reward
  B := ∑ s, ∑ a, ∑ i, |reward s a i|
  nonneg := by positivity
  bounded := by
    intro s a i
    refine le_trans ?_ (single_le_sum (fun _ _ ↦ by positivity) (mem_univ s))
    refine le_trans ?_ (single_le_sum (fun _ _ ↦ by positivity) (mem_univ a))
    exact single_le_sum (f := fun j ↦ |reward s a j|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)

/-- Every finite game with a nonempty action set for each player at each state
has a uniform equilibrium payoff. -/
theorem Game.exists_uniformEquilibriumPayoff (G : Game A) [∀ s i, Nonempty (A s i)] :
    ∃ v, G.IsUniformEquilibriumPayoff v :=
  let ⟨v, _, hv⟩ := G.uniform_equilibrium
  ⟨v, hv⟩

end MathEconLib.GameTheory.Stochastic
