/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.GameTheory.Stochastic

/-!
# Uniform equilibrium and the cost of postponing a decision

A stopped machine pays zero. Starting it makes all subsequent rewards one.
The first reward depends on the current state, before the action takes effect.
-/

open MathEconLib MathEconLib.Probability MathEconLib.GameTheory.Stochastic

namespace MathEconLibTest.Stochastic

noncomputable section

private abbrev Actions (_running : Bool) (_player : Unit) := Bool

private def machine : Game Actions :=
  Game.ofTables (fun s a ↦ FinDist.pure (s || a ())) (fun s _ _ ↦ if s then 1 else 0)

private def always (a : Bool) : Profile Actions := fun _ _ _ ↦ FinDist.pure a

private lemma step (s a : Bool) (t : ℕ) (h : History Actions) :
    machine.stage (always a) () (t + 1) h s =
      machine.stage (always a) () t (⟨s, fun _ ↦ a⟩ :: h) (s || a) := by
  have eq : productLaw (always a) h s = FinDist.pure (fun _ ↦ a) := by
    apply FinDist.ext
    intro b
    change (∏ i : Unit, (FinDist.pure a).pmf (b i)) = _
    have h : (∀ i, a = b i) ↔ a = b () :=
      ⟨fun r ↦ r (), fun r i ↦ by cases i; exact r⟩
    simp [funext_iff, h]
  rw [Game.stage, eq, Law.mean_eq_expect, FinDist.expect_pure]
  change Law.mean (FinDist.pure (s || a)) _ = _
  rw [Law.mean_eq_expect, FinDist.expect_pure]

private lemma reward (s a : Bool) (t : ℕ) (h : History Actions) :
    machine.stage (always a) () t h s = if s || (decide (0 < t) && a) then 1 else 0 := by
  induction t generalizing h s with
  | zero =>
    rw [Game.stage]
    change Law.mean _ (fun _ ↦ if s then (1 : ℝ) else 0) = _
    simp [Law.const]
  | succ t ih => rw [step, ih]; cases s <;> cases a <;> simp

example (t : ℕ) : machine.stream false (always false) () t = 0 := by
  simp [Game.stream, reward]

example (t : ℕ) : machine.stream false (always true) () (t + 1) = 1 := by
  simp [Game.stream, reward]

-- With a promise of 2 for waiting, the continuation game strictly prefers
-- waiting to starting. Repeating that best action still pays zero.
example (x : Discounted.Mix Actions false) :
    let u := fun s : Bool => fun _ : Unit => if s then (1 : ℝ) else 2
    machine.ordinary false u x () true < machine.ordinary false u x () false := by
  intro u
  have score (d : Bool) : machine.ordinary false u x () d = u d () := by
    unfold Game.ordinary
    refine (Law.congr_support _ (g := fun _ => u d ()) ?_).trans (Law.const _ _)
    intro a ha
    change Law.mean (FinDist.pure (false || a ())) _ = _
    rw [Law.mean_eq_expect, FinDist.expect_pure, (Game.supported_play ha).1]
    rfl
  rw [score, score]
  norm_num [u]

-- Actions may change every transition probability, as long as the set of
-- possible successors is fixed. This uses only the two maximum arguments.
example {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)] (G : Game A)
    (same : ∀ s a b t, 0 < (G.move s a).mass t → 0 < (G.move s b).mass t) :
    ∃ v, G.IsUniformEquilibriumPayoff v := by
  obtain ⟨v, _, hv⟩ := G.uniform_of_closed_subsets (by
    intro C ne inside
    refine ⟨C, Finset.Subset.refl _, ne, fun s hs a t ht => ?_⟩
    obtain ⟨b, hb⟩ := inside s hs
    exact hb t (same s a b t ht))
  exact ⟨v, hv⟩

-- The optional start action prevents a closed singleton. Its destination is fixed.
example : ∃ v, machine.IsUniformEquilibriumPayoff v := by
  obtain ⟨v, _, hv⟩ := machine.uniform_of_two_states (by simp)
  exact ⟨v, hv⟩

-- Spell out both deviation guarantees independently of the library's predicates.
public theorem uniform_guarantees {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)] (G : Game A) :
    ∃ v : S → I → ℝ, (∀ s i, |v s i| ≤ G.B) ∧
      ∀ ε : ℝ, 0 < ε → ∃ (σ : Profile A) (N : ℕ) (q₀ : ℝ), 0 < N ∧ 0 < q₀ ∧ q₀ < 1 ∧
        ∀ s, (∀ n ≥ N, ∀ i, |avg (G.stream s σ i) n - v s i| ≤ ε ∧
          ∀ τ : Strategy A i, avg (G.stream s (Function.update σ i τ) i) n ≤
            avg (G.stream s σ i) n + ε) ∧
          (∀ q : ℝ, 0 < q → q ≤ q₀ → ∀ i, |disc (G.stream s σ i) q - v s i| ≤ ε ∧
          ∀ τ : Strategy A i, disc (G.stream s (Function.update σ i τ) i) q ≤
            disc (G.stream s σ i) q + ε) := by
  obtain ⟨v, bv, hv⟩ := G.uniform_equilibrium
  refine ⟨v, bv, fun ε hε ↦ ?_⟩
  obtain ⟨σ, N, q, hn, hq, hq', ha, hd⟩ := hv ε hε
  exact ⟨σ, N, q, hn, hq, hq', fun s ↦ ⟨fun n h ↦ ha n h s, fun r h k ↦ hd r h k s⟩⟩

#print axioms Game.uniform_equilibrium
#print axioms Game.Data.hardest_states
#print axioms Game.uniform_of_common_exit
#print axioms Game.uniform_of_two_states
#print axioms Game.uniform_of_closed_subsets

end
end MathEconLibTest.Stochastic
