/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.Probability.FinDist.Law

/-!
# Stochastic games with public states and actions

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

/-! A public history stores completed stages, most recent first. At a new
stage the current public state is supplied separately. A strategy may be
specified arbitrarily on impossible histories. -/
noncomputable section
open Finset
namespace MathEconLib.GameTheory.Stochastic

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable (A : S → I → Type) [∀ s i, Fintype (A s i)]

/-- One simultaneous choice of actions at the given state. -/
abbrev Joint (s : S) := ∀ i, A s i
/-- Completed public stages in reverse chronological order. -/
abbrev History := List (Σ s, Joint A s)
/-- Behavioral strategy indexed by public history and current state. -/
abbrev Strategy (i : I) := History A → (s : S) → Law (A s i)
/-- One behavioral strategy for each player. -/
abbrev Profile := ∀ i, Strategy A i

/-- Rewards are conditional expectations given the public state and action.
The bound is part of the input and may be arbitrarily large. -/
structure Game where
  /-- Distribution of the successor state given the current state and actions. -/
  move : ∀ s, Joint A s → Law S
  /-- Expected one-stage payoff for each player. -/
  reward : ∀ s, Joint A s → I → ℝ
  /-- Common upper bound on absolute stage rewards. -/
  B : ℝ
  nonneg : 0 ≤ B
  bounded : ∀ s a i, |reward s a i| ≤ B

variable {A}

/-- Only one player's behavior is allowed to change. -/
def Deviation (σ τ : Profile A) (i : I) : Prop := ∀ j, j ≠ i → τ j = σ j

/-- Independent draws conditional on the public history. -/
def productLaw (σ : Profile A) (h : History A) (s : S) : Law (Joint A s) :=
  FinDist.productD (fun i => σ i h s)

namespace Game
variable (G : Game A)

/-- Expected reward at date t, starting at history h and state s. Time starts at zero. -/
def stage (σ : Profile A) (i : I) : ℕ → History A → S → ℝ
  | 0, h, s => (productLaw σ h s).mean fun a => G.reward s a i
  | n+1, h, s => (productLaw σ h s).mean fun a =>
      (G.move s a).mean fun s' => stage σ i n (⟨s,a⟩ :: h) s'

theorem stage_bound (σ : Profile A) (i : I) (t : ℕ) (h : History A) (s : S) :
    |G.stage σ i t h s| ≤ G.B := by
  induction t generalizing h s with
  | zero =>
    rw [stage]
    exact Law.bound _ fun a => G.bounded s a i
  | succ n ih =>
    rw [stage]
    exact Law.bound _ fun a => Law.bound _ fun u => ih _ u

/-- Expected rewards by date when play begins in state `s`. -/
def stream (s : S) (σ : Profile A) (i : I) (t : ℕ) := G.stage σ i t [] s

theorem stream_bound (s : S) (σ : Profile A) (i : I) (t : ℕ) :
    |G.stream s σ i t| ≤ G.B := G.stage_bound σ i t [] s

theorem stage_const {i : I} {c : ℝ} (hc : ∀ s a, G.reward s a i = c)
    (σ : Profile A) (t : ℕ) (h : History A) (s : S) : G.stage σ i t h s = c := by
  induction t generalizing h s with
  | zero => simp only [stage, hc, Law.const]
  | succ n ih => simp only [stage, ih, Law.const]

end Game
end MathEconLib.GameTheory.Stochastic
end

/-! Statewise long-horizon certificates are equivalent to the full target.
The choice of the reference payoff may depend on the tolerance in the
certificate. It is fixed in the conclusion. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic
open Filter Topology Finset
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

namespace Game
variable (G : Game A)

/-- The two comparison inequalities needed at a single initial state. -/
def Anchor (s : S) (v : I → ℝ) (e : ℝ) : Prop :=
  ∃ (σ : Profile A) (N : ℕ), 0 < N ∧ ∀ n ≥ N, ∀ i,
    v i ≤ avg (G.stream s σ i) n + e ∧
    ∀ τ, Deviation σ τ i → avg (G.stream s τ i) n ≤ v i + e

/-- Uniform approximations at this state with a target allowed to depend on accuracy. -/
def Statewise (s : S) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ v : I → ℝ, (∀ i, |v i| ≤ G.B) ∧ G.Anchor s v e

theorem fixed_target {s : S} (h : G.Statewise s) :
    ∃ v : I → ℝ, (∀ i, |v i| ≤ G.B) ∧ ∀ e : ℝ, 0 < e → G.Anchor s v e := by
  let d : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have pd (k) : 0 < d k := by unfold d; positivity
  choose v bv ok using fun k => h (d k) (pd k)
  let box : Set (I → ℝ) := Set.univ.pi (fun _ => Set.Icc (-G.B) G.B)
  have compact : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have mem (k) : v k ∈ box := fun i _ => abs_le.mp (bv k i)
  obtain ⟨w, hw, φ, strict, lim⟩ := compact.tendsto_subseq mem
  refine ⟨w, fun i => abs_le.mpr (hw i (Set.mem_univ _)), ?_⟩
  intro e he
  have half := half_pos he
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have sm := (hd.comp strict.tendsto_atTop).eventually (gt_mem_nhds half)
  have near : ∀ᶠ k in atTop, ∀ i, |v (φ k) i - w i| < e / 2 := by
    refine eventually_all.mpr fun i => ?_
    simpa only [Function.comp_apply, Real.dist_eq] using
      (Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp lim i) _ half)
  obtain ⟨k, hk, close⟩ := (sm.and near).exists
  change d (φ k) < e / 2 at hk
  obtain ⟨σ, N, pn, works⟩ := ok (φ k)
  refine ⟨σ, N, pn, fun n hn i => ?_⟩
  obtain ⟨lo, hi⟩ := works n hn i
  obtain ⟨left, right⟩ := abs_lt.mp (close i)
  exact ⟨by linarith only [hk, lo, left],
    fun τ hτ => by linarith only [hi τ hτ, hk, right]⟩

end Game
end MathEconLib.GameTheory.Stochastic
end

/-!
# One profile for all publicly observed initial states

A family of plans, indexed by initial state, can be combined into a single
behavior profile. Every unilateral deviation from the combined profile
has a matching deviation from each relevant plan with the same stream
of expected payoffs.
-/

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

/-- Histories store completed stages in reverse chronological order. -/
def initialState : History A → S → S
  | [], s => s
  | z :: h, _ => initialState h z.1

/-- Combine profiles by remembering the initial state. -/
def glue (σ : S → Profile A) : Profile A :=
  fun i h s => σ (initialState h s) i h s

variable (G : Game A)

/-- Agreement on every history starting at `s` suffices for equality of streams. -/
theorem stream_eq_of_initial (ρ τ : Profile A) (s : S) (i : I)
    (agree : ∀ h u, initialState h u = s → ∀ j, ρ j h u = τ j h u) :
    G.stream s ρ i = G.stream s τ i := by
  have cmp (t) (h : History A) (u) (hu : initialState h u = s) :
      G.stage ρ i t h u = G.stage τ i t h u := by
    induction t generalizing h u with
    | zero =>
      simp only [stage, Law.mean, productLaw, agree h u hu]
    | succ n ih =>
      simp only [stage, Law.mean, productLaw, agree h u hu]
      refine Finset.sum_congr rfl fun a _ => congrArg (_ * ·) ?_
      refine Finset.sum_congr rfl fun s' _ => congrArg (_ * ·) ?_
      exact ih _ s' (by simp [initialState, hu])
  exact funext fun t => cmp t [] s rfl

end MathEconLib.GameTheory.Stochastic.Game
end
