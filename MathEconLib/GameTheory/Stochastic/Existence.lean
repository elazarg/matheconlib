/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.UniformPayoff
public import MathEconLib.GameTheory.Stochastic.Nested.IncomingStrict
public import MathEconLib.GameTheory.Stochastic.Nested.Shift

/-!
# Existence of a uniform equilibrium payoff

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

/-! Uniform equilibrium in finite stochastic games with public states
and actions. The proof uses a single behavioral profile for all
sufficiently long averages and sufficiently patient discounts. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Nested
open Finset Filter Topology Discounted Occupation Index Game.Top

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}
open Morse
variable [∀ s i, Nonempty (A s i)]
variable {H : Finset S} {g : ℝ} {k : I}
    {U W Y : S → Set (I → ℝ)} {v : S → ℝ} {y : I → I → ℝ} {L R : Scheme I S}
variable {P : File I S} {d : I → S → I → ℝ} {a₀ : ℝ}

theorem persist (land : G.Landscape D η c V)
    (p : P.Present D η V b U α C v g) (hc : P.plan.Covered D.m η α C)
    (gap : P.Gaps G V b C g) (com : G.StrongComm D.m α η C)
    (closed : ∀ t ∈ C, U t ∈ parts (through (V t) (D.lo η t) (G.high t) b)) :
    ∀ᶠ r in 𝓝[>] b, ∀ W, ∀ tu : D.Tuple η V r W, U ≤ W →
      (∀ s, ¬ G.Statewise s → v s = tu.N s) → Reg D η V r W C := by
  have reg := p.comm.region land p.live (fun t ht => by
    rw [Data.box_eq]
    exact (p.minima t ht).bounds ((part_subset (closed t ht)).trans Set.inter_subset_left))
  have travel : P.Travel D η c V b U α α C v g :=
    ⟨⟨p.toState,le_rfl,reg,p.comm,p.minima,p.common,gap⟩,hc,p.credit⟩
  have part (t : S) (ht : t ∈ C) :
      closure (U t) ∈ parts (through (V t) (D.lo η t) (G.high t) b) := by
    rw [(part_closed (closed t ht)
      (through_closed (land.potential.smooth t).continuous _ _ _)).closure_eq]
    exact closed t ht
  filter_upwards [travel.forward com part] with r up W tu sub eq
  obtain ⟨β,tr⟩ := up W tu sub
  obtain ⟨Q,hQ,cov⟩ := tr.real
  exact ⟨tu,Q,β,g,hQ.number (fun s hs => eq s (p.live s hs)),cov⟩

theorem sources (land : G.Landscape D η c V) :
    Sources D η c V (Reg D η V) (Arr D η V) :=
  sources_of land File.ascent (persist land)

end MathEconLib.GameTheory.Stochastic.Game.Nested

namespace MathEconLib.GameTheory.Stochastic.Game
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]

/-- Schiffner's uniform equilibrium theorem for finite stochastic games with public
states and actions. One profile works from every initial state for both evaluations. -/
theorem uniform_equilibrium (G : Game A) :
    ∃ v, (∀ s i, |v s i| ≤ G.B) ∧ G.IsUniformEquilibriumPayoff v := by
  apply G.uniform_of_statewise
  intro s
  rcases isEmpty_or_nonempty I with emp | players
  · intro ε _
    exact ⟨fun _ => 0,fun i => isEmptyElim i,fun i => isEmptyElim i,1,Nat.one_pos,
      fun _ _ i => isEmptyElim i⟩
  obtain ⟨D,δ,c,hd,_,_,choose⟩ := G.landscape
  obtain ⟨V,land⟩ := choose δ hd le_rfl
  exact (Nested.sources land).solved s

end MathEconLib.GameTheory.Stochastic.Game
