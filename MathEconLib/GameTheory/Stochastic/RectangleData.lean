/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.SafeActions

/-!
# Rectangle Data

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

/-! Local data passed from the saddle argument to the allocation rule. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Finset Index Discounted

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {C H : Finset S} {η c b : ℝ} {D : G.Data}
    {w e : I → ℝ} {V : S → (I → ℝ) → ℝ} {u : S → I → ℝ}

namespace Block
variable (B : Block D η c V H C b w u)

/-- A critical action rectangle of the block. -/
structure Rect (_B : Block D η c V H C b w u) (s : S) (e : I → ℝ)
    (M : ∀ i, Finset (A s i)) : Prop where
  ne : ∀ i, (M i).Nonempty
  best : ∀ x ∈ rectangle M, ∀ i d, d ∈ M i ↔ ∀ z, G.ordinary s u x i z ≤ G.ordinary s u x i d
  play : ∀ x ∈ rectangle M, G.Stays C x ∧ x ∈ eqSet (G.ordinary s u)
  safe : ∀ x ∈ rectangle M, ∀ i d, d ∈ M i ↔ G.Stays H (Function.update x i (pointMass d))
  targets : ∀ a : Joint A s, (∀ i, a i ∈ M i) → ∃ t ∈ C, (G.move s a).mass t = 1
  unique : ∀ i j, 1 < (M i).card → 1 < (M j).card → i = j
  varies : ∀ i, 1 < (M i).card → e i ≠ 0

/-- A collection of rectangles describing the critical equilibria. -/
def Family (B : Block D η c V H C b w u) (s : S) (e : I → ℝ)
    (J : Finset (∀ i, Finset (A s i))) : Prop :=
  (∀ M ∈ J, B.Rect s e M) ∧
  (∀ M ∈ J, ∀ N ∈ J, M ≠ N → Disjoint (rectangle M) (rectangle N)) ∧
  (∀ x ∈ eqSet (G.ordinary s u), V s (G.output u x) = b ↔ ∃ M ∈ J, x ∈ rectangle M)

end Block
end MathEconLib.GameTheory.Stochastic.Game
