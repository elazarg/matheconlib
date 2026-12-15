/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Discounted.Basic
public import MathEconLib.Probability.FinDist.Projection
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.FunProp

/-!
# Scores, projected best responses and the ambient space

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Index

/-! Best-response inequalities for arbitrary real scores. The scores
can use perceived opponents different from the actual marginals. -/
section
open Finset Topology Discounted

variable {I S : Type} (A : S → I → Type) [∀ s i, Fintype (A s i)]

/-- Payoff scores for pure responses to a mixed profile. -/
abbrev Score (s : S) := Mix A s → ∀ i, A s i → ℝ

variable {A} {s : S}

/-- Profiles putting weight only on optimal responses. -/
def eqSet (g : Score A s) : Set (Mix A s) :=
  {x | ∀ i, Best (x i) (g x i)}

theorem mem_eqSet (g : Score A s) (x : Mix A s) :
    x ∈ eqSet g ↔ ∀ i d, 0 < (x i).mass d → ∀ b, g x i b ≤ g x i d := Iff.rfl

theorem eqSet_iff (g : Score A s) (x : Mix A s) :
    x ∈ eqSet g ↔ ∀ i d, g x i d ≤ (x i).mean (g x i) :=
  forall_congr' fun i => best_iff (x i) (g x i)

/-- Selection of a relatively open and closed part of the equilibrium set. -/
def Isolated (g : Score A s) (T : Set (Mix A s)) : Prop :=
  T ⊆ eqSet g ∧ IsClosed T ∧ IsClosed (eqSet g \ T)
end

/-! Explicit Euclidean projection to each probability simplex.
The common threshold is a maximum over the nonempty action subsets.
No tie-breaking enters the projection or its continuity proof. -/
section
open Finset Topology Discounted

variable {I S : Type} {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable [∀ s i, Nonempty (A s i)] {s : S}

/-- Continuous update whose fixed points are stage equilibria. -/
def nash (g : Score A s) (x : Mix A s) : Mix A s :=
  fun i => project ((x i).mass + g x i)

theorem nash_iff (g : Score A s) (x : Mix A s) : nash g x = x ↔ x ∈ eqSet g := by
  rw [funext_iff]
  exact forall_congr' fun i => project_best (x i) (g x i)

theorem continuous_nash {P : Type} [TopologicalSpace P] {x : P → Mix A s}
    {g : P → Score A s} (hx : Continuous x) (hg : Continuous (fun p => g p (x p))) :
    Continuous (fun p => nash (g p) (x p)) := by
  refine continuous_pi fun i => continuous_project.comp ?_
  exact ((show Continuous (Law.mass (T := A s i)) from continuous_induced_dom).comp
    ((continuous_apply i).comp hx)).add ((continuous_apply i).comp hg)

theorem isClosed_eqSet {g : Score A s} (hg : Continuous g) : IsClosed (eqSet g) := by
  have eq : eqSet g = {x | nash g x = x} := Set.ext fun x => (nash_iff g x).symm
  rw [eq]
  exact isClosed_eq (continuous_nash (g := fun _ => g) continuous_id hg) continuous_id
end

/-! Embed the product of simplexes in a real coordinate space by
listing all player-action pairs. The projection is a retraction and
introduces no additional zeros of the ambient residual. -/
section
open Filter Finset Topology Discounted

/-- Ambient real coordinate space. -/
abbrev Ambient (n : ℕ) := Fin n → ℝ
/-- Ambient box for the degree computation. -/
def box (n : ℕ) : Set (Ambient n) := Set.univ.pi (fun _ => Set.Ioo (-1 : ℝ) 2)

theorem open_box {n : ℕ} : IsOpen (box n) :=
  isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)

theorem bounded_box {n : ℕ} : Bornology.IsBounded (box n) :=
  (Metric.isBounded_Icc (fun _ : Fin n => (-1 : ℝ)) (fun _ => 2)).subset
    (fun _ hz => ⟨fun i => (hz i (Set.mem_univ _)).1.le, fun i => (hz i (Set.mem_univ _)).2.le⟩)

variable {I S : Type} [Fintype I] (A : S → I → Type) [∀ s i, Fintype (A s i)]

/-- Total number of player and action pairs. -/
abbrev dim (s : S) := Fintype.card (Σ i, A s i)
/-- Coordinate space with one entry per player and action pair. -/
abbrev Space (s : S) := Ambient (dim A s)

variable {A} {s : S}

/-- Numbering of the player and action pairs. -/
def number (A : S → I → Type) [∀ s i, Fintype (A s i)] (s : S) :
    (Σ i, A s i) ≃ Fin (dim A s) := Fintype.equivFin _

/-- Represent a mixed profile by its vector of probabilities. -/
def embed (x : Mix A s) : Space A s :=
  fun k => let a := (number A s).symm k; (x a.1).mass a.2

theorem continuous_embed : Continuous (embed (A := A) (s := s)) := by
  refine continuous_pi fun k => ?_
  let a := (number A s).symm k
  exact (continuous_mass a.2).comp (continuous_apply a.1)

theorem embed_bound (x : Mix A s) (k : Fin (dim A s)) : 0 ≤ embed x k ∧ embed x k ≤ 1 :=
  ⟨Law.pos _ _, mass_le_one _ _⟩

theorem embed_mem (x : Mix A s) : embed x ∈ box (dim A s) := by
  intro k _
  obtain ⟨h, h'⟩ := embed_bound x k
  exact ⟨by linarith, by linarith⟩

variable [∀ s i, Nonempty (A s i)]

/-- Map ambient coordinates back to mixed profiles. -/
def retract (z : Space A s) : Mix A s :=
  fun i => project fun a => z (number A s ⟨i,a⟩)

theorem continuous_retract : Continuous (retract (A := A) (s := s)) :=
  continuous_pi fun i => continuous_project.comp
    (continuous_pi fun d => continuous_apply (number A s ⟨i,d⟩))

theorem retract_embed (x : Mix A s) : retract (embed x) = x := by
  funext i
  refine Eq.trans (congrArg project ?_) (project_mass (x i))
  funext a
  exact congrArg (fun p : Σ j, A s j => (x p.1).mass p.2)
    ((number A s).symm_apply_apply ⟨i,a⟩)

theorem embed_injective : Function.Injective (embed (A := A) (s := s)) :=
  Function.LeftInverse.injective retract_embed

/-- Fixed point residual of the extended Nash map. -/
def residual (g : Score A s) (z : Space A s) : Space A s := z - embed (nash g (retract z))

theorem residual_zero (g : Score A s) (z : Space A s) :
    residual g z = 0 ↔ ∃ x ∈ eqSet g, embed x = z := by
  rw [residual, sub_eq_zero]
  constructor
  · intro h
    have e : retract z = nash g (retract z) := (congrArg retract h).trans (retract_embed _)
    exact ⟨retract z, (nash_iff _ _).mp e.symm, by rw [e]; exact h.symm⟩
  · rintro ⟨x, hx, rfl⟩
    rw [retract_embed, (nash_iff g x).mpr hx]

theorem continuous_residual {g : Score A s} (hg : Continuous g) : Continuous (residual g) :=
  continuous_id.sub (continuous_embed.comp
    (continuous_nash (g := fun _ => g) continuous_retract (hg.comp continuous_retract)))

theorem continuous_family {P : Type} [TopologicalSpace P] {g : P → Score A s}
    (hg : Continuous (fun q : P × Mix A s => g q.1 q.2)) :
    Continuous (fun q : P × Space A s => residual (g q.1) q.2) :=
  continuous_snd.sub (continuous_embed.comp (continuous_nash (g := fun q : P × Space A s => g q.1)
    (continuous_retract.comp continuous_snd) (hg.comp
      (continuous_fst.prodMk (continuous_retract.comp continuous_snd)))))

/-- Isolating domains are chosen in the ambient space, so points of
the original simplex on the boundary of its faces pose no difficulty. -/
structure Isolates (g : Score A s) (T : Set (Mix A s)) (O : Set (Space A s)) : Prop where
  opened : IsOpen O
  bounded : O ⊆ box (dim A s)
  inside : ∀ x ∈ T, embed x ∈ O
  exclude : ∀ x ∈ eqSet g, embed x ∈ closure O → x ∈ T

theorem exists_isolates {g : Score A s} {T : Set (Mix A s)} (ht : Isolated g T) :
    ∃ O, Isolates g T O := by
  have hc := (ht.2.1.isCompact.image continuous_embed).isClosed
  have hd := (ht.2.2.isCompact.image continuous_embed).isClosed
  have sub : embed '' T ⊆ (embed '' (eqSet g \ T))ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact hy.2 (embed_injective he ▸ hx)
  obtain ⟨V, ho, hv, hcl⟩ := normal_exists_closure_subset hc hd.isOpen_compl sub
  refine ⟨V ∩ box _, ho.inter open_box, Set.inter_subset_right,
    fun x hx => ⟨hv ⟨x, hx, rfl⟩, embed_mem x⟩, ?_⟩
  intro x hx hm
  by_contra hn
  exact hcl (closure_mono Set.inter_subset_left hm) ⟨x, ⟨hx, hn⟩, rfl⟩
end

end MathEconLib.GameTheory.Stochastic.Index
end
