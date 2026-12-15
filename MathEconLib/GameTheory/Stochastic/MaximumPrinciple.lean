/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.ForMathlib.Analysis.Morse.Components
public import MathEconLib.GameTheory.Stochastic.Potential
public import MathEconLib.GameTheory.Stochastic.Index.Basic

/-!
# The hardest state under the easiest promises

This consequence of Schiffner's potential inequality isolates the obstruction to ordinary
backward induction. Minimize each unsolved state's potential separately. All states tied for
the largest such minimum share one promise. Every one-stage equilibrium preserves it.
The full existence proof tracks components of the sublevel sets to
control *which* minimizers can be reached as the level falls.
-/

@[expose] public section

namespace MathEconLib.GameTheory.Stochastic.Game

open Finset Discounted Index Occupation Morse

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {D : G.Data} {η c : ℝ} {V : S → (I → ℝ) → ℝ}

/-- The maximizers of the minimum difficulty form a nonempty closed set of states.
All of them have the same minimizing promise, which every one-stage equilibrium honors
if the promise is fulfilled tomorrow. This last condition is the circularity. -/
theorem Landscape.hardest_states (L : G.Landscape D η c V)
    (unresolved : ∃ s, ¬ G.Statewise s) :
    ∃ u, D.Inputs η u ∧
      (∀ t, ¬ G.Statewise t → IsMinOn (V t) (D.box η t) (u t)) ∧
      ∃ (a : ℝ) (C : Finset S) (w : I → ℝ), C.Nonempty ∧
        (∀ t, ¬ G.Statewise t → V t (u t) ≤ a) ∧
        (∀ t, t ∈ C ↔ ¬ G.Statewise t ∧ V t (u t) = a) ∧
        ∀ s ∈ C, u s = w ∧ (eqSet (G.ordinary s u)).Nonempty ∧
          ∀ x ∈ eqSet (G.ordinary s u), G.Stays C x ∧ G.output u x = w := by
  classical
  have hV := L.potential
  have hη := L.small.1.le
  have choose (t) : ∃ y, (G.Statewise t → y = D.v t) ∧
      (¬ G.Statewise t → y ∈ D.box η t ∧ IsMinOn (V t) (D.box η t) y) := by
    by_cases h : G.Statewise t
    · exact ⟨D.v t, fun _ ↦ rfl, fun hn ↦ (hn h).elim⟩
    have mem : D.m t ∈ D.box η t :=
      fun i ↦ ⟨sub_le_self _ hη, by linarith [(abs_le.mp (D.bound t i)).2]⟩
    obtain ⟨y, hy⟩ := (D.box_compact η t).exists_isMinOn ⟨_, mem⟩
      (hV.smooth t).continuous.continuousOn
    exact ⟨y, fun ht ↦ (h ht).elim, fun _ ↦ hy⟩
  choose u hu hmin using choose
  have input : D.Inputs η u := fun t ↦ ⟨hu t, fun h ↦ (hmin t h).1⟩
  let C := univ.filter fun s ↦ ¬ G.Statewise s
  obtain ⟨t, ht⟩ := unresolved
  obtain ⟨s, hs, maxV⟩ := exists_max_image C (fun t ↦ V t (u t))
    ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩⟩
  have live := (mem_filter.mp hs).2
  have bound := fun t h ↦ maxV t (mem_filter.mpr ⟨mem_univ _, h⟩)
  let B := C.filter fun t ↦ V t (u t) = V s (u s)
  have mem (t : S) : t ∈ B ↔ ¬ G.Statewise t ∧ V t (u t) = V s (u s) := by
    simp [B, C]
  have critical (t) (ht : ¬ G.Statewise t) :
      u t ∈ points (V t) (D.lo η t) (G.high t) (free (D.lo η t) (G.high t) (u t))
        (top (G.high t) (u t)) := by
    obtain ⟨box, min⟩ := hmin t ht
    rw [Data.box_eq] at box min
    exact local_extremum_critical ((hV.smooth t).differentiable (by simp)) box
      (.inl min.isLocalMinOn)
  have common (t) (ht : t ∈ B) : u t = u s :=
    L.generic.unique t s _ _ _ _ _ _ (critical t ((mem t).mp ht).1) (critical s live)
      ((mem t).mp ht).2
  refine ⟨u, input, fun t h ↦ (hmin t h).2, _, B, u s,
    ⟨s, (mem s).mpr ⟨live, rfl⟩⟩, bound, mem, fun t ht ↦ ?_⟩
  have cont : Continuous (G.ordinary t u) :=
    (G.continuous_ordinary t).comp (continuous_const.prodMk continuous_id)
  refine ⟨common t ht, eqSet_nonempty cont, fun x hx ↦ ?_⟩
  obtain ⟨open_t, level⟩ := (mem t).mp ht
  have lo := level.ge.trans ((hmin t open_t).2 (input.output hη hx))
  have eq := (hV.closed hη L.small.2.le input hx (hV.pos s live _) bound).2 lo
  have stay : G.Stays B x := fun r hr ↦ (mem r).mpr ⟨(eq r hr).1, (eq r hr).2.1⟩
  obtain ⟨r, hr⟩ := (transition G x).some_mass
  exact ⟨stay, (eq r hr).2.2.symm.trans (common r (stay r hr))⟩

end MathEconLib.GameTheory.Stochastic.Game
