/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.GameTheory.Stochastic.Potential
public import MathEconLib.GameTheory.Stochastic.Index.Basic
public import MathEconLib.Probability.FinDist.Mixture

/-!
# The hardest states under the easiest promises

Minimize the original cost at zero slack. At a maximizer of the minimum,
the cost inequality forces every one-stage equilibrium to stay among maximizers.
Break ties one payoff coordinate at a time. The same argument forces every
successor to have the same promise. This step needs no regularity of the
minimizers beyond compactness.
-/

@[expose] public section

namespace MathEconLib.GameTheory.Stochastic.Game
open Finset Discounted Index Occupation MathEconLib.Probability

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [Nonempty I]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A}

/-- Some of the states with the highest minimum cost have a common minimizing
promise. Every one-stage equilibrium stays among them and reproduces that promise. -/
theorem Data.hardest_states (D : G.Data) (unresolved : ∃ s, ¬ G.Statewise s) :
    ∃ u, D.Inputs 0 u ∧
      (∀ t, ¬ G.Statewise t → IsMinOn (G.cost 0 t) (D.box 0 t) (u t)) ∧
      ∃ (a : ℝ) (B : Finset S) (w : I → ℝ), B.Nonempty ∧
        (∀ t, ¬ G.Statewise t → G.cost 0 t (u t) ≤ a) ∧
        ∀ s ∈ B, ¬ G.Statewise s ∧ G.cost 0 s (u s) = a ∧ u s = w ∧
          (∀ p : Law S, (fun i => p.mean (fun t => u t i)) ∈ D.box 0 s →
            G.cost 0 s (fun i => p.mean (fun t => u t i)) ≤
              p.mean (fun t => G.live (G.cost 0) t (u t)) → ∀ t, 0 < p.mass t → t ∈ B) ∧
          (eqSet (G.ordinary s u)).Nonempty ∧
          ∀ x ∈ eqSet (G.ordinary s u), G.Stays B x ∧ G.output u x = w := by
  classical
  have box (t) : (D.box 0 t).Nonempty :=
    ⟨D.m t, fun i => ⟨by simp, by linarith [(abs_le.mp (D.bound t i)).2]⟩⟩
  choose z hz using fun t =>
    (D.box_compact 0 t).exists_isMinOn (box t) (G.cost_lipschitz 0 t).continuous.continuousOn
  let F t := G.live (G.cost 0) t (z t)
  obtain ⟨t, ht⟩ := unresolved
  obtain ⟨s, _, maxF⟩ := univ.exists_max_image F ⟨t,mem_univ _⟩
  obtain ⟨δ,p,_,gap⟩ := G.cost_gap
  have pos : 0 < F s := by
    apply lt_of_lt_of_le _ (maxF t (mem_univ _))
    simpa [F, live, ht] using (pow_pos p 2).trans_le (gap t ht 0 p.le (z t))
  let C := univ.filter fun t => F t = F s
  have level (t) (h : t ∈ C) : ¬ G.Statewise t ∧ G.cost 0 t (z t) = F s := by
    have eq := (mem_filter.mp h).2
    by_cases hs : G.Statewise t
    · rw [show F t = 0 by simp [F,live,hs]] at eq
      exact (pos.ne eq).elim
    exact ⟨hs,by simpa [F,live,hs] using eq⟩
  let K t := if G.Statewise t then {D.v t} else D.box 0 t ∩ {y | G.cost 0 t y = G.cost 0 t (z t)}
  have compact (t) : IsCompact (K t) := by
    unfold K
    split
    · exact isCompact_singleton
    exact (D.box_compact _ _).inter_right
      (isClosed_eq (G.cost_lipschitz _ _).continuous continuous_const)
  have ne (t) : (K t).Nonempty := by
    unfold K
    split
    · exact Set.singleton_nonempty _
    exact ⟨z t,(hz t).1,rfl⟩
  obtain ⟨u,hu,B,sub,⟨r,hr⟩,same,stay⟩ := exists_common_choice compact ne
    (show C.Nonempty from ⟨s, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩) univ
  have good (t) (h : ¬ G.Statewise t) : u t ∈ D.box 0 t ∧ G.cost 0 t (u t) = G.cost 0 t (z t) :=
    by simpa only [K,h,↓reduceIte,Set.mem_inter_iff,Set.mem_ofPred_eq] using hu t
  have input : D.Inputs 0 u :=
    fun t => ⟨fun h => by simpa [K,h] using hu t, fun h => (good t h).1⟩
  have common (t) (h : t ∈ B) : u t = u r := funext fun i => same t h r hr i (mem_univ i)
  have minCost (t) (h : ¬ G.Statewise t) : IsMinOn (G.cost 0 t) (D.box 0 t) (u t) :=
    fun _ hy => (good t h).2.le.trans ((hz t).2 hy)
  have boundCost (t) (h : ¬ G.Statewise t) : G.cost 0 t (u t) ≤ F s := by
    rw [(good t h).2, ← show F t = G.cost 0 t (z t) by simp [F, live, h]]
    exact maxF t (mem_univ _)
  refine ⟨u, input, minCost, F s, B, u r, ⟨r,hr⟩, boundCost, ?_⟩
  intro v hv
  obtain ⟨open_v, val⟩ := level v (sub hv)
  have cont : Continuous (G.ordinary v u) :=
    (G.continuous_ordinary v).comp (continuous_const.prodMk continuous_id)
  have closed (p : Law S) (mem : (fun i => p.mean (fun t => u t i)) ∈ D.box 0 v)
      (step : G.cost 0 v (fun i => p.mean (fun t => u t i)) ≤
        p.mean (fun t => G.live (G.cost 0) t (u t))) : ∀ t, 0 < p.mass t → t ∈ B := by
    have eq (t) : G.live (G.cost 0) t (u t) = F t := by
      by_cases h : G.Statewise t
      · simp [live,F,h]
      simp [live,F,h,(good t h).2]
    simp only [eq] at step
    have bound (t) (_ : 0 < p.mass t) := maxF t (mem_univ _)
    have top := p.at_ceiling ((val.ge.trans ((hz v).2 mem)).trans step) bound
    apply stay v hv p (fun t h => mem_filter.mpr ⟨mem_univ _,top t h⟩)
    rw [show K v = _ from ite_eq_right open_v]
    exact ⟨mem, le_antisymm (step.trans ((p.mono_support bound).trans_eq
      (p.const _)) |>.trans_eq val.symm) ((hz v).2 mem)⟩
  refine ⟨open_v,(good v open_v).2.trans val, common v hv,closed,eqSet_nonempty cont,fun x hx => ?_⟩
  have st : G.Stays B x := by
    apply closed _ (input.output le_rfl hx)
    change G.cost 0 v (G.output u x) ≤ (transition G x).mean _
    rw [transition_mean]
    simpa only [forecast,add_zero] using
      (input.feasible le_rfl zero_le_one hx).shifted_cost D.caps le_rfl zero_le_one
        (z := 0) (by simp)
  refine ⟨st,funext fun i => ?_⟩
  exact ((transition G x).congr_support (f := fun t => u t i) (g := fun _ => u r i)
    (fun t h => congrFun (common t (st t h)) i)).trans ((transition G x).const _)

end MathEconLib.GameTheory.Stochastic.Game
