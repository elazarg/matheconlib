/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.GameTheory.Stochastic.MaximumPrinciple
public import MathEconLib.GameTheory.Stochastic.Top.Perturbation
public import MathEconLib.GameTheory.Stochastic.UniformPayoff

/-!
# A direct argument at exposed punishment values

Use the ordinary one-round game with each player's punishment value as tomorrow's
payoff. Each player can secure today's floor. Thus if every departure decreases a
positive weighted sum of the floors in expectation, all equilibria stay. The very
same inequality tests every minimal departure, giving the price argument directly.
-/

@[expose] public section

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Finset Discounted Occupation Index Game.Top Nested MathEconLib.Probability

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {C B : Finset S} {c l : I → ℝ}

private def ordinaryDevice (m : S → I → ℝ) (c l : I → ℝ) : Device I S where
  r := 1
  pos := zero_lt_one
  low i t := m t i - c i
  high i t := m t i - c i
  ray _ _ := 0
  ratio _ _ := 1
  positive _ _ := zero_lt_one
  diag _ := rfl
  w := l

/-- Solve a recurrent part of a level set of the punishment vector. The weights
need only penalize departures *in expectation*, and only at the states in B. -/
theorem Data.statewise_of_exit_loss (D : G.Data)
    (common : ∀ t ∈ C, D.m t = c) (pos : ∀ i, 0 < l i)
    (loss : ∀ s ∈ B, ∀ x : Mix A s,
      0 ≤ (transition G x).mean (fun t => tilt l (D.m t - c)) → G.Stays C x)
    {κ : ℝ} (hk : 0 < κ) (bot : FiniteGraph.BottomIn (G.Edge D.m c κ C) C B)
    (routes : ∀ ρ, 0 < ρ → G.Communicates D.m c ρ B)
    (s₀ : S) (hs₀ : s₀ ∈ B) : G.Statewise s₀ := by
  let R := ordinaryDevice D.m c l
  have sound {K : Finset S} (sub : K ⊆ C) : R.Sound D.m 0 c K :=
    ⟨fun i => (pos i).le, fun i _ t ht => by rw [common t (sub ht), add_zero],
      fun i t ht => by simp [R, ordinaryDevice, common t (sub ht)],
      fun i t => by simp only [R, ordinaryDevice, outside]; split <;> norm_num,
      fun i t => by simp [R, ordinaryDevice]⟩
  have closed (s) (hs : s ∈ B) (x y : Mix A s)
      (hy : 0 ≤ (joint y).mean (R.F G s x)) : G.Stays C y := by
    apply loss s hs y
    rw [transition_mean]
    convert hy using 2
    funext a
    unfold Device.F Device.density Device.factor Device.inc
    simp only [R, ordinaryDevice,
      interp_self, Law.const, div_one, prod_const_one, one_mul]
    exact mean_linear (G.move s a) univ l (fun i t => D.m t i - c i)
  apply (sound bot.2.1).top (D := D) pos _ _ (by simpa using routes) s₀ hs₀
  · intro s hs x hx a H q π ex _ _
    by_contra! h
    have stay := closed s hs x _ h
    have safe := (sound bot.2.1).safe hx
    obtain ⟨t, ht, nt⟩ := ex.escapes bot hk hs ⟨safe.1.mono bot.2.1, safe.2⟩
    have hpos := mul_pos ex.positive ht
    rw [← ex.exit t, ite_eq_right (fun h => nt (bot.2.1 h))] at hpos
    exact nt (stay t hpos)
  · intro s hs
    have all : R.Z G B s = eqSet (R.score G s) := by
      refine Set.Subset.antisymm Set.inter_subset_left fun x hx => ⟨hx, hazard_zero ?_⟩
      have st := closed s hs x x ((sound bot.2.1).positive hs hx)
      exact neutral_stay bot hk hs ((sound (Subset.refl C)).safe ⟨hx,hazard_zero st⟩)
    rw [all, ind_all (R.continuous_score G s)]
    exact one_ne_zero

/-- Every nonempty set closed under all actions contains a solved state.
This uses the ordinary game alone, without following any branch of equilibria. -/
theorem exists_statewise_of_closed (G : Game A) {H : Finset S} (hne : H.Nonempty)
    (closed : ∀ s ∈ H, ∀ a t, 0 < (G.move s a).mass t → t ∈ H) :
    ∃ s ∈ H, G.Statewise s := by
  classical
  obtain ⟨D⟩ := G.exists_data
  obtain ⟨u, hu, l, pos, strict⟩ :=
    exists_positive_exposure hne (fun t _ => D.bound t)
  let C := H.filter fun t => D.m t = D.m u
  have ne : C.Nonempty := ⟨u, mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨B, routes, κ, hk, bot⟩ := bottom_routes G D.m (D.m u) 0 ne
  obtain ⟨s, hs⟩ := bot.1
  refine ⟨s, (mem_filter.mp (bot.2.1 hs)).1, D.statewise_of_exit_loss
    (fun _ ht => (mem_filter.mp ht).2) pos ?_ hk bot (by simpa using routes) s hs⟩
  intro v hv x hx
  have stay : G.Stays H x := by
    apply hazard_closed
    rw [hazard,transition_mean]
    refine (Law.mono _ (g := fun _ => 0) ?_).trans_eq (Law.const _ 0)
    intro a
    refine (Law.mono_support _ (g := fun _ => 0) ?_).trans_eq (Law.const _ 0)
    exact fun t ht => (ite_eq_left (closed v (mem_filter.mp (bot.2.1 hv)).1 a t ht)).le
  have nonpos (t) (ht : 0 < (transition G x).mass t) : tilt l (D.m t - D.m u) ≤ 0 := by
    by_cases eq : D.m t = D.m u
    · simp [eq, tilt]
    exact (strict t (stay t ht) eq).le
  intro t ht
  refine mem_filter.mpr ⟨stay t ht, by_contra fun ne => ?_⟩
  exact (strict t (stay t ht) ne).ne ((transition G x).at_ceiling hx nonpos t ht)

/-- If every set in which play can be kept contains a nonempty set closed under
*all* actions, the two maximum arguments suffice for all starting states. -/
theorem uniform_of_closed_subsets (G : Game A)
    (h : ∀ C : Finset S, C.Nonempty →
      (∀ s ∈ C, ∃ a, ∀ t, 0 < (G.move s a).mass t → t ∈ C) →
      ∃ H ⊆ C, H.Nonempty ∧ ∀ s ∈ H, ∀ a t, 0 < (G.move s a).mass t → t ∈ H) :
    ∃ v, (∀ s i, |v s i| ≤ G.B) ∧ G.IsUniformEquilibriumPayoff v := by
  apply G.uniform_of_statewise
  intro s
  rcases isEmpty_or_nonempty I with emp | players
  · intro ε _
    exact ⟨fun _ => 0,fun i => isEmptyElim i,fun i => isEmptyElim i,1,Nat.one_pos,
      fun _ _ i => isEmptyElim i⟩
  by_contra hn
  obtain ⟨D⟩ := G.exists_data
  obtain ⟨u, _, _, _, C, _, ne, _, eq⟩ := D.hardest_states ⟨s,hn⟩
  have inside (t) (ht : t ∈ C) : ∃ a, ∀ r, 0 < (G.move t a).mass r → r ∈ C := by
    obtain ⟨_, _, _, ⟨x,hx⟩, all⟩ := eq t ht
    obtain ⟨a,ha⟩ := (joint x).some_mass
    exact ⟨a, fun r hr => (all x hx).1 r (reachable ha hr)⟩
  obtain ⟨H, sub, nh, closed⟩ := h C ne inside
  obtain ⟨t, ht, done⟩ := G.exists_statewise_of_closed nh closed
  exact (eq t (sub ht)).1 done

end MathEconLib.GameTheory.Stochastic.Game
end
