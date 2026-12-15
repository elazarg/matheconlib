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

/-- In an unresolved set, a strict maximum of a weighted sum of floors
must admit a transition leaving the set without decreasing that sum. -/
theorem Data.exposed_exit (D : G.Data) {H : Finset S} {u : S}
    (live : ∀ t ∈ H, ¬ G.Statewise t) (hu : u ∈ H) (pos : ∀ i, 0 < l i)
    (strict : ∀ t ∈ H, D.m t ≠ D.m u → tilt l (D.m t - D.m u) < 0) :
    ∃ s ∈ H, ∃ x : Mix A s, ¬ G.Stays H x ∧
      0 ≤ (transition G x).mean (fun t => tilt l (D.m t - D.m u)) := by
  classical
  by_contra! hn
  let C := H.filter fun t => D.m t = D.m u
  have ne : C.Nonempty := ⟨u, mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨B, routes, κ, hk, bot⟩ := bottom_routes G D.m (D.m u) 0 ne
  obtain ⟨s, hs⟩ := bot.1
  apply live s (mem_filter.mp (bot.2.1 hs)).1
  refine D.statewise_of_exit_loss (fun _ ht => (mem_filter.mp ht).2) pos ?_ hk bot
    (by simpa using routes) s hs
  intro v hv x hx
  have stay : G.Stays H x := by_contra fun h => hx.not_gt (hn v (mem_filter.mp (bot.2.1 hv)).1 x h)
  have nonpos (t) (ht : 0 < (transition G x).mass t) : tilt l (D.m t - D.m u) ≤ 0 := by
    by_cases eq : D.m t = D.m u
    · simp [eq, tilt]
    exact (strict t (stay t ht) eq).le
  intro t ht
  refine mem_filter.mpr ⟨stay t ht, by_contra fun ne => ?_⟩
  exact (strict t (stay t ht) ne).ne ((transition G x).at_ceiling hx nonpos t ht)

/-- Every unresolved set admits some way out. -/
theorem Data.escape (D : G.Data) {H : Finset S} (hne : H.Nonempty)
    (live : ∀ t ∈ H, ¬ G.Statewise t) : ∃ s ∈ H, ∃ x : Mix A s, ¬ G.Stays H x := by
  obtain ⟨u, hu, _, pos, strict⟩ := exists_positive_exposure hne (fun t _ => D.bound t)
  obtain ⟨s,hs,x,out,_⟩ := D.exposed_exit live hu pos strict
  exact ⟨s,hs,x,out⟩

/-- Every nonempty set closed under all actions contains a solved state. -/
theorem exists_statewise_of_closed (G : Game A) {H : Finset S} (hne : H.Nonempty)
    (closed : ∀ s ∈ H, ∀ a t, 0 < (G.move s a).mass t → t ∈ H) :
    ∃ s ∈ H, G.Statewise s := by
  by_contra! live
  obtain ⟨D⟩ := G.exists_data
  obtain ⟨s,hs,x,out⟩ := D.escape hne live
  apply out
  intro t ht
  by_contra hn
  exact ht.not_ge (((joint x).mono (g := fun _ => 0) fun a =>
    le_of_not_gt fun h => hn (closed _ hs a t h)).trans_eq (Law.const _ _))

/-- If every conditional exit pays at most b in each coordinate, no
unresolved state can have a punishment value above b. -/
theorem Data.floor_le_exit (D : G.Data) {H : Finset S} {b : I → ℝ}
    (live : ∀ t ∈ H, ¬ G.Statewise t)
    (bound : ∀ s ∈ H, ∀ x : Mix A s, ¬ G.Stays H x →
      ∃ q p, 0 < q ∧ G.Exit H x q p ∧ ∀ i, p.mean (fun t => D.m t i) ≤ b i)
    (s : S) (hs : s ∈ H) (i : I) : D.m s i ≤ b i := by
  classical
  by_contra! hi
  obtain ⟨u,hu,l,pos,lt,strict⟩ :=
    exists_positive_exposure_above (fun t _ => D.bound t) hs hi
  obtain ⟨v,hv,x,out,hx⟩ := D.exposed_exit live hu pos strict
  obtain ⟨q,p,hq,ex,le⟩ := bound v hv x out
  let f t := tilt l (D.m t - D.m u)
  have step : 0 ≤ q * p.mean f := by
    rw [← ex.mean f,forecast,← transition_mean]
    refine hx.trans (Law.mono _ fun t => ?_)
    split
    · next ht =>
      by_cases eq : D.m t = D.m u
      · simp [eq,tilt]
      exact (strict t ht eq).le
    exact le_rfl
  apply lt.not_ge
  refine (nonneg_of_mul_nonneg_right step hq).trans ?_
  rw [← tilt_mean p l (fun t => D.m t - D.m u)]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (pos j).le
  simp only [Pi.sub_apply, Law.sub, Law.const]
  exact sub_le_sub (le j) le_rfl

/-- In each viable set, look for a nonempty subset H with one common
conditional exit law. The chance of leaving H can be arbitrary. Whenever
positive, it must give some chance of leaving the original set as well. -/
theorem uniform_of_common_exit (G : Game A)
    (h : ∀ C : Finset S, C.Nonempty →
      (∀ s ∈ C, ∃ a, ∀ t, 0 < (G.move s a).mass t → t ∈ C) →
      ∃ H ⊆ C, H.Nonempty ∧ ∃ p : Law S, ∀ s ∈ H, ∀ x : Mix A s, ¬ G.Stays H x →
        ¬ G.Stays C x ∧ ∃ q, 0 < q ∧ G.Exit H x q p) :
    ∃ v, (∀ s i, |v s i| ≤ G.B) ∧ G.IsUniformEquilibriumPayoff v := by
  classical
  apply G.uniform_of_statewise
  intro s
  rcases isEmpty_or_nonempty I with emp | players
  · intro ε _
    exact ⟨fun _ => 0,fun i => isEmptyElim i,fun i => isEmptyElim i,1,Nat.one_pos,
      fun _ _ i => isEmptyElim i⟩
  by_contra hn
  obtain ⟨D⟩ := G.exists_data
  obtain ⟨u,input,minimum,a,C,_,ne,cap,eq⟩ := D.hardest_states ⟨s,hn⟩
  have inside (t) (ht : t ∈ C) : ∃ a, ∀ r, 0 < (G.move t a).mass r → r ∈ C := by
    obtain ⟨_, _, _, _, ⟨x,hx⟩, all⟩ := eq t ht
    obtain ⟨a,ha⟩ := (joint x).some_mass
    exact ⟨a, fun r hr => (all x hx).1 r (reachable ha hr)⟩
  obtain ⟨H,sub,nh,p,exits⟩ := h C ne inside
  have live (t) (ht : t ∈ H) := (eq t (sub ht)).1
  let w := fun i => p.mean (fun t => u t i)
  have floor : ∀ t ∈ H, ∀ i, D.m t i ≤ w i := D.floor_le_exit live (by
    intro t ht x out
    obtain ⟨_,q,hq,ex⟩ := exits _ ht x out
    exact ⟨q,p,hq,ex,fun i => p.mono fun r => by simpa using (input.box le_rfl r i).1⟩)
  let v := fun t => if t ∈ H then w else u t
  have box (t) (ht : t ∈ H) : w ∈ D.box 0 t := fun i => ⟨by simpa using floor t ht i,
    (p.mono (fun r => (input.box le_rfl r i).2)).trans_eq (p.const _)⟩
  have iv : D.Inputs 0 v := by
    intro t
    unfold v
    split
    · next ht => exact ⟨fun h => (live t ht h).elim,fun _ => box t ht⟩
    exact input t
  have avg (t) (ht : t ∈ H) (x : Mix A t) : G.output v x = w := by
    funext i
    by_cases st : G.Stays H x
    · exact (Law.congr_support _ (fun r hr => congrFun (ite_eq_left (st r hr)) i)).trans
        (Law.const _ _)
    obtain ⟨_,q,hq,ex⟩ := exits _ ht x st
    rw [output,ex.average (k := w i) (fun r hr => by simp [v,hr]),Law.sub,Law.const]
    have e : p.mean (fun r => v r i) = w i :=
      p.congr_support fun r hr => congrFun (ite_eq_right (ex.outside hq r hr)) i
    rw [e,sub_self,mul_zero,add_zero]
  let F t := G.live (G.cost 0) t (v t)
  obtain ⟨r,hr,maxF⟩ := H.exists_max_image F nh
  let K := H.filter fun t => F t = F r
  obtain ⟨t,ht,x,out⟩ := D.escape (show K.Nonempty from ⟨r,mem_filter.mpr ⟨hr,rfl⟩⟩)
    (fun t ht => live t (mem_filter.mp ht).1)
  obtain ⟨th,top⟩ := mem_filter.mp ht
  have opt : x ∈ eqSet (G.ordinary t v) := by
    intro i d _ e
    have each (b : A t i) : G.ordinary t v x i b = w i := by
      have e := congrFun (avg t th (Function.update x i (pointMass b))) i
      rwa [output,transition_mean] at e
    exact (each e).le.trans (each d).ge
  have step : G.cost 0 t w ≤ (transition G x).mean F := by
    rw [← avg t th x,transition_mean]
    simpa only [forecast,add_zero,F] using
      (iv.feasible le_rfl zero_le_one opt).shifted_cost D.caps le_rfl zero_le_one
        (z := 0) (by simp)
  have here : F t = G.cost 0 t w := by simp [F,Game.live,live t th,v,th]
  have ub : a ≤ F t := by
    rw [here,← (eq t (sub th)).2.1]
    exact minimum t (live _ th) (box t th)
  have high (z) (_ : 0 < (transition G x).mass z) : F z ≤ F t := by
    by_cases hz : z ∈ H
    · exact (maxF z hz).trans_eq top.symm
    by_cases done : G.Statewise z
    · have e : F z = 0 := by simp [F,Game.live,done]
      rw [e,here]
      exact G.cost_nonneg _ _ _
    exact (show F z = G.cost 0 z (u z) by simp [F,Game.live,done,v,hz]).le.trans
      ((cap z done).trans ub)
  have same := (transition G x).at_ceiling (here.le.trans step) high
  have leaves : ¬ G.Stays H x := fun st => out fun z hz =>
    mem_filter.mpr ⟨st _ hz,(same z hz).trans top⟩
  obtain ⟨outside,q,hq,ex⟩ := exits t th x leaves
  apply outside
  apply ex.trans_inside sub
  apply (eq t (sub th)).2.2.2.1 p (box t th)
  rw [← here,← p.const (F t)]
  refine (p.congr_support fun z hz => ?_).le
  have he := ex z
  rw [ite_eq_right (ex.outside hq z hz)] at he
  exact (same z ((mul_pos hq hz).trans_eq he.symm)).symm.trans
    (by simp only [F,v,ex.outside hq z hz,↓reduceIte])

/-- If every set in which play can be kept contains a nonempty set closed under
*all* actions, the two maximum arguments suffice for all starting states. -/
theorem uniform_of_closed_subsets (G : Game A)
    (h : ∀ C : Finset S, C.Nonempty →
      (∀ s ∈ C, ∃ a, ∀ t, 0 < (G.move s a).mass t → t ∈ C) →
      ∃ H ⊆ C, H.Nonempty ∧ ∀ s ∈ H, ∀ a t, 0 < (G.move s a).mass t → t ∈ H) :
    ∃ v, (∀ s i, |v s i| ≤ G.B) ∧ G.IsUniformEquilibriumPayoff v := by
  apply G.uniform_of_common_exit
  intro C ne inside
  obtain ⟨H,sub,nh,closed⟩ := h C ne inside
  obtain ⟨t,ht⟩ := nh
  refine ⟨H,sub,⟨t,ht⟩,pointMass t,fun s hs x out => (out ?_).elim⟩
  intro r hr
  by_contra hn
  exact hr.not_ge (((joint x).mono (g := fun _ => 0) fun a =>
    le_of_not_gt fun e => hn (closed _ hs a r e)).trans_eq (Law.const _ _))

/-- In a game with at most two states, any departure from a nonempty
set has only one possible destination. No restrictions on rewards,
random transitions or the number of players are needed. -/
theorem uniform_of_two_states (G : Game A) (size : Fintype.card S ≤ 2) :
    ∃ v, (∀ s i, |v s i| ≤ G.B) ∧ G.IsUniformEquilibriumPayoff v := by
  classical
  apply G.uniform_of_common_exit
  intro C ne _
  refine ⟨C,Subset.refl _,ne,?_⟩
  by_cases off : ∃ t, t ∉ C
  · obtain ⟨t,ht⟩ := off
    refine ⟨pointMass t,fun s _ x out => ⟨out,?_⟩⟩
    have hq : 0 < hazard G C x := lt_of_not_ge fun h => out (hazard_closed h)
    obtain ⟨p,ex⟩ := conditioned _ hq
    have small : (univ \ C).card ≤ 1 := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ]
      have h := card_pos.mpr ne
      omega
    have e : p = pointMass t := by
      apply law_one
      rw [← p.total]
      symm
      refine sum_eq_single_of_mem t (mem_univ t) fun z _ hn => ?_
      exact le_antisymm (le_of_not_gt fun hp => hn (card_le_one.mp small z
        (mem_sdiff.mpr ⟨mem_univ _,ex.outside hq z hp⟩) t (mem_sdiff.mpr ⟨mem_univ _,ht⟩)))
        (p.pos _)
    exact ⟨_,hq,e ▸ ex⟩
  obtain ⟨s,_⟩ := ne
  exact ⟨pointMass s,fun _ _ _ out => (out (fun t _ => by_contra fun ht => off ⟨t,ht⟩)).elim⟩

end MathEconLib.GameTheory.Stochastic.Game
end
