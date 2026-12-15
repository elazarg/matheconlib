/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Top.Tests

/-!
# Top Guardian

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Guardian

/-! A row with one controller. The opponents use their designated
actions. Any supported controller distribution protecting against each
one-opponent change must give the other players strict outside tests. -/
section
open Finset Filter Topology Discounted Game.Occupation Game.Top Index

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S} {s : S}

/-- Reference payoff for evaluating departures from the set. -/
def reference (G : Game A) (m : S → I → ℝ) (c : I → ℝ)
    (s : S) (i : I) (z : Joint A s) :=
  (G.move s z).mean (fun t => m t i) - c i

/-- Fix all actions except those of the designated player. -/
def baseline (a : Joint A s) (k : I) (x : Mix A s) : Mix A s :=
  Function.update (fun j => pointMass (a j)) k (x k)

/-- The designated player mixes only among the listed actions. -/
def Internal (k : I) (D : Finset (A s k)) (x : Mix A s) :=
  ∀ d, 0 < (x k).mass d → d ∈ D

/-- Lower bounds on expected scores after another player's deviation. -/
def Protect (a : Joint A s) (k : I) (x : Mix A s) (g : Joint A s → ℝ) (u : ℝ) :=
  ∀ j, j ≠ k → ∀ d, -u ≤ (play j (baseline a k x) d).mean g

/-- A base action and a controller with a menu of admissible moves. -/
structure Row (G : Game A) (m : S → I → ℝ) (c : I → ℝ) (C : Finset S) (s : S) where
  /-- Player who can vary the action in this row. -/
  k : I
  /-- Base joint action. -/
  a : Joint A s
  /-- Actions available to the controller. -/
  D : Finset (A s k)
  stay : ∀ d ∈ D, ∀ t, 0 < (G.move s (Function.update a k d)).mass t → t ∈ C
  excluded : ∀ d ∉ D, reference G m c s k (Function.update a k d) < 0
  strict : ∀ x : Mix A s, Internal k D x → Protect a k x (reference G m c s k) 0 →
    ∀ j, j ≠ k → ∀ d, d ≠ a j →
      (play j (baseline a k x) d).mean (reference G m c s j) < 0

section
omit [Fintype S]

omit [Fintype I] in
theorem baseline_cont (a : Joint A s) (k : I) : Continuous (baseline a k) :=
  continuous_const.update k (continuous_apply k)

omit [Fintype I] in
theorem baseline_other (a : Joint A s) (k : I) (x : Mix A s) (j : I) (h : j ≠ k) :
    baseline a k x j = pointMass (a j) := Function.update_of_ne h _ _

omit [Fintype I] in
theorem baseline_own (a : Joint A s) (k : I) (x : Mix A s) :
    baseline a k x k = x k := Function.update_self _ _ _

theorem at_corner (a : Joint A s) (k : I) (x : Mix A s) (d : A s k) (f : Joint A s → ℝ) :
    (play k (baseline a k x) d).mean f = f (Function.update a k d) := by
  refine (Law.congr_support _ ?_).trans (Law.const _ _)
  intro z hz
  have eq : z = Function.update a k d := by
    funext j
    by_cases hj : j = k
    · subst j
      rw [Function.update_self]
      exact (play_pos hz).1
    rw [Function.update_of_ne hj]
    have hp := (play_pos hz).2 j hj
    rw [baseline_other a k x j hj] at hp
    by_contra hn
    simp [pointMass,hn] at hp
  rw [eq]

theorem baseline_mean (a : Joint A s) (k : I) (x : Mix A s) (f : Joint A s → ℝ) :
    (joint (baseline a k x)).mean f = (x k).mean (fun d => f (Function.update a k d)) := by
  rw [disintegrate k]
  simp only [at_corner,baseline_own]

theorem unchanged (a : Joint A s) (k : I) (x : Mix A s) {j : I} (hj : j ≠ k) :
    play j (baseline a k x) (a j) = joint (baseline a k x) := by
  unfold play
  rw [← baseline_other a k x j hj,Function.update_eq_self]

end

namespace Row
variable (R : Row G m c C s)

theorem stays {x : Mix A s} (hx : Internal R.k R.D x) :
    ∀ t, 0 < (transition G (baseline R.a R.k x)).mass t → t ∈ C := by
  intro t ht
  by_contra hn
  change 0 < (joint (baseline R.a R.k x)).mean _ at ht
  rw [baseline_mean] at ht
  exact ht.not_ge (((x R.k).mono_support (g := fun _ => 0) fun d hd =>
    le_of_not_gt fun h => hn (R.stay d (hx d hd) t h)).trans ((x R.k).const 0).le)

theorem neutral (hc : ∀ t ∈ C, m t = c) {x : Mix A s} (hx : Internal R.k R.D x)
    (i : I) : (joint (baseline R.a R.k x)).mean (reference G m c s i) = 0 := by
  unfold reference
  rw [Law.sub,Law.const,← transition_mean,sub_eq_zero]
  exact ((transition G _).congr_support
    (fun t ht => congrFun (hc t (R.stays hx t ht)) i)).trans (Law.const _ _)

theorem good (hc : ∀ t ∈ C, m t = c)
    {x : Mix A s} (hx : Internal R.k R.D x)
    (h : ∀ j, j ≠ R.k → ∀ d, d ≠ R.a j →
        (play j (baseline R.a R.k x) d).mean (reference G m c s j) < 0) :
    G.Admits m c 0 C (baseline R.a R.k x) := by
  refine ⟨R.stays hx,?_⟩
  intro j d
  rw [add_zero]
  suffices hh : (play j (baseline R.a R.k x) d).mean (reference G m c s j) ≤ 0 by
    unfold reference at hh
    rw [Law.sub,Law.const] at hh
    exact sub_nonpos.mp hh
  by_cases hj : j = R.k
  · subst j
    rw [at_corner]
    by_cases hd : d ∈ R.D
    · unfold reference
      exact sub_nonpos.mpr (((G.move _ _).congr_support
        (fun t ht => congrFun (hc t (R.stay _ hd t ht)) R.k)).trans (Law.const _ _)).le
    exact (R.excluded _ hd).le
  by_cases hd : d = R.a j
  · rw [hd,unchanged _ _ _ hj,R.neutral hc hx]
  exact (h _ hj d hd).le

end Row
end

/-! Sweep through the opponents' possible deviations, continuously moving
towards each one that hurts the controller. At the reference payoffs every
supported best response must break even, so the sweep cannot move at all. -/
section
open Finset Filter Topology Discounted Game.Occupation Game.Top Index

variable {I S : Type} [Fintype I] [DecidableEq I]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {s : S}

theorem select {P : Type} [TopologicalSpace P] (p : P) (a : Joint A s) (k : I)
    (D : Finset (A s k)) (f : P → Joint A s → ℝ) (hf : Continuous f)
    (keep : ∀ d ∈ D, f p (Function.update a k d) = 0)
    (exc : ∀ d ∉ D, f p (Function.update a k d) < 0)
    (Q : P → Mix A s → Prop)
    (good : ∀ x, Internal k D x → Protect a k x (f p) 0 →
      ∀ᶠ z : P × Mix A s in 𝓝 (p, x), Q z.1 z.2) :
    ∀ᶠ t in 𝓝 p, (∀ z : Mix A s, ∃ d, 0 ≤ (play k z d).mean (f t)) →
      ∃ x : Mix A s, Internal k D x ∧ Q t x ∧
        0 ≤ (joint (baseline a k x)).mean (f t) ∧ (t = p → Protect a k x (f p) 0) := by
  classical
  let H := (univ : Finset (Σ i, A s i)).filter fun v => v.1 ≠ k
  obtain ⟨y,hy,fixed,desc⟩ := exists_product_descent
    ((baseline_cont a k).comp (continuous_snd (X := P) (Y := Mix A s)))
    (hf.comp continuous_fst) k H (fun _ hv => (mem_filter.mp hv).2)
  let g (z : P × Mix A s) (i : I) (d : A s i) := (play i (y z) d).mean (f z.1)
  have cg (i : I) (d : A s i) : Continuous (fun z => g z i d) :=
    cont_product_mean (hy.update i continuous_const) (hf.comp continuous_fst)
  let ok (z : P × Mix A s) := ∀ d, 0 < (z.2 k).mass d → 0 ≤ g z k d
  have lower (z) (hz : ok z) : 0 ≤ (joint (y z)).mean (f z.1) := by
    rw [disintegrate k, show y z k = z.2 k from (fixed z).trans (baseline_own _ _ _)]
    exact ((z.2 k).const 0).symm.le.trans (Law.mono_support _ hz)
  have at_ref (x : Mix A s) (hx : ok (p,x)) :
      y (p,x) = baseline a k x ∧ Protect a k x (f p) 0 := by
    have upper : (joint (baseline a k x)).mean (f p) ≤ 0 := by
      rw [baseline_mean]
      refine ((x k).mono (g := fun _ => 0) ?_).trans ((x k).const _).le
      intro d
      by_cases hd : d ∈ D
      · exact (keep d hd).le
      exact (exc d hd).le
    rcases desc (p,x) with lt | ⟨same,safe⟩
    · exact ((lower _ hx).not_gt (lt.trans_le upper)).elim
    have nonneg := lower _ hx
    change y (p,x) = baseline a k x at same
    rw [same] at nonneg
    refine ⟨same,fun j hj d => ?_⟩
    rw [neg_zero]
    exact nonneg.trans (safe ⟨j,d⟩ (mem_filter.mpr ⟨mem_univ _,hj⟩))
  have near : ∀ᶠ t in 𝓝 p, ∀ x ∈ (Set.univ : Set (Mix A s)), ok (t,x) → Internal k D x ∧ Q t x := by
    refine isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun t x => ok (t,x) → Internal k D x ∧ Q t x) ?_
    intro x _
    by_cases hx : ok (p,x)
    · obtain ⟨same,hp⟩ := at_ref x hx
      have neg : ∀ᶠ z in 𝓝 (p,x), ∀ d ∉ D, g z k d < 0 := by
        refine eventually_all.mpr fun d => eventually_all.mpr fun hd => ?_
        have lt : g (p,x) k d < 0 := by
          simp only [g,same,at_corner]
          exact exc d hd
        exact ((cg k d).tendsto _).eventually (gt_mem_nhds lt)
      have inner : ∀ᶠ z in 𝓝 (p,x), ok z → Internal k D z.2 :=
        neg.mono fun z hz h d hd => by_contra fun he => (h d hd).not_gt (hz d he)
      exact (inner.and (good x (inner.self_of_nhds hx) hp)).mono fun z h ok => ⟨h.1 ok,h.2⟩
    unfold ok at hx
    push Not at hx
    obtain ⟨d,hd,hn⟩ := hx
    have cm : Continuous (fun z : P × Mix A s => (z.2 k).mass d) :=
      (continuous_mass d).comp ((continuous_apply k).comp continuous_snd)
    filter_upwards [(cm.tendsto (p,x)).eventually (lt_mem_nhds hd),
      ((cg k d).tendsto (p,x)).eventually (gt_mem_nhds hn)] with z h h' ok
    exact ((ok d h).not_gt h').elim
  filter_upwards [near] with t ht best
  have cont : Continuous (fun x : Mix A s => g (t,x)) :=
    continuous_pi fun i => continuous_pi fun d =>
      (cg i d).comp (continuous_const.prodMk continuous_id)
  obtain ⟨x,hx⟩ := eqSet_nonempty (g := fun x => g (t,x)) cont
  obtain ⟨d,hd⟩ := best (y (t,x))
  have yes : ok (t,x) := fun e he => hd.trans (hx k e he d)
  obtain ⟨hi,hq⟩ := ht x (Set.mem_univ _) yes
  refine ⟨x,hi,hq,?_,fun eq => by subst t; exact (at_ref x yes).2⟩
  rcases desc (t,x) with h | ⟨same,_⟩
  · exact (lower _ yes).trans h.le
  exact (lower _ yes).trans_eq (congrArg (fun w => (joint w).mean (f t)) same)

variable [Fintype S] {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}

theorem Row.selection (R : Row G m c C s) (hc : ∀ t ∈ C, m t = c) :
    ∀ᶠ f in 𝓝 (reference G m c s), (∀ i z, ∃ d, 0 ≤ (play i z d).mean (f i)) →
      ∃ x : Mix A s, G.Admits m c 0 C x ∧ ∀ i, 0 ≤ (joint x).mean (f i) := by
  let g := reference G m c s
  let Q (f : I → Joint A s → ℝ) (x : Mix A s) := ∀ j, j ≠ R.k → ∀ d, d ≠ R.a j →
    (play j (baseline R.a R.k x) d).mean (g j) < 0 ∧
    (play j (baseline R.a R.k x) d).mean (f j) < 0
  have keep (d) (hd : d ∈ R.D) : g R.k (Function.update R.a R.k d) = 0 :=
    sub_eq_zero.mpr (((G.move _ _).congr_support
      (fun t ht => congrFun (hc t (R.stay _ hd t ht)) R.k)).trans (Law.const _ _))
  have sel := select g R.a R.k R.D (fun f => f R.k) (continuous_apply _) keep R.excluded Q (by
    intro x hi hp
    unfold Q
    refine eventually_all.mpr fun j => eventually_all.mpr fun hj =>
      eventually_all.mpr fun d => eventually_all.mpr fun hd => ?_
    have ct : Continuous (fun z : (I → Joint A s → ℝ) × Mix A s =>
        (play j (baseline R.a R.k z.2) d).mean (z.1 j)) :=
      cont_product_mean (((baseline_cont _ _).comp continuous_snd).update j continuous_const)
        ((continuous_apply j).comp continuous_fst)
    have h := R.strict x hi hp j hj d hd
    exact (((continuous_play_mean j _ d).comp ((baseline_cont _ _).comp continuous_snd)
      ).tendsto (g,x) |>.eventually (gt_mem_nhds h)).and
        ((ct.tendsto (g,x)).eventually (gt_mem_nhds h)))
  filter_upwards [sel] with f hf h
  obtain ⟨x,hi,strict,low,_⟩ := hf (h R.k)
  refine ⟨_,R.good hc hi (fun j hj d hd => (strict j hj d hd).1),fun i => ?_⟩
  by_cases hn : i = R.k
  · subst i
    exact low
  obtain ⟨d,hd⟩ := h i (baseline R.a R.k x)
  by_cases he : d = R.a i
  · rwa [he,unchanged _ _ _ hn] at hd
  exact ((strict i hn d he).2.not_ge hd).elim

end

/-! A product prescription on the top class has nonnegative residuals
for every sufficiently small positive discount. Each retained corner,
including corners absent from the prescription, gives a safe arc. -/
section
open Finset Filter Topology Discounted Game.Occupation Game.Top

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S} {s : S}

/-- Discounted Bellman residual at a pure joint action. -/
def residual (G : Game A) (γ : ℝ) (s : S) (i : I) (a : Joint A s) :=
  payoff G i γ (value G i γ) s a - (1+γ) * value G i γ s

theorem residual_limit (hm : Converges G m) (hs : m s = c) (i : I) (a : Joint A s) :
    Tendsto (fun γ => residual G γ s i a) (𝓝[>] 0) (𝓝 (reference G m c s i a)) := by
  have hz : Tendsto (fun γ : ℝ => γ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hw := tendsto_pi_nhds.mp (hm i)
  have ht : Tendsto (fun γ => (G.move s a).mean (value G i γ)) (𝓝[>] 0)
      (𝓝 ((G.move s a).mean (fun t => m t i))) :=
    tendsto_finsetSum _ fun t _ => (hw t).const_mul _
  simpa only [zero_mul,zero_add,add_zero,one_mul,residual,payoff,hs,reference]
    using ((hz.mul_const (G.reward s a i)).add ht).sub ((hz.const_add 1).mul (hw s))

theorem residual_best {γ : ℝ} (hγ : 0 < γ) (i : I) (z : Mix A s) :
    ∃ d, 0 ≤ (play i z d).mean (residual G γ s i) := by
  obtain ⟨d,hd⟩ := (value_row G i hγ s).2 z
  exact ⟨d,by unfold residual; rw [Law.sub,Law.const]; exact sub_nonneg.mpr hd⟩

theorem prepare (hm : Converges G m) (hc : ∀ t ∈ C, m t = c)
    (rows : ∀ t ∈ C, Nonempty (Row G m c C t)) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ t ∈ C,
      ∃ x : Mix A t, G.Admits m c 0 C x ∧ ∀ i, 0 ≤ (joint x).mean (residual G γ t i) := by
  refine C.eventually_all.mpr fun t ht => ?_
  obtain ⟨R⟩ := rows t ht
  have lim : Tendsto (fun γ => residual G γ t) (𝓝[>] 0) (𝓝 (reference G m c t)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun a => residual_limit hm (hc t ht) i a
  filter_upwards [lim.eventually (R.selection hc), self_mem_nhdsWithin] with γ h hγ
  exact h (residual_best hγ)

end

end MathEconLib.GameTheory.Stochastic.Game.Guardian
end
