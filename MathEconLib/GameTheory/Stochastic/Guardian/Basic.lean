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

/-! A controller maximizes a perturbed reward against independent
admixtures of the opponents' choices. The opponents seek a violation
of the protective inequality, paying a fixed charge for each alternative. -/
section
open Finset Filter Topology Discounted Game.Occupation Game.Top Index
variable {I S : Type} [Fintype I] [DecidableEq I]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {s : S}

/-- A controller and a set of actions at which its reference payoff is zero. -/
structure Frame (A : S → I → Type) [∀ t i, Fintype (A t i)] (s : S) where
  /-- Player controlling the row. -/
  k : I
  /-- Reference joint action. -/
  a : Joint A s
  /-- Controller's admissible actions. -/
  D : Finset (A s k)
  /-- Score on joint actions. -/
  g : Joint A s → ℝ
  neutral : ∀ {x : Mix A s}, Internal k D x → (joint (baseline a k x)).mean g = 0

namespace Frame
variable (R : Frame A s) (q : unitInterval) (u : ℝ) (f : Joint A s → ℝ)

/-- Hybrid mixed choices for a specified subset. -/
def Y (x : Mix A s) (H : Finset I) := hybrid q (baseline R.a R.k x) x H

open Classical in
/-- Auxiliary stage game for implementing the row. -/
def game : Score A s := fun x j d =>
  if j = R.k then (play j (R.Y q x (univ.erase R.k)) d).mean f
  else if d = R.a j then 0
  else -(play j (baseline R.a R.k x) d).mean R.g - u

theorem game_cont : Continuous (R.game q u f) := by
  refine continuous_pi fun j => continuous_pi fun d => ?_
  by_cases hj : j = R.k
  · simp only [game,hj,↓reduceIte]
    exact (continuous_play_mean _ _ _).comp
      ((hybrid_cont _ (baseline_cont R.a R.k) (univ.erase R.k)).comp
        (continuous_const.prodMk continuous_id))
  by_cases hd : d = R.a j
  · simp only [game,hj,hd,↓reduceIte]
    exact continuous_const
  simp only [game,hj,hd,↓reduceIte]
  exact ((continuous_play_mean _ _ _).comp (baseline_cont _ _)).neg.sub continuous_const

variable {q u f} {x : Mix A s}
/-- The hybrid profiles preserve all deviation scores up to the tolerance. -/
def Close (q : unitInterval) (u : ℝ) (f : Joint A s → ℝ) (x : Mix A s) :=
  ∀ (H : Finset I) (j : I) (d : A s j),
    |(play j (R.Y q x H) d).mean f -
      (play j (baseline R.a R.k x) d).mean R.g| ≤ u/4

theorem controller (hx : x ∈ eqSet (R.game q u f))
    (h : ∀ z : Mix A s, ∃ d, 0 ≤ (play R.k z d).mean f) :
    0 ≤ (joint (R.Y q x (univ.erase R.k))).mean f ∧
    ∀ d, 0 < (x R.k).mass d → 0 ≤ (play R.k (R.Y q x (univ.erase R.k)) d).mean f := by
  obtain ⟨d,hd⟩ := h (R.Y q x (univ.erase R.k))
  have best (a : A s R.k) (ha : 0 < (x R.k).mass a) :
      0 ≤ (play R.k (R.Y q x (univ.erase R.k)) a).mean f := by
    have le := hx R.k a ha d
    simp only [game,↓reduceIte] at le
    exact hd.trans le
  refine ⟨?_,best⟩
  rw [disintegrate R.k,show R.Y q x (univ.erase R.k) R.k = x R.k by
    simp [Y,hybrid,baseline_own]]
  exact ((x R.k).const 0).symm.le.trans (Law.mono_support _ best)

theorem internal (hu : 0 < u) (hx : x ∈ eqSet (R.game q u f))
    (h : ∀ z : Mix A s, ∃ d, 0 ≤ (play R.k z d).mean f)
    (exc : ∀ d ∉ R.D, R.g (Function.update R.a R.k d) < -u)
    (close : R.Close q u f x) : Internal R.k R.D x := by
  intro d hd
  by_contra hn
  have cmp := (abs_le.mp (close (univ.erase R.k) R.k d)).2
  rw [at_corner] at cmp
  linarith only [hu,cmp,(R.controller hx h).2 d hd,exc d hn]

/-- Every opponent action that is actually offered as a change lowers
the controller's payoff, even after an arbitrary subset of other changes. -/
theorem penalty (hx : x ∈ eqSet (R.game q u f)) (hi : Internal R.k R.D x)
    (close : R.Close q u f x)
    (H : Finset I) (j : I) (hj : j ≠ R.k) (hj' : j ∉ H) (d : A s j)
    (hd : 0 < (x j).mass d) (hd' : d ≠ R.a j) :
    (play j (R.Y q x H) d).mean f ≤ (joint (R.Y q x H)).mean f - u / 2 := by
  have alt := hx j d hd (R.a j)
  simp only [game,hj,hd',↓reduceIte] at alt
  have ref := (abs_le.mp (close H j (R.a j))).1
  have eq : play j (R.Y q x H) (R.a j) = joint (R.Y q x H) := by
    have hj0 : R.Y q x H j = pointMass (R.a j) := by
      simp only [Y,hybrid,hj',↓reduceIte,baseline_other _ _ _ _ hj]
    unfold play
    rw [← hj0,Function.update_eq_self]
  rw [eq,unchanged _ _ _ hj,R.neutral hi] at ref
  linarith only [ref,alt,(abs_le.mp (close H j d)).2]

theorem reduction (hu : 0 < u)
    (hx : x ∈ eqSet (R.game q u f)) (hi : Internal R.k R.D x)
    (close : R.Close q u f x) (H : Finset I) (hk : R.k ∉ H) :
    (joint (R.Y q x H)).mean f ≤ (joint (baseline R.a R.k x)).mean f := by
  induction H using Finset.induction_on with
  | empty =>
    have eq : R.Y q x ∅ = baseline R.a R.k x := by funext j; simp [Y,hybrid]
    rw [eq]
  | @insert j H hj ih =>
    have ne : j ≠ R.k := fun e => hk (e ▸ mem_insert_self _ _)
    have cmp : (x j).mean (fun d => (play j (R.Y q x H) d).mean f) ≤
        (joint (R.Y q x H)).mean f := by
      refine (Law.mono_support _ ?_).trans (Law.const _ _).le
      intro d hd
      by_cases h : d = R.a j
      · have hj0 : R.Y q x H j = pointMass d := by
          simp [Y,hybrid,hj,h,baseline_other _ _ _ _ ne]
        unfold play
        rw [← hj0,Function.update_eq_self]
      exact (R.penalty hx hi close H j ne hj d hd h).trans (by linarith)
    rw [Y,joint,hybrid_step _ _ _ _ j hj]
    apply le_trans _ (ih (fun h => hk (mem_insert_of_mem h)))
    have hh := mul_le_mul_of_nonneg_left cmp q.2.1
    unfold Y play joint at hh
    unfold Y joint
    linarith only [hh]

theorem protective (hu : 0 < u)
    (hx : x ∈ eqSet (R.game q u f)) (hi : Internal R.k R.D x)
    (close : R.Close q u f x)
    (small : (joint (baseline R.a R.k x)).mean f < q.val * (u / 2))
    (h : ∀ z : Mix A s, ∃ d, 0 ≤ (play R.k z d).mean f) :
    Protect R.a R.k x R.g u := by
  intro j hj d
  by_cases hd : d = R.a j
  · rw [hd,unchanged _ _ _ hj,R.neutral hi]
    linarith
  by_cases hp : 0 < (x j).mass (R.a j)
  · have cmp := hx j (R.a j) hp d
    simp only [game,hj,hd,↓reduceIte] at cmp
    linarith only [cmp]
  let H := (univ.erase R.k).erase j
  have hj' : j ∉ H := notMem_erase _ _
  have hk : R.k ∉ H := fun h => (notMem_erase _ _) ((mem_erase.mp h).2)
  have he : insert j H = univ.erase R.k := insert_erase (mem_erase.mpr ⟨hj,mem_univ _⟩)
  have cmp : (x j).mean (fun a => (play j (R.Y q x H) a).mean f) ≤
      (joint (R.Y q x H)).mean f - u/2 := by
    refine (Law.mono_support _ ?_).trans (Law.const _ _).le
    intro a ha
    exact R.penalty hx hi close H j hj hj' a ha (fun e => hp (e ▸ ha))
  have low := (R.controller hx h).1
  rw [← he,Y,joint,hybrid_step _ _ _ _ j hj'] at low
  have step := mul_le_mul_of_nonneg_left cmp q.2.1
  have le := R.reduction hu hx hi close H hk
  unfold Y play joint at step
  unfold Y joint at le
  unfold joint at small
  linarith only [step,low,small,le]

/-- Choose a controller mix with a nonnegative perturbed reward. It can also
satisfy any open condition shared by all exactly protective mixes. -/
theorem select [∀ s i, Nonempty (A s i)] (exc : ∀ d ∉ R.D, R.g (Function.update R.a R.k d) < 0)
    (P : ℝ → Mix A s → Prop)
    (localP : ∀ x, Internal R.k R.D x → Protect R.a R.k x R.g 0 →
      ∀ᶠ z : ℝ × Mix A s in 𝓝 (0, x), P z.1 z.2) :
    ∃ u : ℝ, 0 < u ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ u / 8 ∧ ∀ f : Joint A s → ℝ,
      (∀ z, ∃ d, 0 ≤ (play R.k z d).mean f) → (∀ a, |f a - R.g a| ≤ δ) →
      ∃ x : Mix A s, Internal R.k R.D x ∧ P u x ∧ 0 ≤ (joint (baseline R.a R.k x)).mean f := by
  have outside : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ d ∉ R.D, R.g (Function.update R.a R.k d) < -u := by
    refine eventually_all.mpr fun d => eventually_all.mpr fun hd => ?_
    exact continuous_neg.continuousAt.eventually (lt_mem_nhds (by simpa using exc d hd))
  let Q (u : ℝ) (x : Mix A s) := Internal R.k R.D x → Protect R.a R.k x R.g u → P u x
  have ev : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x ∈ Set.univ, Q u x := by
    refine isCompact_univ.eventually_forall_of_forall_eventually (P := Q) ?_
    intro x _
    by_cases hi : Internal R.k R.D x
    · by_cases hp : Protect R.a R.k x R.g 0
      · exact (localP x hi hp).mono fun _ hz _ _ => hz
      unfold Protect at hp
      push Not at hp
      obtain ⟨j,hj,d,hd⟩ := hp
      have hc : Continuous (fun z : ℝ × Mix A s =>
          (play j (baseline R.a R.k z.2) d).mean R.g + z.1) :=
        ((continuous_play_mean j _ d).comp ((baseline_cont R.a R.k).comp continuous_snd)).add
          continuous_fst
      filter_upwards [(hc.tendsto (0,x)).eventually (gt_mem_nhds
        (by simpa using hd))] with z hz _ hh
      exact ((hh _ hj d).not_gt (by linarith only [hz])).elim
    unfold Internal at hi
    push Not at hi
    obtain ⟨d,hp,hd⟩ := hi
    have h := ((continuous_mass d).comp ((continuous_apply R.k).comp
      (continuous_snd (X := ℝ) (Y := Mix A s)))).continuousAt (x := (0,x))
    filter_upwards [h.eventually (lt_mem_nhds hp)] with z hz hi'
    exact (hd (hi' d hz)).elim
  have pos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
  obtain ⟨u,hu,exc,hP⟩ := (pos.and ((outside.and ev).filter_mono nhdsWithin_le_nhds)).exists
  have near : ∀ᶠ q : unitInterval in 𝓝 0, ∀ x ∈ Set.univ, R.Close q (u/2) R.g x := by
    refine isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun q x => R.Close q (u/2) R.g x) ?_
    intro x _
    unfold Close
    refine eventually_all.mpr fun H => eventually_all.mpr fun j => eventually_all.mpr fun d => ?_
    have h := ((continuous_play_mean j R.g d).comp
      (hybrid_cont _ (baseline_cont R.a R.k) H)).sub
        ((continuous_play_mean j R.g d).comp ((baseline_cont R.a R.k).comp continuous_snd))
    exact (h.abs.tendsto (0,x)).eventually (ge_mem_nhds
      (by simpa [Y,hybrid_zero] using (show (0 : ℝ) < u/2/4 by positivity)))
  have : (𝓝[>] (0 : unitInterval)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  have qpos : ∀ᶠ q : unitInterval in 𝓝[>] 0, 0 < q := self_mem_nhdsWithin
  obtain ⟨q,hp,hq⟩ := (qpos.and (near.filter_mono nhdsWithin_le_nhds)).exists
  change 0 < q.val at hp
  let δ := q.val * u / 8
  have du : δ ≤ u / 8 := by unfold δ; gcongr; exact mul_le_of_le_one_left hu.le q.2.2
  refine ⟨u,hu,δ,by unfold δ; positivity,du,?_⟩
  intro f h hf
  obtain ⟨x,hx⟩ := eqSet_nonempty (R.game_cont q u f)
  have close : R.Close q u f x := by
    intro H j d
    have shift := add_le_add (mean_dist (play j (R.Y q x H) d) hf) (hq x (Set.mem_univ _) H j d)
    exact (abs_sub_le _ _ _).trans (shift.trans (by linarith only [du]))
  have hi := R.internal hu hx h exc close
  have small : (joint (baseline R.a R.k x)).mean f < q.val * (u/2) := by
    have hh := (abs_le.mp (mean_dist (joint (baseline R.a R.k x)) hf)).2
    rw [R.neutral hi] at hh
    unfold δ at hh
    linarith only [hh,mul_pos hp hu]
  have protect := R.protective hu hx hi close small h
  exact ⟨x,hi,hP x (Set.mem_univ _) hi protect,
    (R.controller hx h).1.trans (R.reduction hu hx hi close _ (notMem_erase _ _))⟩

end Frame
end

/-! Selection of a safe row with nonnegative discounted residuals.
The selection works for all sufficiently small perturbations of the
reference test that retain a nonnegative best response for each player. -/
section
open Finset Filter Topology Discounted Game.Occupation Game.Top Index

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S} {s : S}

namespace Row
variable (R : Row G m c C s)

theorem selection (hc : ∀ t ∈ C, m t = c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : I → Joint A s → ℝ,
      (∀ i z, ∃ d, 0 ≤ (play i z d).mean (f i)) →
      (∀ i a, |f i a - reference G m c s i a| ≤ δ) →
      ∃ x : Mix A s, Internal R.k R.D x ∧ G.Admits m c 0 C (baseline R.a R.k x) ∧
        ∀ i, 0 ≤ (joint (baseline R.a R.k x)).mean (f i) := by
  let T : Frame A s := ⟨R.k,R.a,R.D,reference G m c s R.k,fun h => R.neutral hc h R.k⟩
  let P := fun (u : ℝ) (x : Mix A s) => ∀ j, j ≠ R.k → ∀ d, d ≠ R.a j →
    (play j (baseline R.a R.k x) d).mean (reference G m c s j) < -u
  obtain ⟨u,hu,δ,hδ,du,sel⟩ := T.select R.excluded P (by
    intro x hi hp
    unfold P
    refine eventually_all.mpr fun j => eventually_all.mpr fun hj =>
      eventually_all.mpr fun d => eventually_all.mpr fun hd => ?_
    have ct : Continuous (fun z : ℝ × Mix A s =>
        (play j (baseline R.a R.k z.2) d).mean (reference G m c s j)) :=
      (continuous_play_mean j _ d).comp ((baseline_cont _ _).comp continuous_snd)
    exact (ct.tendsto (0,x)).eventually_lt (continuous_fst.neg.tendsto (0,x))
      (by simpa using R.strict x hi hp j hj d hd))
  refine ⟨δ,hδ,?_⟩
  intro f h hf
  obtain ⟨x,hi,strict,low⟩ := sel (f R.k) (h R.k) (hf R.k)
  refine ⟨x,hi,R.good hc hi (fun j hj d hd =>
    (strict j hj d hd).trans (neg_lt_zero.mpr hu)),?_⟩
  intro i
  by_cases hn : i = R.k
  · subst i
    exact low
  obtain ⟨d,hd⟩ := h i (baseline R.a R.k x)
  by_cases he : d = R.a i
  · rwa [he,unchanged _ _ _ hn] at hd
  have le := (abs_le.mp (mean_dist (play i (baseline R.a R.k x) d) (hf i))).2
  linarith only [le,du,hu,hd,strict i hn d he]

end Row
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
  obtain ⟨δ,hδ,sel⟩ := R.selection hc
  have close : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ i a,
      |residual G γ t i a - reference G m c t i a| ≤ δ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun a => ?_
    simpa only [Real.dist_eq] using
      (residual_limit hm (hc t ht) i a).eventually (Metric.closedBall_mem_nhds _ hδ)
  filter_upwards [close, self_mem_nhdsWithin] with γ h hγ
  obtain ⟨x,_,hg,hv⟩ := sel _ (residual_best hγ) h
  exact ⟨_,hg,hv⟩

end

end MathEconLib.GameTheory.Stochastic.Game.Guardian
end
