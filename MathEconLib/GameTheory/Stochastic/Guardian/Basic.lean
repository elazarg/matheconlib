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

theorem good (hc : ∀ t ∈ C, m t = c) (hs : s ∈ C)
    {x : Mix A s} (hx : Internal R.k R.D x)
    (h : ∀ j, j ≠ R.k → ∀ d, d ≠ R.a j →
        (play j (baseline R.a R.k x) d).mean (reference G m c s j) < 0) :
    Good G m C 0 s (baseline R.a R.k x) := by
  refine ⟨?_,R.stays hx⟩
  intro j d
  rw [hc _ hs,add_zero]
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

theorem margin :
    ∃ u : ℝ, 0 < u ∧
      (∀ d ∉ R.D, reference G m c s R.k (Function.update R.a R.k d) < -u) ∧
      ∀ x : Mix A s, Internal R.k R.D x →
        Protect R.a R.k x (reference G m c s R.k) u →
        ∀ j, j ≠ R.k → ∀ d, d ≠ R.a j →
          (play j (baseline R.a R.k x) d).mean (reference G m c s j) < -u := by
  have first : ∀ᶠ n in atTop, ∀ d ∉ R.D,
      reference G m c s R.k (Function.update R.a R.k d) < -scale n := by
    refine eventually_all.mpr fun d => ?_
    by_cases hd : d ∈ R.D
    · exact Eventually.of_forall fun _ h => (h hd).elim
    exact (scale_limit.neg.eventually
      (lt_mem_nhds (show reference G m c s R.k (Function.update R.a R.k d) < -(0 : ℝ)
        by simpa using R.excluded d hd))).mono fun _ h _ => h
  have other : ∀ᶠ n in atTop, ∀ x : Mix A s, Internal R.k R.D x →
      Protect R.a R.k x (reference G m c s R.k) (scale n) →
      ∀ j, j ≠ R.k → ∀ d, d ≠ R.a j →
        (play j (baseline R.a R.k x) d).mean (reference G m c s j) < -scale n := by
    let cond (u : ℝ) (x : Mix A s) :=
      Internal R.k R.D x → Protect R.a R.k x (reference G m c s R.k) u →
      ∀ j, j ≠ R.k → ∀ d, d ≠ R.a j →
        (play j (baseline R.a R.k x) d).mean (reference G m c s j) < -u
    have hc (j : I) (d : A s j) (i : I) :
        Continuous (fun z : ℝ × Mix A s => (play j (baseline R.a R.k z.2) d).mean
          (reference G m c s i) + z.1) :=
      ((continuous_play_mean j _ d).comp ((baseline_cont R.a R.k).comp continuous_snd)).add
        continuous_fst
    have ev : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x ∈ (Set.univ : Set (Mix A s)), cond u x := by
      refine isCompact_univ.eventually_forall_of_forall_eventually (P := cond) ?_
      intro x _
      by_cases hi : Internal R.k R.D x
      · by_cases hp : Protect R.a R.k x (reference G m c s R.k) 0
        · have hh : ∀ᶠ z : ℝ × Mix A s in 𝓝 (0,x), ∀ j, ∀ d : A s j,
              j ≠ R.k → d ≠ R.a j →
              (play j (baseline R.a R.k z.2) d).mean (reference G m c s j) < -z.1 := by
            refine eventually_all.mpr fun j => eventually_all.mpr fun d => ?_
            by_cases hj : j ≠ R.k ∧ d ≠ R.a j
            · have h := (hc j d j).continuousAt (x := (0,x))
              filter_upwards [h.eventually (gt_mem_nhds
                (by simpa using R.strict x hi hp j hj.1 d hj.2))] with z hz _ _
              linarith only [hz]
            exact Eventually.of_forall fun _ h h' => (hj ⟨h,h'⟩).elim
          exact hh.mono fun _ h _ _ j hj d hd => h j d hj hd
        unfold Protect at hp
        push Not at hp
        obtain ⟨j,hj,d,hd⟩ := hp
        have h := (hc j d R.k).continuousAt (x := (0,x))
        filter_upwards [h.eventually (gt_mem_nhds (by simpa using hd))] with z hz _ hh
        exact ((hh _ hj d).not_gt (by linarith only [hz])).elim
      unfold Internal at hi
      push Not at hi
      obtain ⟨d,hp,hd⟩ := hi
      have h := ((continuous_mass d).comp ((continuous_apply R.k).comp
        (continuous_snd (X := ℝ) (Y := Mix A s)))).continuousAt (x := (0,x))
      filter_upwards [h.eventually (lt_mem_nhds hp)] with z hz hi'
      exact (hd (hi' d hz)).elim
    exact (scale_limit.eventually ev).mono fun n h x => h x (Set.mem_univ _)
  obtain ⟨n,h1,h2⟩ := (first.and other).exists
  exact ⟨scale n,scale_pos n,h1,h2⟩

end Row
end

/-! Compare a product of small independent changes to the unperturbed
row. The estimates hold for every subset of changes already applied. -/
section
open Finset Filter Topology Discounted Game.Occupation Game.Top Index

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S} {s : S}

/-- Admissible mixing rate. -/
structure Rate where
  /-- Probability used in the mixture. -/
  p : ℝ
  pos : 0 < p
  upper : p ≤ 1

variable (q : Rate)

section
variable {T : Type} [Fintype T]
/-- Mix two distributions at the specified rate. -/
def mix (x y : Law T) : Law T :=
  FinDist.mixture ⟨q.p, q.pos.le, q.upper⟩ y x

theorem mix_mean (x y : Law T) (f : T → ℝ) :
    (mix q x y).mean f = (1 - q.p) * x.mean f + q.p * y.mean f := by
  rw [mix, Law.mean_eq_expect, FinDist.expect_mixture, add_comm]
  rfl
end

section
omit [Fintype S]

/-- Use the alternative mixed choices for the indicated players. -/
def hybrid (x y : Mix A s) (H : Finset I) : Mix A s :=
  fun i => if i ∈ H then mix q (x i) (y i) else x i

omit [Fintype I] in
theorem hybrid_cont (f : Mix A s → Mix A s) (hf : Continuous f) (H : Finset I) :
    Continuous (fun x => hybrid q (f x) x H) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ H
  · have ind : IsInducing (Law.mass (T := A s i)) := ⟨rfl⟩
    refine ind.continuous_iff.mpr (continuous_pi fun d => ?_)
    simp only [Function.comp_apply, hybrid, hi, ↓reduceIte, mix, Law.mass,
      FinDist.mixture, FinDist.pmf]
    exact (continuous_const.mul ((continuous_mass d).comp (continuous_apply i))).add
      (continuous_const.mul ((continuous_mass d).comp ((continuous_apply i).comp hf)))
  simp only [hybrid,hi,↓reduceIte]
  exact (continuous_apply i).comp hf

theorem hybrid_step (x y : Mix A s) (H : Finset I) (j : I) (hj : j ∉ H) (f : Joint A s → ℝ) :
    (joint (hybrid q x y (insert j H))).mean f =
      (1-q.p) * (joint (hybrid q x y H)).mean f +
        q.p * (y j).mean (fun d => (play j (hybrid q x y H) d).mean f) := by
  have same (i : I) (hi : i ≠ j) : hybrid q x y (insert j H) i = hybrid q x y H i := by
    simp [hybrid,hi]
  rw [disintegrate j,disintegrate j (hybrid q x y H)]
  simp only [play_congr j same]
  rw [show hybrid q x y (insert j H) j = mix q (x j) (y j) by simp [hybrid],
    show hybrid q x y H j = x j by simp [hybrid,hj],mix_mean]

theorem hybrid_bound (x y : Mix A s) (H : Finset I) (j : I) (d : A s j)
    (f : Joint A s → ℝ) (B : ℝ) (hB : 0 ≤ B) (hf : ∀ a, |f a| ≤ B) :
    |(play j (hybrid q x y H) d).mean f - (play j x d).mean f| ≤
      Fintype.card I * (q.p * (2*B)) := by
  unfold play
  refine tilt_product _ _ ?_ f hf
  intro i g hg
  by_cases he : i = j
  · subst i
    rw [Function.update_self,Function.update_self,sub_self,abs_zero]
    exact mul_nonneg q.pos.le (by positivity)
  rw [Function.update_of_ne he,Function.update_of_ne he]
  unfold hybrid
  split
  · rw [mix_mean,show (1-q.p) * (x i).mean g + q.p * (y i).mean g - (x i).mean g =
        q.p * ((y i).mean g - (x i).mean g) by ring,abs_mul,abs_of_pos q.pos]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (by linarith only [(y i).bound hg,(x i).bound hg])) q.pos.le
  rw [sub_self,abs_zero]
  exact mul_nonneg q.pos.le (by positivity)

theorem hybrid_close (x y : Mix A s) (H : Finset I) (j : I) (d : A s j)
    {f g : Joint A s → ℝ} {B δ : ℝ} (hB : 0 ≤ B) (hg : ∀ a, |g a| ≤ B)
    (h : ∀ a, |f a - g a| ≤ δ) :
    |(play j (hybrid q x y H) d).mean f - (play j x d).mean g| ≤
      δ + Fintype.card I * (q.p * (2*B)) := by
  exact (abs_sub_le _ _ _).trans
    (add_le_add (mean_dist _ h) (hybrid_bound q x y H j d _ B hB hg))

end

theorem small_rate (I : Type) [Fintype I] (B : ℝ) {u : ℝ} (hu : 0 < u) :
    ∃ q : Rate, Fintype.card I * (q.p * (2*B)) ≤ u / 8 := by
  have tend : Tendsto (fun n => (Fintype.card I : ℝ) * (scale n * (2*B))) atTop (𝓝 0) := by
    simpa using (scale_limit.mul_const (2*B)).const_mul (Fintype.card I : ℝ)
  obtain ⟨n,h,h'⟩ := ((tend.eventually (ge_mem_nhds (by positivity : 0 < u/8))).and
    (scale_limit.eventually (ge_mem_nhds zero_lt_one))).exists
  exact ⟨⟨scale n,scale_pos n,h'⟩,h⟩
end

/-! A controller maximizes a perturbed reward against independent
admixtures of the opponents' choices. The opponents seek a violation
of the protective inequality, paying a fixed charge for each alternative. -/
section
open Finset Filter Topology Discounted Game.Occupation Game.Top Index
open scoped Classical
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
variable (R : Frame A s) (q : Rate) (u : ℝ) (f : Joint A s → ℝ)

/-- Hybrid mixed choices for a specified subset. -/
def Y (x : Mix A s) (H : Finset I) := hybrid q (baseline R.a R.k x) x H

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
      (hybrid_cont q _ (baseline_cont R.a R.k) (univ.erase R.k))
  by_cases hd : d = R.a j
  · simp only [game,hj,hd,↓reduceIte]
    exact continuous_const
  simp only [game,hj,hd,↓reduceIte]
  exact ((continuous_play_mean _ _ _).comp (baseline_cont _ _)).neg.sub continuous_const

variable {q u f} {x : Mix A s}
/-- The hybrid profiles preserve all deviation scores up to the tolerance. -/
def Close (q : Rate) (u : ℝ) (f : Joint A s → ℝ) (x : Mix A s) :=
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
    rw [Y,hybrid_step _ _ _ _ j hj]
    apply le_trans _ (ih (fun h => hk (mem_insert_of_mem h)))
    have hh := mul_le_mul_of_nonneg_left cmp q.pos.le
    unfold Y at hh ⊢
    linarith only [hh]

theorem protective (hu : 0 < u)
    (hx : x ∈ eqSet (R.game q u f)) (hi : Internal R.k R.D x)
    (close : R.Close q u f x)
    (small : (joint (baseline R.a R.k x)).mean f < q.p * (u / 2))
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
  rw [← he,Y,hybrid_step _ _ _ _ j hj'] at low
  have step := mul_le_mul_of_nonneg_left cmp q.pos.le
  have le := R.reduction hu hx hi close H hk
  unfold Y at step le
  linarith only [step,low,small,le]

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

theorem selection (hc : ∀ t ∈ C, m t = c) (hs : s ∈ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : I → Joint A s → ℝ,
      (∀ i z, ∃ d, 0 ≤ (play i z d).mean (f i)) →
      (∀ i a, |f i a - reference G m c s i a| ≤ δ) →
      ∃ x : Mix A s, Internal R.k R.D x ∧ Good G m C 0 s (baseline R.a R.k x) ∧
        ∀ i, 0 ≤ (joint (baseline R.a R.k x)).mean (f i) := by
  classical
  obtain ⟨u,hu,exc,out⟩ := R.margin
  let T : Frame A s := ⟨R.k,R.a,R.D,reference G m c s R.k,fun h => R.neutral hc h R.k⟩
  let B := ∑ a, |reference G m c s R.k a|
  have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  have hb (a) : |reference G m c s R.k a| ≤ B :=
    single_le_sum (f := fun z => |reference G m c s R.k z|) (fun _ _ => abs_nonneg _)
      (mem_univ a)
  obtain ⟨q,hq⟩ := small_rate I B hu
  let δ := min (u/8) (q.p*u/4)
  have hp := q.pos
  have du : δ ≤ u / 8 := min_le_left _ _
  have dq : δ ≤ q.p * u / 4 := min_le_right _ _
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro f h hf
  obtain ⟨x,hx⟩ := eqSet_nonempty (T.game_cont q u (f R.k))
  have close : T.Close q u (f R.k) x := by
    intro H j d
    exact (hybrid_close q _ x H j d hB hb (hf R.k)).trans (by linarith only [du,hq])
  have hi := T.internal hu hx (h R.k) exc close
  have small : (joint (baseline R.a R.k x)).mean (f R.k) < q.p * (u/2) := by
    have hh := (abs_le.mp (mean_dist (joint (baseline R.a R.k x)) (hf R.k))).2
    rw [R.neutral hc hi] at hh
    linarith only [hh,dq,mul_pos hp hu]
  have protect := T.protective hu hx hi close small (h R.k)
  have strict := out x hi protect
  refine ⟨x,hi,R.good hc hs hi (fun j hj d hd =>
    (strict j hj d hd).trans (neg_lt_zero.mpr hu)),?_⟩
  intro i
  by_cases hn : i = R.k
  · subst i
    exact (T.controller hx (h R.k)).1.trans
      (T.reduction hu hx hi close _ (notMem_erase _ _))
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

/-- Readiness of the rows for the discounted construction. -/
def Prepared (G : Game A) (m : S → I → ℝ) (C : Finset S)
    (γ : ℝ) (s : S) (x : Mix A s) :=
  Good G m C 0 s x ∧ ∀ i, 0 ≤ (joint x).mean (residual G γ s i)

theorem prepare (hm : Converges G m) (hc : ∀ t ∈ C, m t = c)
    (rows : ∀ t ∈ C, Nonempty (Row G m c C t)) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∃ X : Table A, ∀ t ∈ C, Prepared G m C γ t (X t) := by
  suffices hh : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ t, ∃ x, t ∈ C → Prepared G m C γ t x by
    exact hh.mono fun _ h => Classical.axiomOfChoice h
  refine eventually_all.mpr fun t => ?_
  by_cases ht : t ∈ C
  · obtain ⟨R⟩ := rows t ht
    obtain ⟨δ,hδ,sel⟩ := R.selection hc ht
    have close : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ i a,
        |residual G γ t i a - reference G m c t i a| ≤ δ := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun a => ?_
      simpa only [Real.dist_eq] using
        (residual_limit hm (hc t ht) i a).eventually (Metric.closedBall_mem_nhds _ hδ)
    filter_upwards [close, self_mem_nhdsWithin] with γ h hγ
    obtain ⟨x,_,hg,hv⟩ := sel _ (residual_best hγ) h
    exact ⟨_,fun _ => ⟨hg,hv⟩⟩
  exact Eventually.of_forall fun _ => ⟨fun i => pointMass (Classical.arbitrary (A t i)),
    fun h => (ht h).elim⟩

/-- Possible transition under one of the admissible rows. -/
def Edge (G : Game A) (m : S → I → ℝ) (c : I → ℝ) (C : Finset S) (s t : S) :=
  s ∈ C ∧ ∃ (R : Row G m c C s) (d : A s R.k), d ∈ R.D ∧
    0 < (G.move s (Function.update R.a R.k d)).mass t

theorem Edge.safe (hm : Converges G m) (hc : ∀ t ∈ C, m t = c)
    {t : S} (e : Edge G m c C s t) : SafeEdge G m C s t := by
  obtain ⟨hs,R,d,hd,ht⟩ := e
  obtain ⟨δ,hδ,sel⟩ := R.selection hc hs
  have hr (i : I) (z : Mix A s) : ∃ a, 0 ≤ (play i z a).mean (reference G m c s i) := by
    obtain ⟨a,ha⟩ := (row_of_tendsto G i (hm i) s).2 z
    rw [hc _ hs] at ha
    exact ⟨a,by unfold reference; rw [Law.sub,Law.const]; exact sub_nonneg.mpr ha⟩
  obtain ⟨x,hi,hg,_⟩ := sel _ hr (fun i a => by rw [sub_self,abs_zero]; exact hδ.le)
  refine ⟨hs,R.stay d hd t ht,_,_,hg,ht,?_⟩
  intro z hz
  have he : z = Function.update R.a R.k (z R.k) := by
    funext j
    by_cases hj : j = R.k
    · subst j
      rw [Function.update_self]
    rw [Function.update_of_ne hj]
    rcases hz j with hp | ha
    · rw [baseline_other _ _ _ _ hj] at hp
      by_contra hn
      simp [pointMass,hn] at hp
    rwa [Function.update_of_ne hj] at ha
  have hd' : z R.k ∈ R.D := by
    rcases hz R.k with hp | ha
    · rw [baseline_own] at hp
      exact hi _ hp
    rwa [ha,Function.update_self]
  exact he.symm ▸ R.stay _ hd'
end

end MathEconLib.GameTheory.Stochastic.Game.Guardian
end
