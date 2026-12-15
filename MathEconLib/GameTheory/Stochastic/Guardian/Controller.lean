/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Rectangles
public import MathEconLib.GameTheory.Stochastic.Guardian.Basic

/-!
# Top Guardian Controller

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Guardian

/-! When a controller reaches its floor, keep only the actions
with targets on the same floor. There is a distribution on those
actions protecting against every one-opponent deviation. -/
section
open Finset Filter Topology Discounted Game.Occupation Game.Top Index

variable {I S : Type} [Fintype I] [DecidableEq I]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)] {s : S}

namespace Frame
variable (R : Frame A s)

/-- Existence for each small relaxation of the constraints. -/
theorem relaxed (best : ∀ z : Mix A s, ∃ d, 0 ≤ (play R.k z d).mean R.g)
    {u : ℝ} (hu : 0 < u) (exc : ∀ d ∉ R.D, R.g (Function.update R.a R.k d) < -u) :
    ∃ x : Mix A s, Internal R.k R.D x ∧ Protect R.a R.k x R.g u := by
  let B := ∑ a, |R.g a|
  have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  have hb (a) : |R.g a| ≤ B :=
    single_le_sum (f := fun z => |R.g z|) (fun _ _ => abs_nonneg _) (mem_univ a)
  obtain ⟨q,hq⟩ := small_rate I B hu
  obtain ⟨x,hx⟩ := eqSet_nonempty (R.game_cont q u R.g)
  have close : R.Close q u R.g x := fun H j d =>
    (hybrid_bound q _ x H j d _ B hB hb).trans (by linarith only [hu,hq])
  have hi := R.internal hu hx best exc close
  have sm : (joint (baseline R.a R.k x)).mean R.g < q.p * (u/2) := by
    rw [R.neutral hi]
    exact mul_pos q.pos (by positivity)
  exact ⟨x,hi,R.protective hu hx hi close sm best⟩

theorem feasible (best : ∀ z : Mix A s, ∃ d, 0 ≤ (play R.k z d).mean R.g)
    (exc : ∀ d ∉ R.D, R.g (Function.update R.a R.k d) < 0) :
    ∃ x : Mix A s, Internal R.k R.D x ∧ Protect R.a R.k x R.g 0 := by
  by_contra hn
  let P (u : ℝ) (x : Mix A s) := Internal R.k R.D x → ¬ Protect R.a R.k x R.g u
  have ev : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x ∈ (Set.univ : Set (Mix A s)), P u x := by
    refine isCompact_univ.eventually_forall_of_forall_eventually (P := P) ?_
    intro x _
    by_cases hi : Internal R.k R.D x
    · have hp : ¬ Protect R.a R.k x R.g 0 := fun h => hn ⟨x,hi,h⟩
      unfold Protect at hp
      push Not at hp
      obtain ⟨j,hj,d,hd⟩ := hp
      have cont : Continuous (fun z : ℝ × Mix A s =>
          (play j (baseline R.a R.k z.2) d).mean R.g + z.1) :=
        ((continuous_play_mean j _ d).comp ((baseline_cont R.a R.k).comp continuous_snd)).add
          continuous_fst
      have h := cont.continuousAt (x := (0,x))
      filter_upwards [h.eventually (gt_mem_nhds (by simpa using hd))] with z hz _ hh
      exact (hh _ hj d).not_gt (by linarith only [hz])
    unfold Internal at hi
    push Not at hi
    obtain ⟨d,hp,hd⟩ := hi
    have h := ((continuous_mass d).comp ((continuous_apply R.k).comp
      (continuous_snd (X := ℝ) (Y := Mix A s)))).continuousAt (x := (0,x))
    filter_upwards [h.eventually (lt_mem_nhds hp)] with z hz hi'
    exact (hd (hi' d hz)).elim
  have outside : ∀ᶠ n in atTop, ∀ d ∉ R.D,
      R.g (Function.update R.a R.k d) < -scale n := by
    refine eventually_all.mpr fun d => ?_
    by_cases hd : d ∈ R.D
    · exact Eventually.of_forall fun _ h => (h hd).elim
    exact (scale_limit.neg.eventually
      (lt_mem_nhds (show R.g (Function.update R.a R.k d) < -(0 : ℝ)
        by simpa using exc d hd))).mono fun _ h _ => h
  obtain ⟨n,h1,h2⟩ := (outside.and (scale_limit.eventually ev)).exists
  obtain ⟨x,hi,hp⟩ := R.relaxed best (scale_pos n) h1
  exact h2 x (Set.mem_univ _) hi hp

end Frame

variable [Fintype S] {G : Game A} {m : S → I → ℝ} {c : I → ℝ}

theorem guaranteed (hm : Converges G m) {i : I} (hs : m s i = c i) (z : Mix A s) :
    ∃ d, 0 ≤ (play i z d).mean (reference G m c s i) := by
  obtain ⟨a,ha⟩ := (row_of_tendsto G i (hm i) s).2 z
  rw [hs] at ha
  exact ⟨a,by unfold reference; rw [Law.sub,Law.const]; exact sub_nonneg.mpr ha⟩

theorem controller_contact (hm : Converges G m) (a : Joint A s) (k : I)
    (hs : m s k = c k) (D : Finset (A s k))
    (keep : ∀ d ∈ D, reference G m c s k (Function.update a k d) = 0)
    (exc : ∀ d ∉ D, reference G m c s k (Function.update a k d) < 0) :
    ∃ x : Mix A s, Internal k D x ∧ Protect a k x (reference G m c s k) 0 := by
  let R : Frame A s := ⟨k,a,D,reference G m c s k,by
    intro x hi
    rw [baseline_mean]
    exact ((x k).congr_support fun d hd => keep d (hi d hd)).trans ((x k).const _)⟩
  exact R.feasible (guaranteed hm hs) exc
end

/-! A player with only one available internal action at a tight
coordinate is protected against any one opponent. In particular every
controller corner preserves that tight coordinate. -/
section
open Finset Filter Topology Discounted Game.Occupation Game.Top

variable {I S : Type} [Fintype I] [DecidableEq I]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s : S}

theorem one_change {j : I} (r : A s j) (x : Mix A s) (f : Joint A s → ℝ)
    (best : ∀ z : Mix A s, ∃ d, 0 ≤ (play j z d).mean f)
    (fix : x j = pointMass r)
    (strict : ∀ d, d ≠ r → (play j x d).mean f < 0)
    (low : (joint x).mean f ≤ 0) :
    ∀ i, i ≠ j → ∀ d, 0 ≤ (play i x d).mean f := by
  have out : ∀ᶠ n in atTop, ∀ b : A s j, b ≠ r → (play j x b).mean f < -scale n := by
    refine eventually_all.mpr fun b => ?_
    by_cases h : b = r
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    exact (scale_limit.neg.eventually
      (lt_mem_nhds (show (play j x b).mean f < -(0 : ℝ)
        by simpa using strict b h))).mono fun _ hh _ => hh
  obtain ⟨n,hn⟩ := out.exists
  let B := ∑ a, |f a|
  have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  have hb (a) : |f a| ≤ B :=
    single_le_sum (f := fun z => |f z|) (fun _ _ => abs_nonneg _) (mem_univ a)
  obtain ⟨q,hq⟩ := small_rate I B (scale_pos n)
  intro i hi d
  let y := Function.update x i (pointMass d)
  let z := hybrid q x y (insert i ∅)
  obtain ⟨b,hb'⟩ := best z
  have he : b = r := by
    by_contra hn'
    have h : (play j z b).mean f - (play j x b).mean f ≤ scale n / 8 :=
      le_of_abs_le ((hybrid_bound q x y _ j b f B hB hb).trans hq)
    linarith only [hn b hn',h,hb',scale_pos n]
  have hz : z j = pointMass b := by simp [z,hybrid,Ne.symm hi,he,fix]
  have hzero : hybrid q x y ∅ = x := by funext l; simp [hybrid]
  have hh : 0 ≤ (joint z).mean f := by
    unfold play at hb'
    rwa [← hz,Function.update_eq_self] at hb'
  unfold z at hh
  rw [hybrid_step q x y ∅ i (notMem_empty _),hzero,
    show y i = pointMass d from Function.update_self _ _ _,pointMass_mean] at hh
  apply nonneg_of_mul_nonneg_right _ q.pos
  linarith only [hh,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr q.upper) low]

variable [Fintype S] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ}

theorem noncontroller_contact (hm : Converges G m) (a : Joint A s) (k j : I)
    (hj : j ≠ k) (hs : m s j = c j) (D : Finset (A s k))
    (low : ∀ d ∈ D, reference G m c s j (Function.update a k d) ≤ 0)
    (x : Mix A s) (hi : Internal k D x)
    (strict : ∀ d, d ≠ a j →
      (play j (baseline a k x) d).mean (reference G m c s j) < 0) :
    (∀ i, i ≠ j → ∀ d, 0 ≤ (play i (baseline a k x) d).mean (reference G m c s j)) ∧
    ∀ d ∈ D, reference G m c s j (Function.update a k d) = 0 := by
  have lo : (joint (baseline a k x)).mean (reference G m c s j) ≤ 0 := by
    rw [baseline_mean]
    exact ((x k).mono_support fun d hd => low d (hi d hd)).trans ((x k).const _).le
  have h := one_change (a j) _ _ (guaranteed hm hs)
    (baseline_other _ _ _ _ hj) strict lo
  refine ⟨h,fun d hd => (low d hd).antisymm ?_⟩
  simpa only [at_corner] using h k (Ne.symm hj) d
end

/-! Local pruning at simultaneous contacts. An internal action survives if,
whenever its owner is tight, every corner containing that action preserves
the owner's tight coordinate. Every noncontroller action survives. -/
section
open Finset Filter Topology Discounted Game.Occupation Game.Top Index
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s : S}
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}
variable {M : ∀ i, Finset (A s i)} {x : Mix A s} {a : Joint A s} {k : I}

/-- Players whose punishment floor equals the reference payoff. -/
def tight (m : S → I → ℝ) (c : I → ℝ) (s : S) := univ.filter (fun i => m s i = c i)

/-- Only this player can have more than one action in the rectangle. -/
def Controls (M : ∀ i, Finset (A s i)) (k : I) := ∀ j, j ≠ k → ¬ 1 < (M j).card

/-- Restriction of the menu at a tight controller. -/
def cut (G : Game A) (m : S → I → ℝ) (c : I → ℝ) (s : S) (M : ∀ i, Finset (A s i))
    (i : I) : Finset (A s i) :=
  (M i).filter fun d => m s i = c i →
    ∀ a : Joint A s, (∀ j, a j ∈ M j) → a i = d → reference G m c s i a = 0

/-- Test on actions outside the rectangle. -/
def Outside (G : Game A) (m : S → I → ℝ) (c : I → ℝ) (s : S)
    (M : ∀ i, Finset (A s i)) (x : Mix A s) :=
  ∀ i d, d ∉ M i → (play i x d).mean (reference G m c s i) < 0

/-- Contact of a rectangle with the relevant punishment floors. -/
structure Contact (G : Game A) (m : S → I → ℝ) (c : I → ℝ)
    (C : Finset S) (s : S) (M : ∀ i, Finset (A s i)) : Prop where
  box : ∀ t ∈ C, ∀ i, m t i ≤ c i
  unique : ∀ i j, 1 < (M i).card → 1 < (M j).card → i = j
  stay : ∀ z : Joint A s, (∀ i, z i ∈ M i) → ∀ t, 0 < (G.move s z).mass t → t ∈ C
  tested : ∃ x ∈ rectangle M, Outside G m c s M x

section
omit [Fintype S] [Fintype I]

omit [DecidableEq I] [∀ s i, Fintype (A s i)] in
theorem Controls.single (h : Controls M k) (j : I) (hj : j ≠ k)
    {d b : A s j} (hd : d ∈ M j) (hb : b ∈ M j) : d = b :=
  by_contra fun ne => h j hj (one_lt_card.mpr ⟨_,hd,_,hb,ne⟩)

omit [∀ s i, Fintype (A s i)] in
theorem Controls.corner (h : Controls M k) (ha : ∀ i, a i ∈ M i)
    {b : Joint A s} (hb : ∀ i, b i ∈ M i) :
    b = Function.update a k (b k) := by
  funext j
  by_cases hj : j = k
  · subst j
    rw [Function.update_self]
  rw [Function.update_of_ne hj,h.single j hj (hb _) (ha _)]

theorem Controls.baseline_eq (h : Controls M k) (ha : ∀ i, a i ∈ M i)
    (hx : x ∈ rectangle M) : baseline a k x = x := by
  funext j
  by_cases hj : j = k
  · subst j
    rw [baseline_own]
  rw [baseline_other _ _ _ _ hj]
  apply mass_injective
  funext d
  have eq : (x j).mean (fun b => if b = d then 1 else 0) =
      (if a j = d then 1 else 0) := by
    refine ((x j).congr_support (g := fun _ => if a j = d then 1 else 0) ?_).trans
      ((x j).const _)
    intro b hb
    rw [h.single j hj (hx j b hb) (ha _)]
  simpa [Law.mean,pointMass,eq_comm] using eq.symm

omit [∀ s i, Fintype (A s i)] in
theorem own_corner (ha : ∀ i, a i ∈ M i) {d : A s k} (hd : d ∈ M k) :
    ∀ i, Function.update a k d i ∈ M i := by
  intro i
  by_cases hi : i = k
  · subst i
    rwa [Function.update_self]
  rw [Function.update_of_ne hi]
  exact ha i

end

namespace Contact
variable (R : Contact G m c C s M)
include R

theorem ne (i : I) : (M i).Nonempty := by
  obtain ⟨y,hy,_⟩ := R.tested
  obtain ⟨d,hd⟩ := (y i).some_mass
  exact ⟨d,hy i d hd⟩

theorem controller (i : I) : ∃ k, Controls M k := by
  by_cases h : ∃ k, 1 < (M k).card
  · obtain ⟨k,hk⟩ := h
    exact ⟨k,fun j hj h' => hj (R.unique _ _ h' hk)⟩
  exact ⟨i,fun j _ h' => h ⟨j,h'⟩⟩

theorem low (ha : ∀ i, a i ∈ M i) (j : I) : reference G m c s j a ≤ 0 :=
  sub_nonpos.mpr (((G.move s a).mono_support fun t ht =>
    R.box t (R.stay a ha t ht) j).trans (Law.const _ _).le)

theorem excluded (h : Controls M k) (ha : ∀ i, a i ∈ M i)
    (d : A s k) (hd : d ∉ M k) : reference G m c s k (Function.update a k d) < 0 := by
  obtain ⟨x,hx,ht⟩ := R.tested
  rw [← at_corner a k x d (reference G m c s k),h.baseline_eq ha hx]
  exact ht _ _ hd

variable [∀ s i, Nonempty (A s i)]

theorem noncontroller (hm : Converges G m) (h : Controls M k) (ha : ∀ i, a i ∈ M i)
    (j : I) (hj : j ≠ k) (ht : m s j = c j) :
    reference G m c s j a = 0 := by
  obtain ⟨x,hx,hx'⟩ := R.tested
  have hh := noncontroller_contact hm a k j hj ht (M k)
    (fun _ hd => R.low (own_corner ha hd) j) x (hx k) (by
      intro d hd
      rw [h.baseline_eq ha hx]
      exact hx' j d (fun hd' => hd (h.single _ hj hd' (ha j))))
  simpa only [Function.update_eq_self] using hh.2 (a k) (ha k)

theorem full (hm : Converges G m) (h : Controls M k) (j : I) (hj : j ≠ k) :
    cut G m c s M j = M j := by
  refine filter_true_of_mem fun d _ ht a ha _ => R.noncontroller hm h ha j hj ht

theorem retained (hm : Converges G m) (i : I) : (cut G m c s M i).Nonempty := by
  obtain ⟨k,h⟩ := R.controller i
  by_cases hi : i = k
  · subst i
    by_cases ht : m s k = c k
    · obtain ⟨x,hx,out⟩ := R.tested
      obtain ⟨d,hd⟩ := guaranteed hm ht x
      have hin : d ∈ M k := by_contra fun hn => hd.not_gt (out _ _ hn)
      refine ⟨d,mem_filter.mpr ⟨hin,?_⟩⟩
      intro _ a ha he
      rw [← h.baseline_eq ha hx,at_corner,← he,Function.update_eq_self] at hd
      exact (R.low ha k).antisymm hd
    obtain ⟨d,hd⟩ := R.ne k
    exact ⟨d,mem_filter.mpr ⟨hd,fun h => (ht h).elim⟩⟩
  rw [R.full hm h i hi]
  exact R.ne i

omit [∀ s i, Nonempty (A s i)] in
theorem omitted (h : Controls M k) (ha : ∀ i, a i ∈ M i) (d : A s k) (hd : d ∈ M k)
    (hn : d ∉ cut G m c s M k) :
    m s k = c k ∧ reference G m c s k (Function.update a k d) < 0 := by
  simp only [cut,mem_filter,hd,true_and] at hn
  push Not at hn
  obtain ⟨eq,b,hb,he,ne⟩ := hn
  have hh : b = Function.update a k d := (h.corner ha hb).trans (by rw [he])
  rw [hh] at ne
  exact ⟨eq,(R.low (own_corner ha hd) _).lt_of_ne ne⟩

theorem protect (hm : Converges G m) (h : Controls M k) (ha : ∀ i, a i ∈ M i)
    (ht : m s k = c k) :
    ∃ x ∈ rectangle (cut G m c s M), Protect a k x (reference G m c s k) 0 := by
  have keep (d) (hd : d ∈ cut G m c s M k) :
      reference G m c s k (Function.update a k d) = 0 :=
    (mem_filter.mp hd).2 ht _ (own_corner ha (mem_filter.mp hd).1) (Function.update_self _ _ _)
  have exc (d) (hd : d ∉ cut G m c s M k) :
      reference G m c s k (Function.update a k d) < 0 := by
    by_cases h' : d ∈ M k
    · exact (R.omitted h ha d h' hd).2
    exact R.excluded h ha d h'
  obtain ⟨x,hi,hp⟩ := controller_contact hm a k ht _ keep exc
  refine ⟨baseline a k x,?_,?_⟩
  · intro j d hd
    by_cases hj : j = k
    · subst j
      rw [baseline_own] at hd
      exact hi _ hd
    rw [R.full hm h j hj]
    rw [baseline_other _ _ _ _ hj] at hd
    by_cases he : d = a j
    · exact he.symm ▸ ha j
    simp [pointMass,he] at hd
  intro j hj d
  simp only [baseline,Function.update_self] at *
  exact hp j hj d

end Contact
end

/-! States with the same maximal set of tight coordinates are closed
under the union of the retained arcs. A bottom class of that graph
keeps the original number of disjoint rows at every surviving state. -/
section
open Finset Filter Topology Discounted Game.Occupation Game.Top Index
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s t : S}
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}
variable {M : ∀ i, Finset (A s i)} {x : Mix A s} {a : Joint A s}

/-- A finite collection of action rectangles at each state. -/
abbrev Menu (A : S → I → Type) := ∀ s, Finset (∀ i, Finset (A s i))

/-- Apply the controller restriction to the menu. -/
def trim (G : Game A) (m : S → I → ℝ) (c : I → ℝ) (J : Menu A) : Menu A :=
  fun s => (J s).image (cut G m c s)

/-- Possible transition under a rectangle from the menu. -/
def Arc (G : Game A) (J : Menu A) (s t : S) :=
  ∃ M ∈ J s, ∃ a : Joint A s, (∀ i, a i ∈ M i) ∧ 0 < (G.move s a).mass t

/-- Distinct rectangles on the menu are separated. -/
def Separate (J : Menu A) (s : S) :=
  ∀ M ∈ J s, ∀ N ∈ J s, M ≠ N → Disjoint (rectangle M) (rectangle N)

/-- Menus with contact and transition conditions. -/
structure Layer (G : Game A) (m : S → I → ℝ) (c : I → ℝ) (C : Finset S) (J : Menu A) :
    Prop where
  ne : C.Nonempty
  rows : ∀ s ∈ C, (J s).Nonempty
  separate : ∀ s ∈ C, Separate J s
  contact : ∀ s ∈ C, ∀ M ∈ J s, Contact G m c C s M

/-- A layer after discarding inadmissible actions. -/
structure Pruned (G : Game A) (m : S → I → ℝ) (c : I → ℝ) (C : Finset S)
    (J : Menu A) (B : Finset S) (H : Finset I) : Prop where
  ne : B.Nonempty
  sub : B ⊆ C
  maximal : ∀ t ∈ C, (tight m c t).card ≤ H.card
  common : ∀ s ∈ B, tight m c s = H
  rows : ∀ s ∈ B, (trim G m c J s).Nonempty
  count : ∀ s ∈ B, (trim G m c J s).card = (J s).card
  separate : ∀ s ∈ B, Separate (trim G m c J) s
  retained : ∀ s ∈ B, ∀ M ∈ trim G m c J s, ∀ i, (M i).Nonempty
  stay : ∀ s ∈ B, ∀ t, Arc G (trim G m c J) s t → t ∈ B
  connect : ∀ s ∈ B, ∀ t ∈ B, Relation.ReflTransGen (Arc G (trim G m c J)) s t

theorem Contact.target (R : Contact G m c C s M)
    (ha : ∀ i, a i ∈ cut G m c s M i) (ht : 0 < (G.move s a).mass t) :
    t ∈ C ∧ tight m c s ⊆ tight m c t := by
  have hc : ∀ i, a i ∈ M i := fun i => (mem_filter.mp (ha i)).1
  refine ⟨R.stay a hc t ht,?_⟩
  intro i hi
  have eq := (mem_filter.mp (ha i)).2 (mem_filter.mp hi).2 a hc rfl
  have hh : c i ≤ (G.move s a).mean (fun u => m u i) := (sub_eq_zero.mp eq).symm.le
  exact mem_filter.mpr ⟨mem_univ _,(G.move s a).at_ceiling hh
    (fun u hu => R.box u (R.stay a hc u hu) i) t ht⟩

theorem cut_sub : rectangle (cut G m c s M) ⊆ rectangle M :=
  fun _ hx i d hd => (mem_filter.mp (hx i d hd)).1

variable {J : Menu A}
namespace Layer
variable (L : Layer G m c C J)
include L

theorem target (hs : s ∈ C) (h : Arc G (trim G m c J) s t) :
    t ∈ C ∧ tight m c s ⊆ tight m c t := by
  obtain ⟨M,hM,a,ha,ht⟩ := h
  obtain ⟨N,hN,rfl⟩ := mem_image.mp hM
  exact (L.contact _ hs N hN).target ha ht

theorem disjoint (hs : s ∈ C) : Separate (trim G m c J) s := by
  intro M hM N hN hne
  obtain ⟨P,hP,rfl⟩ := mem_image.mp hM
  obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hN
  exact (L.separate _ hs _ hP _ hQ (fun e => hne (e ▸ rfl))).mono cut_sub cut_sub

variable [∀ s i, Nonempty (A s i)]

theorem count (hm : Converges G m) (hs : s ∈ C) : (trim G m c J s).card = (J s).card := by
  refine card_image_of_injOn ?_
  intro M hM N hN he
  by_contra hn
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice ((L.contact s hs M hM).retained hm)
  have hp := pure_mem ha
  have hq := hp
  rw [he] at hq
  exact Set.disjoint_left.mp (L.separate _ hs M hM N hN hn) (cut_sub hp) (cut_sub hq)

theorem prune (hm : Converges G m) : ∃ B H, Pruned G m c C J B H := by
  obtain ⟨r,hr,hmax⟩ := exists_max_image C (fun s => (tight m c s).card) L.ne
  let H := tight m c r
  let P := C.filter fun s => tight m c s = H
  let E (s t : S) := s ∈ P ∧ Arc G (trim G m c J) s t
  have closed (s t) (h : E s t) : t ∈ P := by
    obtain ⟨hs,he⟩ := mem_filter.mp h.1
    obtain ⟨ht,sub⟩ := L.target hs h.2
    rw [he] at sub
    exact mem_filter.mpr ⟨ht,(eq_of_subset_of_card_le sub (hmax t ht)).symm⟩
  obtain ⟨B,hne,hB,hstay,hcon⟩ := FiniteGraph.exists_bottomIn E closed
    (show P.Nonempty from ⟨r,mem_filter.mpr ⟨hr,rfl⟩⟩)
  have sub : B ⊆ C := hB.trans (filter_subset _ _)
  refine ⟨B,H,hne,sub,hmax,fun _ hs => (mem_filter.mp (hB hs)).2,
    fun _ hs => (L.rows _ (sub hs)).image _,fun _ hs => L.count hm (sub hs),
    fun _ hs => L.disjoint (sub hs),?_,fun _ hs t ht => hstay _ hs _ ⟨hB hs,ht⟩,?_⟩
  · intro s hs M hM i
    obtain ⟨N,hN,rfl⟩ := mem_image.mp hM
    exact (L.contact _ (sub hs) _ hN).retained hm i
  · intro s hs t ht
    exact Relation.ReflTransGen.mono (fun _ _ h => h.2) s t (hcon s hs t ht)

end Layer
end

end MathEconLib.GameTheory.Stochastic.Game.Guardian
end
