/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Coalition
public import MathEconLib.GameTheory.Stochastic.Index.Basic
public import MathEconLib.Probability.Isolation

/-!
# From weighted losses to a safe occupation

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Top
open Finset Filter Topology Discounted Game.Occupation Index

/-! The fixed-cutoff weighted loss follows from testing the minimal
exiting sets of action changes at zero-hazard score equilibria. -/
section
open RareGroups

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}

/-- Primitive tests for converting a local index into safe frequencies. -/
structure Tests (G : Game A) (m : S → I → ℝ) (c : I → ℝ) (C : Finset S) where
  common : ∀ s ∈ C, m s = c
  /-- Stage scores before the reward perturbation. -/
  g : ∀ s, Score A s
  cg : ∀ s ∈ C, Continuous (g s)
  /-- Profile used to test each player's deviations. -/
  tilt : ∀ s, Mix A s → I → Mix A s
  continuous : ∀ s i, Continuous (fun x => tilt s x i)
  own : ∀ s ∈ C, ∀ x i, tilt s x i i = x i
  dominates : ∀ s ∈ C, ∀ x i d, (play i (tilt s x i) d).mean
    (fun z => (G.move s z).mean fun t => m t i) - c i ≤ g s x i d
  /-- Positive aggregation weights. -/
  l : I → ℝ
  pos : ∀ i, 0 < l i
  /-- Common bound on the profile adjustments. -/
  K : ℝ
  nonneg : 0 ≤ K
  bound : ∀ s ∈ C, ∀ x i, TiltBound G C x (tilt s x i) K
  /-- Weighted contribution of a joint action to the departure test. -/
  F : ∀ s, Mix A s → Joint A s → ℝ
  cf : ∀ s ∈ C, ∀ a, Continuous (fun x => F s x a)
  inactive : ∀ s ∈ C, ∀ x a, Esc G C s a = 0 → F s x a = 0
  identity : ∀ s ∈ C, ∀ x,
    (joint x).mean (F s x) = ∑ i, l i * (x i).mean (g s x i)

namespace Tests
variable (T : Tests G m c C)

/-- Equilibria with zero probability of exit. -/
def Z (s : S) : Set (Mix A s) :=
  eqSet (T.g s) ∩ {x | hazard G C x = 0}

/-- Strict weighted loss for each minimal group causing departure. -/
def Negative : Prop :=
  ∀ s ∈ C, ∀ x ∈ T.Z s, ∀ J ∈ groups (raw x) (Esc G C s),
    Minimal (groups (raw x) (Esc G C s)) J →
    (∀ v ∈ J, ∀ d, T.g s x v.1 d ≤ T.g s x v.1 v.2) →
    coeff (raw x) (Esc G C s) (raw x) (T.F s x) J < 0

theorem zero_weighted (s : S) (hs : s ∈ C) (x : Mix A s) (hx : x ∈ T.Z s) :
    ∑ i, T.l i * (x i).mean (T.g s x i) = 0 := by
  rw [← T.identity s hs x]
  have h : (joint x).mean (Esc G C s) = 0 :=
    (transition_mean (G := G) x (outside C)).symm.trans hx.2
  have zero (z : Joint A s) (hz : 0 < (joint x).mass z) : T.F s x z = 0 := by
    refine T.inactive s hs x z (le_antisymm ?_ (esc_nonneg _ _))
    apply nonpos_of_mul_nonpos_right _ hz
    exact (single_le_sum (f := fun a => (joint x).mass a * Esc G C s a)
      (fun a _ => mul_nonneg ((joint x).pos _) (esc_nonneg _ _)) (mem_univ z)).trans_eq h
  exact ((joint x).congr_support zero).trans ((joint x).const 0)

theorem untilted (s : S) (hs : s ∈ C) (x : Mix A s) (hx : x ∈ T.Z s) (i : I) :
    T.tilt s x i = x := by
  classical
  funext j
  apply mass_injective
  funext a
  let f (z : A s j) : ℝ := if z = a then 1 else 0
  have hb (z : Joint A s) : |f (z j)| ≤ 1 := by unfold f; split <;> norm_num
  have h := T.bound s hs x i _ 1 zero_le_one hb
  rw [hx.2,mul_zero,abs_nonpos_iff,sub_eq_zero,marginal _ j f,marginal _ j f] at h
  simpa [f,Law.mean] using h

variable [∀ s i, Nonempty (A s i)]

theorem positive (hm : Converges G m) (s : S) (hs : s ∈ C)
    (x : Mix A s) (hx : x ∈ eqSet (T.g s)) (i : I) :
    0 ≤ T.l i * (x i).mean (T.g s x i) := by
  obtain ⟨d,hd⟩ := (row_of_tendsto G i (hm i) s).2 (T.tilt s x i)
  rw [T.common _ hs] at hd
  exact mul_nonneg (T.pos i).le
    ((sub_nonneg.mpr hd).trans ((T.dominates s hs x i d).trans ((eqSet_iff _ _).mp hx i d)))

theorem safe (hm : Converges G m) (s : S) (hs : s ∈ C)
    (x : Mix A s) (hx : x ∈ T.Z s) : Good G m C 0 s x := by
  refine ⟨?_,hazard_closed (le_of_eq hx.2)⟩
  intro i d
  have upper : T.l i * (x i).mean (T.g s x i) ≤ 0 :=
    (single_le_sum (f := fun j => T.l j * (x j).mean (T.g s x j))
      (fun j _ => T.positive hm _ hs x hx.1 j) (mem_univ i)).trans_eq (T.zero_weighted _ hs x hx)
  have hi := nonpos_of_mul_nonpos_right upper (T.pos i)
  have h := (T.dominates s hs x i d).trans (((eqSet_iff _ _).mp hx.1 i d).trans hi)
  rw [T.untilted _ hs x hx i] at h
  rw [T.common _ hs,add_zero]
  exact sub_nonpos.mp h

/-- Product distribution model describing departures from this state. -/
def model (s : S) (hs : s ∈ C) : Isolation.Model (A s) (Mix A s) where
  x := raw
  g := Esc G C s
  F := T.F s
  gap x v := univ.sup' univ_nonempty (T.g s x v.1) - T.g s x v.1 v.2
  box := raw_box
  pos := esc_nonneg _
  inactive := T.inactive _ hs
  cx i d := (continuous_mass d).comp (continuous_apply i)
  cf := T.cf _ hs
  cg v := by
    have hc := (continuous_apply v.1).comp (T.cg _ hs)
    exact (Continuous.finset_sup'_apply (f := fun d x => T.g s x v.1 d) univ_nonempty
      (fun d _ => (continuous_apply d).comp hc)).sub ((continuous_apply v.2).comp hc)

theorem tested (hn : T.Negative) (s : S) (hs : s ∈ C)
    (x : Mix A s) (hx : x ∈ T.Z s) : (T.model s hs).Tested x := by
  intro J hJ hmin hgap
  refine hn _ hs x hx _ hJ hmin ?_
  intro v hv d
  exact (le_sup' (T.g s x v.1) (mem_univ d)).trans (sub_nonpos.mp (hgap v hv))

theorem model_near (s : S) (hs : s ∈ C) {x : Mix A s} {a : ℝ}
    (hx : Near (T.g s) x a) : (T.model s hs).Near x a := by
  intro v hv
  have hp := lt_of_le_of_ne (x v.1 |>.pos v.2) (Ne.symm hv)
  exact sub_le_iff_le_add'.mpr (sup'_le _ _ (fun d _ => hx v.1 v.2 hp d))

theorem zclosed (s : S) (hs : s ∈ C) : IsClosed (T.Z s) := by
  have hc : Continuous (fun x : Mix A s => hazard G C x) := by
    simp only [hazard,transition_mean]
    exact continuous_joint_mean _
  exact (isClosed_eqSet (T.cg s hs)).inter (isClosed_eq hc continuous_const)

theorem identity' (s : S) (hs : s ∈ C) (x : Mix A s) :
    (T.model s hs).excess x = ∑ i, T.l i * (x i).mean (T.g s x i) :=
  T.identity s hs x

theorem isolated (hm : Converges G m) (hn : T.Negative) (s : S) (hs : s ∈ C) :
    Isolated (T.g s) (T.Z s) := by
  refine ⟨Set.inter_subset_left,T.zclosed s hs,?_⟩
  have near := (T.model s hs).isolation (T.zclosed s hs).isCompact (T.tested hn s hs)
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  by_cases he : x ∈ eqSet (T.g s)
  · have hz : x ∈ T.Z s := by_contra fun h => hx ⟨he,h⟩
    refine mem_of_superset (near x hz) ?_
    intro y hy hb
    have br : Near (T.g s) y 0 := by
      intro i d hd u
      rw [add_zero]
      exact hb.1 i d hd u
    have pos : 0 ≤ (T.model s hs).excess y := by
      rw [T.identity']
      exact sum_nonneg fun i _ => T.positive hm s hs y hb.1 i
    exact hb.2 ⟨hb.1,(hazard_prob s y).trans (hy (T.model_near s hs br) pos)⟩
  exact mem_of_superset ((isClosed_eqSet (T.cg s hs)).isOpen_compl.mem_nhds he)
    (fun _ hy h => hy h.1)

theorem uniform_test (hn : T.Negative) :
    ∃ a : ℝ, 0 < a ∧ ∀ s ∈ C, ∀ x ∈ T.Z s,
      ∀ᶠ y in 𝓝 x, Near (T.g s) y a →
        ∑ i, T.l i * (y i).mean (T.g s y i) ≤ -a * hazard G C y := by
  have chooseA (s : S) : ∃ a : ℝ, 0 < a ∧
      ∀ hs : s ∈ C, ∀ x ∈ T.Z s, (T.model s hs).Local x a := by
    by_cases hs : s ∈ C
    · obtain ⟨a,ha,ok⟩ := (T.model s hs).neighborhood (T.zclosed s hs).isCompact
        (T.tested hn s hs)
      exact ⟨a,ha,fun _ => ok⟩
    exact ⟨1,one_pos,fun h => (hs h).elim⟩
  choose a ha ok using chooseA
  have ev : ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ s, b ≤ a s :=
    eventually_all.mpr fun s => nhdsWithin_le_nhds (ge_mem_nhds (ha s))
  obtain ⟨b,hb,hb'⟩ := (ev.and self_mem_nhdsWithin).exists
  refine ⟨b,hb',?_⟩
  intro s hs x hx
  have small := (T.model s hs).shrink (hb s) (ok s hs x hx)
  filter_upwards [small] with y hy
  intro n
  rw [← T.identity' s hs,hazard_prob]
  exact hy (T.model_near s hs n)

theorem family (hm : Converges G m) (hn : T.Negative) (hb : ∀ i, |c i| ≤ G.B) :
    ∃ F : Family G m c C, F.g = T.g ∧ F.Z = T.Z := by
  obtain ⟨a,ha,ok⟩ := T.uniform_test hn
  refine ⟨{
    common := T.common
    bounded := hb
    g := T.g
    Z := T.Z
    safe := T.safe hm
    tilt := T.tilt
    continuous := T.continuous
    own := T.own
    dominates := T.dominates
    l := T.l
    pos := T.pos
    d := a
    dpos := ha
    a := a
    apos := ha
    K := T.K
    nonneg := T.nonneg
    localTest := fun s hs x hx =>
      (ok s hs x hx).mono fun y hy => ⟨T.bound s hs y,hy⟩
  },rfl,rfl⟩

end Tests
end

/-! The correction inequalities are averaged with the occupation used
to choose the rates. Their current-reward terms become negative squares. -/
section

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}

namespace Rows
variable (R : Rows G m c C) (r : S)

/-- Expected score of a player under the current table. -/
def gain (X : Table A) (i : I) (s : S) := (X s i).mean (R.g s (X s) i)

variable [∀ s i, Nonempty (A s i)]

theorem upper (hm : Converges G m) {n : ℕ} {X : Table A} {u : ℝ} (hu : 0 < u)
    (s : S) (hs : s ∈ C) (ho : R.Optimal r n X s)
    (ht : ∀ i, TiltBound G C (X s) (R.tilt s (X s) i) R.K)
    (i : I) (hb : ∀ t, |bias G m i (rate G C r c n X i) t| ≤ u)
    (ha : ∀ a, |adjustment G c m s i (rate G C r c n X i) a| ≤ 2 * u) :
    0 ≤ R.gain X i s +
      (next G X (bias G m i (rate G C r c n X i)) s - bias G m i (rate G C r c n X i) s) +
      rate G C r c n X i * (reward G X i s - c i) +
      R.K * (2*u) * hazard G C (X s) + rate G C r c n X i * u := by
  let γ := rate G C r c n X i
  have cmp := R.corrected r hm hs ho i
  have h := (abs_le.mp (ht i _ (2*u) (by positivity) ha)).2
  have eq : (joint (X s)).mean (adjustment G c m s i γ) =
      next G X (bias G m i γ) s + γ * (reward G X i s - c i) := by
    unfold adjustment next reward
    rw [transition_mean,Law.add,Law.smul,Law.sub,Law.const]
  rw [show rate G C r c n X i = γ from rfl,eq] at h
  have low := mul_le_mul_of_nonneg_left (abs_le.mp (hb s)).1 (rate_nonneg G C r c n X i)
  unfold gain
  dsimp only [γ] at h
  linarith only [cmp,h,low]

theorem averaged (hm : Converges G m) (hr : r ∈ C) {n : ℕ} {X : Table A}
    {u : ℝ} (hu : 0 < u) (ho : ∀ s ∈ C, R.Optimal r n X s)
    (ht : ∀ s ∈ C, ∀ i, TiltBound G C (X s) (R.tilt s (X s) i) R.K)
    (i : I) (hb : ∀ t, |bias G m i (rate G C r c n X i) t| ≤ u)
    (ha : ∀ s a, |adjustment G c m s i (rate G C r c n X i) a| ≤ 2 * u) :
    scale n * short G C r c n X i ^ 2 ≤
      (visits G C r X n).mean (R.gain X i) +
      (2 + 2*R.K) * u * (visits G C r X n).mean (fun s => hazard G C (X s)) +
      (2 + 2*G.B) * u * scale n := by
  let π := visits G C r X n
  have h := π.mono_support (f := fun _ => 0) fun s h =>
    R.upper r hm hu s (visits_support G C r X hr n s h)
      (ho s (visits_support G C r X hr n s h))
      (ht s (visits_support G C r X hr n s h)) i hb (ha s)
  have bd := (abs_le.mp (visits_bound G C r X n _ u hb)).2
  simp only [Law.const,Law.add,Law.sub,Law.smul,π,rate_excess] at h
  have hγ : rate G C r c n X i * u ≤ scale n * (2*G.B) * u :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (short_le G C r c R.bounded n X i) (scale_pos n).le) hu.le
  linarith only [h,bd,hγ]

/-- Sum of the positive aggregation weights. -/
def L := ∑ i, R.l i

theorem aggregate (hm : Converges G m) (hr : r ∈ C) {n : ℕ} {X : Table A}
    {u : ℝ} (hu : 0 < u) (ho : ∀ s ∈ C, R.Optimal r n X s)
    (ht : ∀ s ∈ C, ∀ i, TiltBound G C (X s) (R.tilt s (X s) i) R.K)
    (hl : ∀ s ∈ C, ∑ i, R.l i * R.gain X i s ≤ -R.d * hazard G C (X s))
    (hb : ∀ i t, |bias G m i (rate G C r c n X i) t| ≤ u)
    (ha : ∀ s i a, |adjustment G c m s i (rate G C r c n X i) a| ≤ 2 * u)
    (hs : R.L * (2 + 2 * R.K) * u ≤ R.d) :
    ∀ i, R.l i * short G C r c n X i ^ 2 ≤ R.L * (2 + 2*G.B) * u := by
  let π := visits G C r X n
  let p := fun s => hazard G C (X s)
  let a := fun i => short G C r c n X i ^ 2
  let E := (2+2*R.K) * u * π.mean p + (2+2*G.B) * u * scale n
  have hi (i : I) : scale n * (R.l i * a i) ≤
      R.l i * π.mean (R.gain X i) + R.l i * E := by
    rw [← mul_add,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (by
      dsimp only [a,E,π,p]
      exact (R.averaged r hm hr hu ho ht i (hb i) (fun s => ha s i)).trans_eq (add_assoc _ _ _))
        (R.pos i).le)
  have sum := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [← mul_sum,sum_add_distrib,← sum_mul] at sum
  have loss : (∑ i, R.l i * π.mean (R.gain X i)) ≤ -R.d * π.mean p := by
    simp only [← Law.smul, Law.sum]
    exact π.mono_support fun s ht => hl s (visits_support G C r X hr n s ht)
  have hp : 0 ≤ π.mean p := Law.nonneg _ fun _ => hazard_nonneg _
  have small := mul_le_mul_of_nonneg_right hs hp
  intro i
  have one : R.l i * a i ≤ ∑ j, R.l j * a j :=
    single_le_sum (f := fun j => R.l j * a j)
      (fun j _ => mul_nonneg (R.pos j).le (sq_nonneg _)) (mem_univ i)
  apply one.trans
  apply le_of_mul_le_mul_left _ (scale_pos n)
  unfold E at sum
  unfold L at small ⊢
  linarith only [sum,loss,small]

end Rows
end

/-! Identification of a minimal rare group with an actual coalition
exit. Its signed coefficient is the expectation under the forced
actions, with the original independent marginals elsewhere. -/
section
open RareGroups
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}
variable {s : S}

theorem conditioned (x : Mix A s) (h : 0 < hazard G C x) :
    ∃ π : Law S, G.Exit C x (hazard G C x) π := by
  let p := transition G x
  let f (t : S) := if t ∈ C then 0 else p.mass t
  have eq (t : S) : f t = p.mass t * outside C t := by
    unfold f outside
    split <;> simp
  let π : Law S := {
    val := fun t => f t / hazard G C x
    property := ⟨fun t => div_nonneg (by unfold f; split <;> [exact le_rfl; exact p.pos _]) h.le, by
      rw [← sum_div,div_eq_iff h.ne',one_mul]
      exact sum_congr rfl fun t _ => eq t⟩ }
  exact ⟨π, fun t => (mul_div_cancel₀ (f t) h.ne').symm⟩

section
omit [Fintype S]

/-- Players using actions outside the support of the reference mixture. -/
def team (x : Mix A s) (a : Joint A s) : Finset I :=
  univ.filter (fun i => (x i).mass (a i) = 0)

theorem mem_changed (x : Mix A s) (a : Joint A s) (i : I) (d : A s i) :
    (⟨i,d⟩ : Σ j, A s j) ∈ changes (raw x) a ↔ i ∈ team x a ∧ a i = d := by
  simp [changes,team,raw]
  intro _
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem changed_iff (x : Mix A s) (a z : Joint A s) :
    changes (raw x) z = changes (raw x) a ↔
      team x z = team x a ∧ ∀ i ∈ team x a, z i = a i := by
  constructor
  · intro h
    have e (i : I) (d : A s i) := (mem_changed x z i d).symm.trans
      ((h ▸ Iff.rfl : (⟨i,d⟩ : Σ j, A s j) ∈ changes (raw x) z ↔
        (⟨i,d⟩ : Σ j, A s j) ∈ changes (raw x) a).trans (mem_changed x a i d))
    constructor
    · ext i
      exact ⟨fun hi => ((e _ _).mp ⟨hi,rfl⟩).1,fun hi => ((e _ _).mpr ⟨hi,rfl⟩).1⟩
    exact fun i hi => ((e _ _).mpr ⟨hi,rfl⟩).2
  rintro ⟨eq,h⟩
  ext ⟨i,d⟩
  rw [mem_changed,mem_changed,eq]
  by_cases hi : i ∈ team x a
  · rw [h i hi]
  simp [hi]

theorem force_eq_core (x : Mix A s) (a z : Joint A s)
    (h : changes (raw x) z = changes (raw x) a) :
    (joint (force x a (team x a))).mass z = core (raw x) (raw x) z := by
  obtain ⟨hz,he⟩ := (changed_iff x a z).mp h
  change (∏ i, (force x a (team x a) i).mass (z i)) = _
  rw [← prod_filter_mul_prod_filter_not univ (fun i => (x i).mass (z i) = 0)]
  have first : (∏ i ∈ team x z, (force x a (team x a) i).mass (z i)) = 1 := by
    rw [hz]
    exact prod_eq_one fun i hi => by simp [force,hi,pointMass,he i hi]
  rw [show (∏ i ∈ univ.filter (fun i => (x i).mass (z i) = 0),
    (force x a (team x a) i).mass (z i)) = 1 from first,one_mul]
  refine prod_congr rfl fun i hi => ?_
  have hn : i ∉ team x a := by
    rw [← hz]
    exact fun h => (mem_filter.mp hi).2 (mem_filter.mp h).2
  simp [force,hn,raw]

theorem team_subset (x : Mix A s) (a z : Joint A s) {K : Finset I}
    (hk : K ⊆ team x a) (hp : 0 < (joint (force x a K)).mass z) :
    team x z ⊆ K ∧ changes (raw x) z ⊆ changes (raw x) a := by
  have sub : team x z ⊆ K := by
    intro i hi
    by_contra hn
    have p := action_of_pos hp i
    simp [force,hn,(mem_filter.mp hi).2] at p
  refine ⟨sub,?_⟩
  rintro ⟨i,d⟩ hi
  obtain ⟨hz,hzi⟩ := (mem_changed x z i d).mp hi
  refine (mem_changed x a i d).mpr ⟨hk (sub hz),?_⟩
  have p := action_of_pos hp i
  have h : z i = a i := by
    by_contra hh
    simp [force,sub hz,pointMass,hh] at p
  exact h.symm.trans hzi

theorem force_positive (x : Mix A s) (a : Joint A s) :
    0 < (joint (force x a (team x a))).mass a := by
  rw [joint_mass]
  refine prod_pos fun i _ => ?_
  by_cases hi : i ∈ team x a
  · simp only [force, hi, ↓reduceIte, pointMass, Law.mass, zero_lt_one]
  rw [force,ite_eq_right hi]
  exact ((x i).pos _).lt_of_ne (Ne.symm (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)))
end

variable {x : Mix A s} {a : Joint A s}

theorem changed_minimal
    (hm : Minimal (groups (raw x) (Esc G C s)) (changes (raw x) a))
    {K : Finset I} (hk : K ⊆ team x a)
    (z : Joint A s) (hz : 0 < Esc G C s z)
    (hp : 0 < (joint (force x a K)).mass z) :
    changes (raw x) z = changes (raw x) a := by
  have sub := (team_subset x a z hk hp).2
  apply Subset.antisymm sub
  intro u hu
  by_contra hn
  exact hm ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ z,hz⟩),sub,fun h => hn (h hu)⟩

theorem minimal_coalition (hx : hazard G C x = 0)
    (ha : 0 < Esc G C s a)
    (hm : Minimal (groups (raw x) (Esc G C s)) (changes (raw x) a)) :
    ∃ q π, G.MinimalExit C x a (team x a) q π := by
  have pos : 0 < hazard G C (force x a (team x a)) := by
    rw [hazard,transition_mean]
    exact (mul_pos (force_positive x a) ha).trans_le
      (single_le_sum (f := fun z => (joint (force x a (team x a))).mass z * Esc G C s z)
        (fun _ _ => mul_nonneg (Law.pos _ _) (esc_nonneg _ _)) (mem_univ a))
  have ne : (team x a).Nonempty := by
    by_contra hn
    have eq : force x a (team x a) = x := by
      funext i
      simp [force,not_nonempty_iff_eq_empty.mp hn]
    rw [eq,hx] at pos
    exact lt_irrefl _ pos
  obtain ⟨π,hπ⟩ := conditioned _ pos
  refine ⟨_,π,ne,pos,hπ,?_⟩
  intro K hk
  apply hazard_closed
  rw [hazard,transition_mean]
  refine (Law.mono_support _ (g := fun _ => 0) ?_).trans (Law.const _ 0).le
  intro z hz
  by_contra! h
  have eq := (changed_iff x a z).mp (changed_minimal hm hk.1 z h hz)
  exact hk.2 (eq.1 ▸ (team_subset x a z hk.1 hz).1)

theorem minimal_coeff
    (hm : Minimal (groups (raw x) (Esc G C s)) (changes (raw x) a))
    (F : Joint A s → ℝ) (hz : ∀ z, Esc G C s z = 0 → F z = 0) :
    coeff (raw x) (Esc G C s) (raw x) F (changes (raw x) a) =
      (joint (force x a (team x a))).mean F := by
  let p := joint (force x a (team x a))
  unfold coeff
  calc
    _ = ∑ z ∈ (exits (Esc G C s)).filter (fun z => changes (raw x) z = changes (raw x) a),
          p.mass z * F z := by
      exact sum_congr rfl fun z h =>
        congrArg (· * F z) (force_eq_core x a z (mem_filter.mp h).2).symm
    _ = ∑ z ∈ exits (Esc G C s), p.mass z * F z := by
      refine sum_filter_of_ne ?_
      intro z he hn
      have hp := (p.pos z).lt_of_ne (Ne.symm (left_ne_zero_of_mul hn))
      exact changed_minimal hm (Subset.refl _) z (mem_filter.mp he).2 hp
    _ = _ := sum_filter_of_ne fun z _ hn => lt_of_le_of_ne (esc_nonneg _ _)
      (fun he => hn (by rw [hz z he.symm,mul_zero]))

namespace Tests
variable (T : Tests G m c C)

/-- Strict loss is tested only on genuine minimal departures whose
participating actions are best replies at the zero set. -/
def Departures : Prop :=
  ∀ s ∈ C, ∀ x ∈ T.Z s, ∀ (a : Joint A s) (H : Finset I) (q : ℝ) (π : Law S),
    G.MinimalExit C x a H q π → (∀ i ∈ H, (x i).mass (a i) = 0) →
    (∀ i ∈ H, ∀ d, T.g s x i d ≤ T.g s x i (a i)) →
    (joint (force x a H)).mean (T.F s x) < 0

theorem negative (h : T.Departures) : T.Negative := by
  intro s hs x hx J hJ hm hn
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hJ
  obtain ⟨q,π,hπ⟩ := minimal_coalition hx.2 (mem_filter.mp ha).2 hm
  rw [minimal_coeff hm _ (T.inactive s hs x)]
  exact h s hs x hx a (team x a) q π hπ (fun _ hi => (mem_filter.mp hi).2)
    (fun i hi => hn ⟨i,a i⟩ ((mem_changed x a i _).mpr ⟨hi,rfl⟩))

end Tests
end

/-! A fixed cutoff for tilting gives a bound on the change of any
bounded expectation. Normalization is performed separately for each
marginal. The estimate is needed even at products with vanishingly
small exit probabilities. -/
section

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {C : Finset S} {s : S}

omit [Fintype S] in
theorem tilt_product (x y : Mix A s) {V B : ℝ}
    (h : ∀ i, ∀ f : A s i → ℝ, (∀ a, |f a| ≤ B) → |(y i).mean f - (x i).mean f| ≤ V)
    (f : Joint A s → ℝ) (hf : ∀ a, |f a| ≤ B) :
    |(joint y).mean f - (joint x).mean f| ≤ Fintype.card I * V := by
  let z (H : Finset I) : Mix A s := fun i => if i ∈ H then y i else x i
  have bound (H : Finset I) :
      |(joint (z H)).mean f - (joint x).mean f| ≤ H.card * V := by
    induction H using Finset.induction_on with
    | empty =>
      have hz : z ∅ = x := by funext i; simp [z]
      simp [hz]
    | @insert j H hj ih =>
      have he (k : I) (hk : k ≠ j) : z (insert j H) k = z H k := by simp [z,hk]
      have hstep : |(joint (z (insert j H))).mean f - (joint (z H)).mean f| ≤ V := by
        rw [disintegrate j,disintegrate j (z H)]
        simp only [play_congr j he]
        rw [show z (insert j H) j = y j by simp [z],show z H j = x j by simp [z,hj]]
        exact h j _ (fun d => Law.bound _ hf)
      rw [card_insert_of_notMem hj,Nat.cast_succ,add_mul,one_mul,add_comm]
      exact (abs_sub_le _ _ _).trans (add_le_add hstep ih)
  have hz : z univ = y := by funext i; simp [z]
  simpa only [hz,card_univ] using bound univ

/-- Each action with a nontrivial multiplier has conditional exit
probability at least r. The resulting constant can depend on r. -/
theorem tilt_bound (x y : Mix A s) (α : ∀ j, A s j → ℝ)
    {r L M : ℝ} (hr : 0 < r) (hl : 0 < L) (hm : 0 ≤ M)
    (low : ∀ j d, L ≤ α j d) (size : ∀ j d, |α j d - 1| ≤ M)
    (mark : ∀ j d, α j d ≠ 1 → r ≤ (play j x d).mean (Esc G C s))
    (eq : ∀ j d, (y j).mass d * (x j).mean (α j) = (x j).mass d * α j d) :
    TiltBound G C x y (Fintype.card I * (2 * (M/r) / L)) := by
  have var (j : I) : (x j).mean (fun d => |α j d - 1|) ≤ (M/r) * hazard G C x := by
    rw [hazard,transition_mean,disintegrate j,← Law.smul]
    refine Law.mono _ fun d => ?_
    by_cases h : α j d = 1
    · rw [h,sub_self,abs_zero]
      exact mul_nonneg (by positivity) (Law.nonneg _ (esc_nonneg _))
    exact (size j d).trans (by
      have step := mul_le_mul_of_nonneg_left (mark j d h) (div_nonneg hm hr.le)
      rw [div_mul_cancel₀ _ hr.ne'] at step
      exact step)
  intro f B hb hf
  have bound (j : I) (g : A s j → ℝ) (hg : ∀ a, |g a| ≤ B) :=
    tilt_marginal (x j) (y j) (α j) hl (low j) (var j) (eq j) g B hb hg
  exact (tilt_product x y bound f hf).trans_eq (by ring)
end

/-! A communicating family of stable score zeroes satisfying the
fixed-cutoff loss and comparison tests supports a uniform equilibrium.
The perturbation uses a deterministic finite averaging window n+1 and
a reciprocal reward weight 1/(n + 1), chosen on the same scale. -/
section

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}

namespace Rows
variable (R : Rows G m c C)

omit [∀ s i, Nonempty (A s i)] in
theorem tolerance {e : ℝ} (he : 0 < e) :
    ∃ u : ℝ, 0 < u ∧ R.L * (2+2*R.K) * u ≤ R.d ∧
      ∀ i, R.L * (2+2*G.B) * u ≤ R.l i * e ^ 2 := by
  have sm (k b : ℝ) (hb : 0 < b) : ∀ᶠ n in atTop, k * scale n ≤ b :=
    (scale_limit.const_mul k).eventually (ge_mem_nhds (by simpa using hb : k * 0 < b))
  have ok : ∀ᶠ n in atTop, ∀ i, R.L * (2+2*G.B) * scale n ≤ R.l i * e^2 :=
    eventually_all.mpr fun i => sm _ _ (mul_pos (R.pos i) (sq_pos_of_pos he))
  obtain ⟨n,h,h'⟩ := (ok.and (sm (R.L * (2+2*R.K)) _ R.dpos)).exists
  exact ⟨scale n,scale_pos n,h',h⟩

include R in
theorem approximate (hm : Converges G m) (r : S) (hr : r ∈ C)
    (e : ℝ) (he : 0 < e) : ∃ X π, Approx G m c C X π e := by
  have he' : 0 < e/4 := by positivity
  obtain ⟨u,hu,hs,hb⟩ := R.tolerance he
  obtain ⟨n,⟨X,hX⟩,hbi,ha,hδ⟩ := ((R.fixed r hm he').and
    ((bias_small G C r c m hm R.bounded hu).and
    ((adjustment_small G C r c m hm R.bounded hu).and
      (scale_limit.eventually (ge_mem_nhds he'))))).exists
  let π := visits G C r X n
  have hp := visits_support G C r X hr n
  have ex (s : S) (hc : s ∈ C) := (hX s hc).1.1
  have agg := R.aggregate r hm hr hu (fun s hc => (hX s hc).2.1)
    (fun s hc => (hX s hc).1.2.2.1)
    (fun s hc => (hX s hc).1.2.2.2 (hX s hc).2.2) (hbi X) (ha X) hs
  refine ⟨X,π,hp,fun s hc => (ex s hc).trans (by linarith),?_,?_,?_⟩
  · intro s hc i d
    exact ((hX s hc).1.2.1 i d).trans (by linarith)
  · intro f B hB hf
    have low : π.mean (fun s => hazard G C (X s)) ≤ e / 4 :=
      (π.mono_support (fun s ht => ex s (hp s ht))).trans (π.const _).le
    have small : 2 * (scale n + π.mean (fun s => hazard G C (X s))) ≤ e := by
      linarith only [low,hδ]
    refine (visits_bound G C r X n f B hf).trans ?_
    have h := mul_le_mul_of_nonneg_left small hB
    rw [← mul_assoc,mul_comm B 2] at h
    exact h
  · intro i
    have sq := le_of_mul_le_mul_left ((agg i).trans (hb i)) (R.pos i)
    have sh := (sq_le_sq.mp sq).trans_eq (abs_of_pos he)
    have h : c i - π.mean (reward G X i) ≤ e :=
      (le_max_right _ _).trans (le_of_abs_le sh)
    exact sub_le_iff_le_add'.mp h

include R in
theorem occupation (hm : Converges G m) (hc : C.Nonempty) :
    ∃ b : I → ℝ, (∀ i, c i ≤ b i) ∧ Nonempty (SafeOccupation G m b C Unit) := by
  obtain ⟨r,hr⟩ := hc
  obtain ⟨X,π,h⟩ := limit (R.approximate hm r hr)
  exact exact_occupation X π R.common R.connect h

include R in
theorem statewise (hm : Converges G m) (cap : G.Cap m) (s : S) (hs : s ∈ C) :
    G.Statewise s := by
  obtain ⟨b,_,⟨O⟩⟩ := R.occupation hm ⟨s,hs⟩
  exact O.statewise cap s hs

end Rows
end

end MathEconLib.GameTheory.Stochastic.Game.Top
end

/-! The two uniform guarantees identify the discounted limit even when
the punishment values come from another construction. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Filter Topology Discounted
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m z : S → I → ℝ} {c : I → ℝ} {C : Finset S}

theorem Floor.le_cap (hf : G.Floor m) (hc : G.Cap z) (s : S) (i : I) : m s i ≤ z s i := by
  by_contra! h
  let e := (m s i - z s i) / 3
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨σ,hσ⟩ := hc s i e he
  obtain ⟨τ,hd,hτ⟩ := hf s i e he σ
  obtain ⟨n,lo,hi⟩ := (hτ.and hσ).exists
  have upper := hi τ hd
  dsimp only [e] at upper lo
  linarith

variable [∀ s i, Nonempty (A s i)]
theorem Floor.converges (hf : G.Floor m) (hc : G.Cap m) : Top.Converges G m := by
  obtain ⟨v,hv,lv,t,_⟩ := punishment G
  have eq : m = v := funext fun s => funext fun i =>
    le_antisymm (hf.le_cap hv s i) (lv.le_cap hc s i)
  rw [eq]
  exact t

namespace Top.Family
variable (F : Family G m c C)

theorem solve (hf : G.Floor m) (hc : G.Cap m) (hn : C.Nonempty)
    (stable : Robust C F.g F.Z) (compact : ∀ s ∈ C, IsCompact (F.Z s)) :
    ∃ s ∈ C, G.Statewise s := by
  obtain ⟨B,hB⟩ := F.bottom hn
  obtain ⟨R⟩ := F.rows hB stable compact
  obtain ⟨s,hs⟩ := hB.1
  exact ⟨s,hB.2.1 hs,R.statewise (hf.converges hc) hc s hs⟩

end Top.Family
end MathEconLib.GameTheory.Stochastic.Game
end

/-! A nonzero local index at the fixed cutoff yields an implemented
payoff in every bottom component. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Top.Family
open Finset Filter Topology Discounted Game.Occupation Index

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C B : Finset S}

variable (F : Family G m c C)

theorem solved (hf : G.Floor m) (hc : G.Cap m) (hn : C.Nonempty)
    (hg : ∀ s ∈ C, Continuous (F.g s))
    (hz : ∀ s ∈ C, Isolated (F.g s) (F.Z s))
    (hi : ∀ s ∈ C, ind (F.g s) (F.Z s) ≠ 0) :
    ∃ s ∈ C, G.Statewise s :=
  F.solve hf hc hn (robust C hg hz hi) (fun s hs => (hz s hs).2.1.isCompact)

end MathEconLib.GameTheory.Stochastic.Game.Top.Family
end

/-! The top-level implication at a fixed positive cutoff. Starting with
primitive score and tilt data, only the strict departure tests and
nonvanishing indices remain as inputs from the geometric construction. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Top.Tests
open Finset Filter Topology Discounted Game.Occupation Index

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {D : G.Data} {c : I → ℝ} {C B : Finset S}

variable (T : Tests G D.m c C)

theorem solved (hn : C.Nonempty) (hd : T.Departures)
    (hi : ∀ s ∈ C, ind (T.g s) (T.Z s) ≠ 0) : ∃ s ∈ C, G.Statewise s := by
  have hm := D.floors.converges D.caps
  have neg := T.negative hd
  obtain ⟨r,hr⟩ := hn
  have hb (i : I) : |c i| ≤ G.B := by rw [← T.common r hr]; exact D.bound r i
  obtain ⟨F,hg,hz⟩ := T.family hm neg hb
  exact F.solved D.floors D.caps ⟨r,hr⟩ (by rw [hg]; exact T.cg)
    (by rw [hg,hz]; exact T.isolated hm neg) (by rw [hg,hz]; exact hi)

theorem exclusion (hn : C.Nonempty) (ha : ∀ s ∈ C, ¬ G.Statewise s)
    (hd : T.Departures) : ∃ s ∈ C, ind (T.g s) (T.Z s) = 0 := by
  by_contra! hi
  obtain ⟨s,hs,h⟩ := T.solved hn hd hi
  exact ha s hs h

end MathEconLib.GameTheory.Stochastic.Game.Top.Tests
end
