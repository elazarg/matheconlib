/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Nested.Bounds

/-!
# Nested Raw

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Nested
open Finset Filter Topology Discounted Occupation Index Game.Top

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}

/-!
For a change whose contact hazard e is large, y measures escape
from the older class. Normally y = e. During a contraction y can
vanish, in which case at least one recipient has a strict loss.
-/
section
variable {m : S → I → ℝ} {M r g z : ℝ} {k : I}

namespace Scheme
variable (L : Scheme I S)

/-- Continuation scores with the indicated player's entry changed. -/
def changed (k : I) := Function.update L.low k (L.high k)

/-- Expected modified score under the proposed law. -/
def pay (k : I) (p : Law S) (i : I) := p.mean (L.changed k i)

/-- Weighted loss compensating for the modified score. -/
def Pressure (k : I) (p : Law S) (g M : ℝ) : Prop :=
  ∃ y : ℝ, 0 ≤ y ∧
    (∑ i ∈ L.book.members, L.row k i * L.pay k p i) ≤ -g*y ∧
    (∀ i ∈ L.book.members, p.mean (L.ray k) * L.pay k p i ≤ M*y) ∧
    (0 < y ∨ ∃ i ∈ L.book.members, L.pay k p i < 0)

/-- Tests on upper scores of potentially binding responses. -/
def High (G : Game A) (m : S → I → ℝ) (η : ℝ) (α : I → ℝ)
    (C : Finset S) (g M : ℝ) : Prop :=
  ∀ s ∈ C, ∀ x : Mix A s, G.Admits m α η C x → ∀ k d,
    0 < (G.response x k d).mean (L.ray k) → (G.response x k d).mean (L.high k) = 0 →
    L.Pressure k (G.response x k d) g M

/-- Required separation between perturbation and loss scales. -/
def Large (r g M : ℝ) := 0 < r ∧ r ≤ 1 ∧ (L.book.members.card:ℝ) * r * M < g

omit [DecidableEq I] [Fintype I] [Fintype S] in
theorem large (hg : 0 < g) (M : ℝ) : ∀ᶠ r in 𝓝[>] (0 : ℝ), L.Large r g M := by
  have hc : Continuous (fun r : ℝ => (L.book.members.card:ℝ)*r*M) := by fun_prop
  have lim : Tendsto (fun r : ℝ => (L.book.members.card:ℝ)*r*M) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one),
    lim.eventually (gt_mem_nhds hg)] with r hr h1 h2
  exact ⟨hr,h1,h2⟩

variable {L} {p : Law S}

omit [Fintype I] in
theorem Pressure.strict (h : L.Pressure k p g M) (hM : 0 ≤ M) (hr : L.Large r g M)
    (he : r ≤ p.mean (L.ray k)) :
    ∑ i ∈ L.book.members, L.price r k i * L.pay k p i < 0 := by
  obtain ⟨y,hy,loss,hcost,any⟩ := h
  have po := hr.1
  have bound (i : I) (hi : i ∈ L.book.members) : L.pay k p i ≤ M*y/r := by
    rw [le_div_iff₀ po, mul_comm]
    rcases le_total (L.pay k p i) 0 with hn | hp
    · exact (mul_nonpos_of_nonneg_of_nonpos po.le hn).trans (mul_nonneg hM hy)
    exact (mul_le_mul_of_nonneg_right he hp).trans (hcost i hi)
  simp only [price,add_mul,sum_add_distrib]
  rcases any with pos | ⟨i,hi,hneg⟩
  · have upper := L.book.extra_total po hr.2.1 (div_nonneg (mul_nonneg hM hy) po.le) bound
    have eq : L.book.members.card * r^2 * (M*y/r) =
        L.book.members.card * r * M * y := by field_simp
    rw [eq] at upper
    linarith only [upper,loss,mul_lt_mul_of_pos_right hr.2.2 pos]
  · by_cases py : 0 < y
    · have upper := L.book.extra_total po hr.2.1 (div_nonneg (mul_nonneg hM hy) po.le) bound
      have eq : L.book.members.card * r^2 * (M*y/r) =
          L.book.members.card * r * M * y := by field_simp
      rw [eq] at upper
      linarith only [upper,loss,mul_lt_mul_of_pos_right hr.2.2 py]
    have ey := hy.antisymm (le_of_not_gt py)
    rw [← ey,mul_zero] at loss
    refine add_neg_of_nonpos_of_neg loss (sum_neg' ?_ ⟨i,hi,?_⟩)
    · intro j hj
      have hn := bound j hj
      rw [← ey,mul_zero,zero_div] at hn
      exact mul_nonpos_of_nonneg_of_nonpos (L.book.extra_pos po j).le hn
    exact mul_neg_of_pos_of_neg (L.book.extra_pos po i) hneg

omit [Fintype I] in
theorem standard (he : 0 < p.mean (L.ray k))
    (loss : (∑ i ∈ L.book.members, L.row k i * L.pay k p i) ≤ -g * p.mean (L.ray k))
    (upper : ∀ i ∈ L.book.members, L.pay k p i ≤ M) : L.Pressure k p g M :=
  ⟨_,he.le,loss,fun i hi =>
    (mul_le_mul_of_nonneg_left (upper i hi) he.le).trans_eq (mul_comm _ _),Or.inl he⟩

end Scheme
end

/-! The two rows of the weighted test, applied to all minimal
departures and all indifferent unilateral changes. -/
section
variable {m : S → I → ℝ} {M r g z : ℝ} {k : I}

theorem negative_ramp {e a b : ℝ} (hr : 0 < r)
    (low : e ≤ 2 * r → a < 0) (high : r ≤ e → b < 0) :
    interp (ramp r e) a b < 0 := by
  rcases le_total e r with he | he
  · rw [ramp_zero hr he,interp_zero]
    exact low (by linarith)
  rcases le_total (2*r) e with hl | hl
  · rw [ramp_one hr hl,interp_one]
    exact high he
  exact lt_of_le_of_lt (interp_le (ramp_mem _ _) (le_max_left _ _) (le_max_right _ _))
    (max_lt (low hl) (high he))

namespace Scheme
variable {L : Scheme I S}
variable (h : L.Correct m η α C) (hr : 0 < r) (hb : 0 < b)
    (low : L.book.Low G m η α C r b) (hs : s ∈ C)
include h hr hb low hs

theorem joint_test (ex : G.MinimalExit C x a J q ρ)
    (hx : x ∈ (L.game r hr).Z G C s) (multi : ∀ i, J ≠ {i}) :
    (joint (force x a J)).mean ((L.game r hr).F G s x) < 0 := by
  have sound := h.sound hr
  have small (i : I) (hi : i ∈ J) : chance G L.book.root x i (a i) ≤ 2*r := by
    have sub := singleton_subset_iff.mpr hi
    have he : chance G C x i (a i) = 0 := by
      rw [chance_forced]
      exact hazard_zero (ex.stay {i} ⟨sub,fun hv => multi i (Subset.antisymm hv sub)⟩)
    have le : chance G L.book.root x i (a i) ≤ chance G C x i (a i) :=
      (G.response x i (a i)).mono (fun t => (h.ray i t).1.trans (h.ray i t).2)
    exact le.trans (he.trans_le (by positivity))
  rw [sound.joint_value ex multi]
  let f (i : I) := (transition G (force x a J)).mean (L.low i)
  change ∑ i, L.costs r i * f i < 0
  rw [costs_sum]
  have ok : L.book.Allows (transition G (force x a J)) r f :=
    fun i hi => h.base r i hi _
  refine (low s hs x (sound.safe hx) a J ex.stay small f ok).trans_lt ?_
  rw [hazard_eq ex.exit]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) ex.positive

theorem single_test (high : L.High G m η α C g M) (hM : 0 ≤ M) (size : L.Large r g M)
    (ex : G.MinimalExit C x a {k} q ρ) (hx : x ∈ (L.game r hr).Z G C s)
    (best : ∀ d, (L.game r hr).score G s x k d ≤ (L.game r hr).score G s x k (a k)) :
    (joint (force x a {k})).mean ((L.game r hr).F G s x) < 0 := by
  let d := a k
  let T := L.game r hr
  let p := G.response x k d
  let f (i : I) := p.mean (T.switchInc G x k d i)
  let e := p.mean (L.ray k)
  have sound := h.sound hr
  have safe := sound.safe hx
  rw [force_one]
  change (play k x d).mean (T.F G s x) < 0
  rw [sound.single_value safe.1 k d]
  change ∑ i, L.costs r i * interp (ramp r e) 1 (T.ratio i k) * f i < 0
  rw [factor_sum]
  refine negative_ramp hr ?_ ?_
  · intro le
    have small (i : I) (hi : i ∈ ({k} : Finset I)) :
        chance G L.book.root x i (a i) ≤ 2*r := by
      obtain rfl := mem_singleton.mp hi
      exact (p.mono (fun t => (h.ray _ t).1)).trans le
    have hf : L.book.Allows (transition G (force x a {k})) r f := by
      rw [force_one]
      exact h.allows hr G x k d
    refine (low s hs x safe a {k} ex.stay small f hf).trans_lt ?_
    rw [hazard_eq ex.exit]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) ex.positive
  intro le
  have eq : T.inc G x k d = L.high k := by
    funext t
    change interp (ramp (r/2) e) (L.low k t) (L.high k t) = _
    rw [ramp_one (half_pos hr) (by linarith),interp_one]
  have indifferent := sound.indifferent hx best
  change p.mean (T.inc G x k d) = 0 at indifferent
  rw [eq] at indifferent
  have hf : f = L.pay k p := by
    funext i
    unfold f Device.switchInc
    rw [eq]
    rfl
  rw [hf]
  exact (high s hs x safe k d (hr.trans_le le) indifferent).strict hM size le

theorem test (high : L.High G m η α C g M) (hM : 0 ≤ M) (size : L.Large r g M) :
    (L.game r hr).Tested G C s := by
  intro x hx a J q ρ ex _ best
  by_cases hJ : ∃ k, J = {k}
  · obtain ⟨k,rfl⟩ := hJ
    exact single_test h hr hb low hs high hM size ex hx (best k (mem_singleton_self _))
  exact joint_test h hr hb low hs ex hx (not_exists.mp hJ)

omit hr hb low hs in
theorem tested (valid : L.book.Valid G m η α C)
    (high : L.High G m η α C g M) (hg : 0 < g) (hM : 0 ≤ M) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ hr : 0 < r, ∀ s ∈ C, (L.game r hr).Tested G C s := by
  obtain ⟨b,hb,hb'⟩ := valid
  filter_upwards [hb',L.large hg M] with r lo size
  exact fun hr _ hs => test h hr hb lo hs high hM size

end Scheme
end

/-! Continuation in a family of contact systems with the same set of
recipients. The weights and contact hazards may vary. -/
section
variable {m : S → I → ℝ} {M r g z : ℝ} {k : I}
namespace Scheme

variable {P : Type} [TopologicalSpace P]

/-- Continuously varying schemes with uniform loss estimates. -/
structure Family (L : P → Scheme I S) : Prop where
  members : ∀ p q, (L p).book.members = (L q).book.members
  rank : ∀ p q i, ((L p).book.record i).rank = ((L q).book.record i).rank
  seed : ∀ i, Continuous fun p => (L p).book.seed i
  low : ∀ i t, Continuous fun p => (L p).low i t
  high : ∀ i t, Continuous fun p => (L p).high i t
  ray : ∀ i t, Continuous fun p => (L p).ray i t
  row : ∀ i k, Continuous fun p => (L p).row i k

section
omit [Fintype I] [Fintype S]
omit [DecidableEq I] in
theorem family_const (L : Scheme I S) : Family (fun _ : P => L) :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ => continuous_const,fun _ _ => continuous_const,
    fun _ _ => continuous_const,fun _ _ => continuous_const,fun _ _ => continuous_const⟩

namespace Family
variable {L : P → Scheme I S} (h : Family L)
include h
omit [DecidableEq I] in
theorem comp {Y : Type} [TopologicalSpace Y] {f : Y → P} (hf : Continuous f) :
    Family (fun v => L (f v)) :=
  ⟨fun p q => h.members (f p) (f q),fun p q => h.rank (f p) (f q),
    fun i => (h.seed i).comp hf,fun i t => (h.low i t).comp hf,
    fun i t => (h.high i t).comp hf,fun i t => (h.ray i t).comp hf,fun i k => (h.row i k).comp hf⟩

theorem varies {r : P → ℝ} (hc : Continuous r) (hr : ∀ p, 0 < r p) :
    Device.Varies (fun p => (L p).game (r p) (hr p)) := by
  rcases isEmpty_or_nonempty P with emp | hne
  · exact ⟨continuous_of_discreteTopology,fun _ _ => continuous_of_discreteTopology,
      fun _ _ => continuous_of_discreteTopology,fun _ _ => continuous_of_discreteTopology,
      fun _ _ => continuous_of_discreteTopology,fun _ => continuous_of_discreteTopology⟩
  let q := Classical.choice hne
  have ext (i : I) : Continuous fun p => (L p).book.extra (r p) i := by
    have eq (p : P) := h.rank p q i
    simp only [Account.extra,eq]
    exact (hc.pow 2).pow _
  have cost (i : I) : Continuous fun p => (L p).book.weight (r p) i :=
    (h.seed i).add (ext i)
  refine ⟨hc,h.low,h.high,h.ray,?_,?_⟩
  · exact fun i k => ((h.row k i).add (ext i)).div (cost i)
      (fun p => ((L p).weight_pos (hr p) i).ne')
  intro i
  change Continuous fun p => (L p).costs (r p) i
  have eq (p : P) := h.members p q
  simp only [costs,eq]
  by_cases hi : i ∈ (L q).book.members
  · simpa only [hi,↓reduceIte] using cost i
  simp only [hi,↓reduceIte]
  exact continuous_const

theorem fixed {r : ℝ} (hr : 0 < r) :
    Device.Varies (fun p => (L p).game r hr) :=
  h.varies continuous_const (fun _ => hr)

end Family
end

variable [∀ s i, Nonempty (A s i)]

/-- The index eventually meets the required lower bound at small positive scales. -/
def Carries (L : Scheme I S) (G : Game A) (C : Finset S) (s : S) (n : ℝ) :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ hr : 0 < r, n ≤ (L.game r hr).number G C s

/-- The auxiliary games eventually satisfy the departure tests. -/
def Passes (L : Scheme I S) (G : Game A) (C : Finset S) (s : S) :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ hr : 0 < r, (L.game r hr).Tested G C s

variable {L : Scheme I S} {n : ℝ}

theorem Carries.transfer {R : Scheme I S} {B : Finset S}
    (h : L.Carries G C s n)
    (eq : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ hr : 0 < r,
      (L.game r hr).number G C s = (R.game r hr).number G B s) : R.Carries G B s n := by
  filter_upwards [h,eq] with r hr he
  intro hp
  exact (hr hp).trans_eq (he hp)

theorem move {Y : Type} [MetricSpace Y] [PreconnectedSpace Y]
    {F : Y → Scheme I S} {β : Y → I → ℝ}
    (h : Family F) (ok : ∀ y, (F y).Correct D.m η (β y) C)
    (hs : s ∈ C)
    (tests : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ hr : 0 < r, ∀ y, ((F y).game r hr).Tested G C s)
    (p q : Y) (hp : (F p).Carries G C s n) : (F q).Carries G C s n := by
  apply hp.transfer
  filter_upwards [tests] with r ht
  intro hr
  exact ((h.fixed hr).number_lc (β := β) hs (fun y => (ok y).sound hr)
    (ht hr)).apply_eq_of_preconnectedSpace p q

end Scheme
end

/-! Limit of contact systems. The interval of cutoffs can be common
although the neighborhood isolating the fixed points need not be.
We first fix one positive cutoff in the common interval. -/
section
variable [∀ s i, Nonempty (A s i)]
namespace Scheme
variable {L : Scheme I S} {n a r : ℝ} {Y : Type} [MetricSpace Y]
    {F : Y → Scheme I S} {β : Y → I → ℝ} {p : Y}

theorem cutoff (h : L.Correct D.m η α C) (hs : s ∈ C)
    (test : ∀ t ∈ Set.Ioo (0 : ℝ) a, ∀ ht : 0 < t, (L.game t ht).Tested G C s)
    (hr : 0 < r) (ha : r < a) :
    L.Carries G C s n ↔ n ≤ (L.game r hr).number G C s := by
  let R := Set.Ioo (0 : ℝ) a
  let _ : PreconnectedSpace R := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  let T (t : R) := L.game t t.property.1
  have ct : Device.Varies T :=
    (family_const L).varies continuous_subtype_val (fun t => t.property.1)
  have hc := ct.number_lc (β := fun _ => α) hs (fun t => h.sound t.property.1)
    (fun t => test _ t.property t.property.1)
  have eq (t : ℝ) (ht : t ∈ R) :
      (L.game t ht.1).number G C s = (L.game r hr).number G C s :=
    hc.apply_eq_of_preconnectedSpace ⟨t,ht⟩ ⟨r,hr,ha⟩
  have near : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ R := Ioo_mem_nhdsGT (hr.trans ha)
  constructor
  · intro hn
    obtain ⟨t,ht,he⟩ := (near.and hn).exists
    exact (he ht.1).trans_eq (eq t ht)
  intro hn
  exact near.mono fun t ht _ => hn.trans_eq (eq t ht).symm

theorem nearby (h : Family F) (hs : s ∈ C) (Z : Set Y) (hp : p ∈ Z)
    (ok : ∀ v ∈ Z, (F v).Correct D.m η (β v) C)
    (tests : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ hr : 0 < r, ∀ v ∈ Z, ((F v).game r hr).Tested G C s) :
    ∀ᶠ v in 𝓝 p, v ∈ Z → ∀ n : ℝ, ((F v).Carries G C s n ↔ (F p).Carries G C s n) := by
  obtain ⟨a,ha,all⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp tests
  obtain ⟨r,hr,hra⟩ := exists_between (show 0 < a from ha)
  have credit (v : Y) (hv : v ∈ Z) (n : ℝ) :
      (F v).Carries G C s n ↔ n ≤ ((F v).game r hr).number G C s :=
    cutoff (ok v hv) hs (fun _ ht ht' => all ht ht' v hv) hr hra
  have tr := ((h.comp
    (show Continuous (fun x : Z => x.val) from continuous_subtype_val)).fixed hr).number_lc
    (β := fun v : Z => β v) hs (fun v => (ok v v.property).sound hr)
    (fun v => all ⟨hr,hra⟩ hr v v.property)
  have ev := (IsLocallyConstant.iff_eventually_eq _).mp tr ⟨p,hp⟩
  have eq : ∀ᶠ v in 𝓝[Z] p, ((F v).game r hr).number G C s =
      ((F p).game r hr).number G C s := by
    rw [← map_nhds_subtype_val (x := (⟨p,hp⟩ : Z))]
    exact ev
  filter_upwards [eventually_nhdsWithin_iff.mp eq] with v hv
  intro hz n
  rw [credit v hz,credit p hp,hv hz]

omit [∀ s i, Nonempty (A s i)] in
theorem fixed_tests {b g M : ℝ} (h : L.Correct D.m η α C)
    (hb : 0 < b) (hM : 0 ≤ M) (hs : s ∈ C)
    (lo : L.book.Low G D.m η α C r b) (hi : L.High G D.m η α C g M)
    (hr : L.Large r g M) : (L.game r hr.1).Tested G C s :=
  test h hr.1 hb lo hs hi hM hr

omit [∀ s i, Nonempty (A s i)] in
theorem common_tests {T : Account I S} {w : I → ℝ} {g M : ℝ}
    (valid : T.Valid G D.m η w C) (hg : 0 < g) (hM : 0 ≤ M) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ hr : 0 < r, ∀ L : Scheme I S, L.book = T →
      ∀ α ≤ w, L.Correct D.m η α C → L.High G D.m η α C g M →
      ∀ s ∈ C, (L.game r hr).Tested G C s := by
  obtain ⟨b,hb,low⟩ := valid
  have hc : Continuous (fun r : ℝ => (T.members.card:ℝ)*r*M) := by fun_prop
  have lim : Tendsto (fun r : ℝ => (T.members.card:ℝ)*r*M) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  filter_upwards [low,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one),
    lim.eventually (gt_mem_nhds hg)] with r lo h1 size
  intro hr L hT α ha ok hi s hs
  have lo' : L.book.Low G D.m η α C r b := by
    rw [hT]
    exact fun s hs x hx => lo s hs x ⟨hx.1,fun i d =>
      (hx.2 i d).trans (add_le_add_left (ha i) _)⟩
  exact test ok hr hb lo' hs hi hM ⟨hr,h1,by rw [hT]; exact size⟩

end Scheme
end

end MathEconLib.GameTheory.Stochastic.Game.Nested
end
