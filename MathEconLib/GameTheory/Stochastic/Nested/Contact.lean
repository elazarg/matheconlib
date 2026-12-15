/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.Morse.Motion
public import MathEconLib.GameTheory.Stochastic.Nested.Rebase

/-!
# Nested Contact

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Nested

/-! Recover the quantitative estimate for a free owner directly
from the derivative at the coordinate minimum. -/
section
open Finset Filter Topology Discounted Occupation Index Game.Top

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}
open Morse
variable [∀ s i, Nonempty (A s i)]
variable {H : Finset S} {g : ℝ} {k : I}
    {U W Y : S → Set (I → ℝ)} {v : S → ℝ} {y : I → I → ℝ} {L R : Scheme I S}

variable {P : File I S} {k : I} {d : A s k} {a₀ : ℝ} {M : ℝ}

open Classical in
/-- Excess relative to the current reference vector on exit. -/
def excess (C : Finset S) (α : I → ℝ) (u : S → I → ℝ) (k : I) (t : S) : ℝ :=
  if t ∈ C then 0 else u t k - α k

omit [∀ s i, Nonempty (A s i)] in
theorem Scheme.Rate.relax (h : L.Rate G D.m η α C k g) (le : a₀ ≤ g)
    (ok : L.Correct D.m η α C) : L.Rate G D.m η α C k a₀ := by
  intro s hs x hx d hz
  have hn : 0 ≤ (G.response x k d).mean (L.ray k) := Law.nonneg _ fun t =>
    le_trans (by unfold outside; split <;> norm_num) (ok.ray k t).1
  exact (h s hs x hx d hz).trans (mul_le_mul_of_nonneg_right (neg_le_neg le) hn)

omit [∀ s i, Nonempty (A s i)] in
theorem Scheme.Ready.relax (h : L.Ready G D.m η α C g)
    (hp : 0 < a₀) (le : a₀ ≤ g) : L.Ready G D.m η α C a₀ :=
  { h with rates := fun k => (h.rates k).relax le h.toCorrect, gap := hp }

theorem File.State.relax (h : P.State D η U α C v g)
    (hp : 0 < a₀) (le : a₀ ≤ g) : P.State D η U α C v a₀ :=
  { h with ready := h.ready.relax hp le }

theorem File.Present.relax (h : P.Present D η V b U α C v g)
    (hp : 0 < a₀) (le : a₀ ≤ g) : P.Present D η V b U α C v a₀ :=
  { h with ready := h.ready.relax hp le }

omit [∀ s i, Nonempty (A s i)] in
theorem exterior_height (tu : D.Tuple η V b U) (hb : 0 < b)
    (ext : Guardian.Exterior D η U C u) (t : S) (ht : t ∉ C) :
    G.live V t (u t) < b := by
  by_cases hs : G.Statewise t
  · simpa only [live,hs,↓reduceIte] using hb
  exact (ite_eq_right hs : G.live V t (u t) = _).trans_lt
    (part_subset ((tu t).2 hs) ((ext t ht).2 hs).1).2

/-- Strict gaps retained by the recorded constraints. -/
def File.Gaps (P : File I S) (G : Game A) (V : S → (I → ℝ) → ℝ) (b : ℝ) (C : Finset S)
    (g : ℝ) : Prop :=
  ∀ i, i ∉ P.plan.book.members → ∀ t ∉ C, G.live V t (P.label i t) ≤ b - g

theorem File.State.gaps (h : P.State D η U α C v g) (tu : D.Tuple η V b U) (hb : 0 < b) :
    ∃ a : ℝ, 0 < a ∧ a ≤ g ∧ P.Gaps G V b C a := by
  have ev : ∀ᶠ r in 𝓝 (0 : ℝ), P.Gaps G V b C r := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun hi =>
      eventually_all.mpr fun t => eventually_all.mpr fun ht => ?_
    have hlt := exterior_height tu hb (h.ext i) t (by rwa [h.current i hi])
    filter_upwards [eventually_lt_nhds (sub_pos.mpr hlt)] with r hr
    linarith only [hr]
  have ok : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r ≤ g ∧ P.Gaps G V b C r :=
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
      ((ev.and (ge_mem_nhds h.ready.gap)).mono
        (fun _ h => h.symm) |>.filter_mono nhdsWithin_le_nhds)
  exact ok.exists

/-- Witness identifying a binding player and a contact point. -/
structure Owner (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ)
    (b : ℝ) (C : Finset S) (α : I → ℝ) (L : Scheme I S) (k : I) (w : I → ℝ) : Prop where
  common : SharedContact D η c V C w
  height : ∀ t ∈ C, V t w = b
  covers : α ≤ w
  at_floor : w k = α k
  lower : ∀ t ∈ C, D.lo η t ≤ α
  facing : ∀ t ∈ C, Facing (V t) (D.lo η t) (G.high t) k w
  row : ∀ t ∈ C, L.row k = weights (V t) w k L.book.seed
  free : k ∉ L.book.members
  supp : L.Supported
  tight : ∀ i ∈ L.book.members, ∀ t ∈ C, D.lo η t i = α i
  increment : ∀ i ∈ L.book.members, L.low i = Scheme.delta D.m η α i

namespace Owner
variable (h : Owner D η c V b C α L k w)
include h
open Classical in
omit [∀ s i, Nonempty (A s i)] in
theorem estimate (hu : D.Inputs η u) (hs : s ∈ C)
    (safe : G.Admits D.m α η C x)
    (hz : (G.response x k d).mean (excess C α u k) = 0) :
    L.rawValue k (G.response x k d) ≤ (G.response x k d).mean (fun t =>
      if t ∈ C then 0 else G.live V t (u t) - b) := by
  let f := Function.update L.low k (excess C α u k)
  have he : f k = excess C α u k := Function.update_self _ _ _
  have mem (i : I) (hm : weights (V s) w k L.book.seed i ≠ 0) : i ∈ L.book.members := by
    rw [← h.row s hs] at hm
    exact by_contra fun hn => hm (h.supp i hn k)
  have eq (i : I) (hi : i ∈ L.book.members) : f i = L.low i :=
    Function.update_of_ne (show i ≠ k from fun e => h.free (e ▸ hi)) _ _
  have val : L.rawValue k (G.response x k d) =
      ∑ i, weights (V s) w k L.book.seed i * (G.response x k d).mean (f i) := by
    rw [← h.row s hs,← h.supp.sum]
    exact sum_congr rfl fun i hi => by rw [eq i hi]
  rw [val,← h.height s hs]
  refine h.common.owner_raw hs hu h.covers (h.lower s hs) (h.facing s hs) h.at_floor
    he ?_ ?_ safe (he ▸ hz)
  · intro i _ hi t ht
    rw [eq i (mem i hi),h.increment i (mem i hi)]
    exact sub_eq_zero.mpr (h.tight i (mem i hi) t ht)
  intro i _ hi t _
  rw [eq i (mem i hi),h.increment i (mem i hi)]
  exact sub_le_sub_right ((hu.box h.common.land.small.1.le t i).1) _
end Owner
end

/-! Simultaneous owner sites for the free rows of a scheme. The points
in the frozen rows are unused and normalized to zero. Independent choices
of current minimizing labels have a common cluster filter, including at a
closed component. -/
section
open Filter Topology Morse

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {C : Finset S} {η c b : ℝ} {D : G.Data}
    {α : I → ℝ} {V : S → (I → ℝ) → ℝ} {L : Scheme I S}
    {U : S → Set (I → ℝ)}

/-- Contact points for the collection of recorded players. -/
structure Sites (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) (b : ℝ)
    (U : S → Set (I → ℝ)) (α : I → ℝ) (C : Finset S) (L : Scheme I S)
    (y : I → I → ℝ) : Prop where
  point : ∀ i, i ∉ L.book.members → ∀ t ∈ C, y i ∈ closure (U t)
  facing : ∀ i, i ∉ L.book.members → ∀ t ∈ C,
    Facing (V t) (D.lo η t) (G.high t) i (y i)
  height : ∀ i, i ∉ L.book.members → ∀ t ∈ C, V t (y i) = b
  owner : ∀ i, i ∉ L.book.members → y i i = α i
  zero : ∀ k, k ∉ L.book.members → ∀ i, i ∉ L.book.members → ∀ t ∈ C,
    weights (V t) (y k) k L.book.seed i = 0
  frozen : ∀ i ∈ L.book.members, y i = 0

theorem sites_exists (land : Landscape D η c V) (tu : D.Tuple η V b U)
    (hne : C.Nonempty) (live : ∀ s ∈ C, ¬ G.Statewise s)
    (hm : ∀ s ∈ C, Minima (U s) α)
    (same : ∀ s ∈ C, ∀ t ∈ C, U s = U t)
    (cov : L.Covered D.m η α C) (sup : L.Supported) :
    ∃ y, Sites D η V b U α C L y := by
  obtain ⟨s₀,hs₀⟩ := hne
  choose x hx xown using (hm s₀ hs₀).attain
  let y (i : I) := if i ∈ L.book.members then (0 : I → ℝ) else x i
  have point (i : I) (hi : i ∉ L.book.members) (s : S) (hs : s ∈ C) :
      y i ∈ closure (U s) := by
    rw [same s hs s₀ hs₀]
    simpa only [y,hi,↓reduceIte] using hx i
  have own (i : I) (hi : i ∉ L.book.members) : y i i = α i := by
    simpa only [y,hi,↓reduceIte] using xown i
  have strict (i : I) (hi : i ∉ L.book.members) (s : S) (hs : s ∈ C) :
      D.lo η s i < α i := by
    unfold Data.lo
    linarith only [cov i hi s hs]
  have facts (i : I) (hi : i ∉ L.book.members) (s : S) (hs : s ∈ C) :
      Facing (V s) (D.lo η s) (G.high s) i (y i) ∧ V s (y i) = b := by
    have hc := (tu s).2 (live s hs)
    have sm := land.potential.smooth s
    have low (z : I → ℝ) (hz : z ∈ U s) : y i i < z i :=
      (own i hi).trans_lt ((hm s hs).strict sm.continuous hc (strict i hi s hs) z hz)
    exact ⟨facing sm hc (point i hi s hs) low,
      contact_height sm.continuous hc (point i hi s hs) low⟩
  refine ⟨y,point,fun i hi s hs => (facts i hi s hs).1,
    fun i hi s hs => (facts i hi s hs).2,own,?_,fun i hi => ite_eq_left hi⟩
  intro k hk i hi s hs
  by_cases he : i = k
  · subst i
    rw [weights_self,sup.inactive hk]
  exact (facts k hk s hs).1.weight_zero he
    ((strict i hi s hs).trans_le ((hm s hs).lower _ (point k hk s hs) i)) _

theorem sites_limit {T : Type*} {f : Filter T} [NeBot f] {r : T → ℝ} {β : T → I → ℝ}
    {W : T → S → Set (I → ℝ)} {y : T → I → I → ℝ}
    (land : Landscape D η c V) (hne : C.Nonempty) (_live : ∀ s ∈ C, ¬ G.Statewise s)
    (hm : ∀ s ∈ C, Minima (U s) α)
    (_same : ∀ s ∈ C, ∀ t ∈ C, U s = U t) (_sup : L.Supported)
    (h : ∀ s ∈ C, Approaches (fun n => W n s) f (U s)) (hr : Tendsto r f (𝓝 b))
    (_tu' : ∀ᶠ n in f, D.Tuple η V (r n) (W n))
    (hm' : ∀ᶠ n in f, ∀ s ∈ C, Minima (W n s) (β n))
    (_same' : ∀ᶠ n in f, ∀ s ∈ C, ∀ t ∈ C, W n s = W n t)
    (pts : ∀ᶠ n in f, Sites D η V (r n) (W n) (β n) C L (y n))
    (_cov : ∀ᶠ n in f, L.Covered D.m η (β n) C) :
    ∃ g ≤ f, NeBot g ∧ ∃ z, Tendsto y g (𝓝 z) ∧ Sites D η V b U α C L z := by
  obtain ⟨s₀,hs₀⟩ := hne
  let R := Set.univ.pi (fun _ : I => insert (0 : I → ℝ) (Set.Icc (D.lo η s₀) (G.high s₀)))
  have compact : IsCompact R := isCompact_univ_pi (fun _ => isCompact_Icc.insert _)
  have bd : ∀ᶠ n in f, y n ∈ R := by
    filter_upwards [pts] with n hn i _
    by_cases hi : i ∈ L.book.members
    · exact Or.inl (hn.frozen i hi)
    exact Or.inr (hn.facing i hi s₀ hs₀).box
  obtain ⟨z,_,hz⟩ := compact.exists_mapClusterPt_of_frequently bd.frequently
  obtain ⟨g,hg,tz⟩ := mapClusterPt_iff_ultrafilter.mp hz
  have tm := ((h s₀ hs₀).minima (hm s₀ hs₀) (hm'.mono fun _ m => m _ hs₀)).mono_left hg
  have pp := pts.filter_mono hg
  have ti := tendsto_pi_nhds.mp tz
  refine ⟨g,hg,inferInstance,z,tz,?_,?_,?_,?_,?_,?_⟩
  · intro i hi s hs
    exact ((h s hs).mono hg).limit_mem (ti i) (pp.mono fun _ p => p.point i hi s hs)
  · intro i hi s hs
    exact facing_limit (land.potential.smooth s) (ti i) (pp.mono fun _ p => p.facing i hi s hs)
  · intro i hi s hs
    exact tendsto_nhds_unique (((land.potential.smooth s).continuous.tendsto _).comp (ti i))
      ((hr.mono_left hg).congr' (pp.mono fun _ p => (p.height i hi s hs).symm))
  · intro i hi
    exact tendsto_nhds_unique (tendsto_pi_nhds.mp (ti i) i)
      ((tendsto_pi_nhds.mp tm i).congr' (pp.mono fun _ p => (p.owner i hi).symm))
  · intro k hk i hi s hs
    have ct := (continuous_apply i).comp
      (continuous_weights (land.potential.smooth s) k L.book.seed)
    exact tendsto_nhds_unique ((ct.tendsto _).comp (ti k))
      (tendsto_const_nhds.congr' (pp.mono fun _ p => (p.zero k hk i hi s hs).symm))
  intro i hi
  exact tendsto_nhds_unique (ti i) (tendsto_const_nhds.congr'
    (pp.mono fun _ p => (p.frozen i hi).symm))
end

/-! A class before restoring communication. This intermediate form
is useful both after an activation and immediately above a birth. -/
section
open Finset Filter Topology Discounted Occupation Index Game.Top

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}
open Morse
variable [∀ s i, Nonempty (A s i)]
variable {H : Finset S} {g : ℝ} {k : I}
    {U W Y : S → Set (I → ℝ)} {v : S → ℝ} {y : I → I → ℝ} {L R : Scheme I S}
variable {P : File I S} {d : I → S → I → ℝ} {a₀ : ℝ}

namespace File
/-- Data for updating the scheme at a new contact. -/
structure Frame (P : File I S) (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ)
    (b : ℝ) (U : S → Set (I → ℝ)) (α : I → ℝ) (H : Finset S)
    (v : S → ℝ) (g : ℝ) : Prop
    extends P.State D η U α H v g, P.Contacts D η V b U H where
  live : ∀ t ∈ H, ¬ G.Statewise t
  minima : ∀ t ∈ H, Minima (U t) α
  common : ∀ s ∈ H, ∀ t ∈ H, U s = U t
  shared : ∀ i, i ∉ P.plan.book.members → SharedContact D η c V H (P.pt i)
  gaps : P.Gaps G V b H g

theorem Present.frame (h : P.Present D η V b U α H v g)
    (land : G.Landscape D η c V) (tu : D.Tuple η V b U) (hb : 0 < b) :
    ∃ a₀, P.Frame D η c V b U α H v a₀ := by
  obtain ⟨a,ha,le,gap⟩ := h.toState.gaps tu hb
  exact ⟨a,h.toState.relax ha le,h.toContacts,h.live,h.minima,h.common,h.contact land tu,gap⟩

namespace Frame
variable (h : P.Frame D η c V b U α H v g)
    (red : P.plan.Reduced R G D.m η α H C g v)
include h red

theorem current' (k : I) (hk : k ∉ R.book.members) : P.scope k = H :=
  h.current k (fun hi => hk (red.extend hi))

theorem ray' (k : I) (hk : k ∉ R.book.members) : R.ray k = outside H := by
  rw [red.sameRay,h.ray,h.current' red k hk]

theorem owner' (k : I) (hk : k ∉ R.book.members) :
    Owner D η c V b C α R k (P.pt k) := by
  have hn : k ∉ P.plan.book.members := fun hi => hk (red.extend hi)
  refine ⟨(h.shared k hn).restrict red.subset,fun t ht => h.height k hn t (red.subset ht),
    h.above k,h.owner k,?_,fun t ht => h.facing k hn t (red.subset ht),?_,hk,red.sup,?_,red.active⟩
  · intro t ht i
    change D.m t i - η ≤ _
    linarith only [h.toState.bound t (red.subset ht) i]
  · intro t ht
    rw [red.row,red.seed,h.row k hn t (red.subset ht)]
  intro i hi t ht
  change D.m t i - η = _
  linarith only [red.tight i hi t ht]

/-- Changes in scores induced by new continuation labels. -/
def increments (C : Finset S) (α : I → ℝ) (d : I → S → I → ℝ) :=
  fun i => excess C α (d i) i

open Classical in
theorem original : R.rebase (increments C α (fun i t => if t ∈ H then P.pt i else P.label i t))
      (outside C) = R.rebase R.high (outside C) := by
  let d (i : I) (t : S) := if t ∈ H then P.pt i else P.label i t
  have he (i : I) (hi : i ∉ R.book.members) : increments C α d i = R.high i := by
    funext t
    rw [red.sameHigh,h.high,h.current' red i hi]
    by_cases ht : t ∈ H
    · simp [increments,excess,d,ht,h.owner]
    have hn : t ∉ C := fun hc => ht (red.subset hc)
    simp [increments,excess,d,ht,hn]
  have change (f : I → S → ℝ) :
      (fun i => if i ∈ R.book.members then f i else increments C α d i) =
      fun i => if i ∈ R.book.members then f i else R.high i := by
    funext i
    by_cases hi : i ∈ R.book.members <;> simp [hi,he]
  change R.rebase (increments C α d) _ = _
  unfold Scheme.rebase
  rw [change,change]

theorem motion (ok : ∀ i, D.Inputs η (d i))
    (le : ∀ i, i ∉ R.book.members → ∀ t ∉ C, G.live V t (d i t) ≤ b)
    (gap : ∀ i, i ∉ R.book.members → ∀ t ∉ H, G.live V t (d i t) ≤ b - g) :
    R.Motion G D.m η α H C g (increments C α d) (outside C) := by
  classical
  refine ⟨⟨Scheme.outside_antitone red.subset,le_rfl⟩,?_,?_,?_⟩
  · intro i hi t
    unfold increments excess
    by_cases ht : t ∈ C
    · rw [ite_eq_left ht]
      exact sub_nonpos.mpr (h.toState.bound _ (red.subset ht) i)
    rw [ite_eq_right ht]
    linarith only [((ok i).box (h.shared i (fun h => hi (red.extend h))).land.small.1.le t i).1]
  · exact fun _ _ _ ht => ite_eq_left ht
  intro i hi s hs x hx a hz
  have own := h.owner' red i hi
  refine (own.estimate (ok i) hs hx hz).trans ?_
  exact SharedContact.exterior_gap _ red.subset (le i hi) (gap i hi)

theorem restore (ok : ∀ i, D.Inputs η (d i))
    (hp : 0 < a₀) (small : a₀ ≤ g)
    (gap : ∀ i, i ∉ R.book.members → ∀ t ∉ C, G.live V t (d i t) ≤ b - a₀) :
    (R.rebase (increments C α d) (outside C)).Ready G D.m η α C a₀ := by
  classical
  have corr : (R.rebase (increments C α d) (outside C)).Correct D.m η α C := by
    refine Scheme.rebase_correct red.toCorrect
      ⟨Scheme.outside_antitone (red.subset.trans (red.root.symm ▸ h.root)),le_rfl⟩ ?_
      (fun _ _ _ ht => ite_eq_left ht)
    intro i hi t
    unfold increments excess
    by_cases ht : t ∈ C
    · rw [ite_eq_left ht]
      exact sub_nonpos.mpr (h.toState.bound _ (red.subset ht) i)
    rw [ite_eq_right ht]
    linarith only [((ok i).box (h.shared i (fun h => hi (red.extend h))).land.small.1.le t i).1]
  refine ⟨corr,red.sup,red.valid,?_,hp⟩
  intro i
  by_cases hi : i ∈ R.book.members
  · exact Scheme.rebase_rate ((red.rates i).relax small red.toCorrect) red.sup hi
  intro s hs x hx a hz
  let S' := R.rebase (increments C α d) (outside C)
  have he : S'.ray i = outside C := ite_eq_right hi
  have hhi : S'.high i = increments C α d i := ite_eq_right hi
  change (G.response x i a).mean (S'.high i) = 0 at hz
  rw [hhi] at hz
  change (∑ j, S'.row i j * S'.pay i (G.response x i a) j) ≤
    -a₀ * (G.response x i a).mean (S'.ray i)
  rw [he,← (show S'.Supported from red.sup).sum,Scheme.value S' i _ hi]
  unfold S'
  rw [Scheme.rebase_value]
  exact ((h.owner' red i hi).estimate (ok i) hs hx hz).trans
    (SharedContact.direct_gap _ (gap i hi))

end Frame
end File
end

/-! Move the contact hazards and then the exterior labels. The
parameter space includes the boundary labels as well as a point in
the box interior of each removed state. -/
section
open Finset Filter Topology Discounted Occupation Index Game.Top

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}
open Morse
variable [∀ s i, Nonempty (A s i)]
variable {H : Finset S} {g : ℝ} {k : I}
    {U W Y : S → Set (I → ℝ)} {v : S → ℝ} {y : I → I → ℝ} {L R : Scheme I S}
variable {P : File I S} {d : I → S → I → ℝ} {a₀ : ℝ}

namespace File.Frame
variable (h : P.Frame D η c V b U α H v g)
    (red : P.plan.Reduced R G D.m η α H C g v)
    (land : G.Landscape D η c V) (tu : D.Tuple η V b U)

include h in
theorem in_closure (i : I) (t : S) (ht : t ∈ H) : P.pt i ∈ closure (U t) := by
  by_cases hi : i ∈ P.plan.book.members
  · exact subset_closure (h.frozen i hi t (h.sub i ht))
  exact h.point i hi t ht

include h red land tu in
theorem move_labels :
    ∃ d : I → S → I → ℝ, (∀ i, D.Inputs η (d i)) ∧
      (∀ i, i ∉ R.book.members → Guardian.Exterior D η U C (d i)) ∧
      ∀ s ∈ C, (R.rebase (increments C α d) (outside C)).Carries G C s (v s) := by
  classical
  let J := I × {t // t ∈ H}
  let w (j : J) := P.pt j.1
  let F (j : J) := V j.2.val
  let X (j : J) := U j.2.val
  let l (j : J) := D.lo η j.2.val
  let u (j : J) := G.high j.2.val
  obtain ⟨Q,z,hQ,hw,hz,hint,hmem⟩ := move_exterior
    (J := J) (F := F) (l := l) (u := u) (w := w) (U := X) (b := b)
    (fun j => (land.potential.smooth _).continuous)
    (fun j => D.nondegenerate land.small.1.le j.2.val)
    (fun j => (tu _).2 (h.live _ j.2.property))
    (fun j => h.in_closure _ _ j.2.property)
  let Y := ↥Q
  let _ : PreconnectedSpace Y := isPreconnected_iff_preconnectedSpace.mp hQ
  let f (y : Y) (i : I) (t : S) :=
    if ht : t ∈ H then y.val (i,⟨t,ht⟩) else P.label i t
  let e (y : Y) := increments C α (f y)
  have he (i : I) (t : S) : Continuous (fun y => e y i t) := by
    by_cases ht : t ∈ C
    · simp only [e,increments,excess,ht,↓reduceIte]
      exact continuous_const
    simp only [e,increments,excess,ht,↓reduceIte]
    by_cases hm : t ∈ H
    · simp only [f,hm,↓reduceDIte]
      have hc : Continuous (fun y : Y => y.val (i,⟨t,hm⟩)) :=
        (continuous_apply ((i,⟨t,hm⟩) : J)).comp
          (show Continuous (fun y : Y => (y.val : J → I → ℝ)) from continuous_subtype_val)
      exact ((continuous_apply i).comp hc).sub continuous_const
    simp only [f,hm,↓reduceDIte]
    exact continuous_const
  have ok (y : Y) (i : I) : D.Inputs η (f y i) := by
    intro t
    by_cases ht : t ∈ H
    · refine ⟨fun hs => (h.live _ ht hs).elim,fun _ => ?_⟩
      rw [Data.box_eq]
      simpa only [f,ht,↓reduceDIte] using (hmem _ y.property (i,⟨t,ht⟩)).1
    simpa only [f,ht,↓reduceDIte] using h.inputs i t
  have outside' (y : Y) (i : I) (hi : i ∉ R.book.members) (t : S) (ht : t ∉ H) :
      G.live V t (f y i t) ≤ b-g := by
    simpa only [f,ht,↓reduceDIte] using h.gaps i (fun hv => hi (red.extend hv)) t ht
  have move (y : Y) : R.Motion G D.m η α H C g (e y) (outside C) := by
    refine h.motion red (ok y) ?_ (outside' y)
    intro i hi t _
    by_cases ht : t ∈ H
    · simp only [MathEconLib.GameTheory.Stochastic.Game.live,
      h.live t ht,↓reduceIte,f,ht,↓reduceDIte]
      exact (hmem _ y.property (i,⟨t,ht⟩)).2.1
    exact (outside' y i hi t ht).trans (sub_le_self _ h.ready.gap.le)
  let p : Y := ⟨w,hw⟩
  let q : Y := ⟨z,hz⟩
  refine ⟨f q,ok q,?_,?_⟩
  · intro i hi t ht
    by_cases hm : t ∈ H
    · obtain ⟨hz',hint'⟩ := hint (i,⟨t,hm⟩)
      simp only [f,hm,↓reduceDIte]
      exact ⟨fun hs => (h.live t hm hs).elim,fun _ =>
        ⟨hz',Data.mem_interior_box.mpr hint'⟩⟩
    have old := h.ext i t (by rwa [h.current' red i hi])
    simpa only [f,hm,↓reduceDIte] using old
  intro s hs
  have init : f p = fun i t => if t ∈ H then P.pt i else P.label i t := by
    funext i t
    by_cases ht : t ∈ H <;> simp [f,p,w,ht]
  have sub : H ⊆ R.book.root := by rw [red.root]; exact h.root
  refine red.toLink.move (v := e) (a' := fun _ => outside C) sub he
    (fun _ => continuous_const) move hs p q ?_
  unfold e
  rw [init,h.original red]
  exact red.toLink.change_hazard sub red.idle (h.ray' red) hs (red.carries s hs)

end File.Frame
end

/-! Restore the canonical contact data after changing the member set.
At a first contact, just the frozen points may need the closed upper
components. The moving exterior labels end inside the strict components. -/
section
open Finset Filter Topology Discounted Occupation Index Game.Top

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}
open Morse
variable [∀ s i, Nonempty (A s i)]
variable {H : Finset S} {g : ℝ} {k : I}
    {U W Y : S → Set (I → ℝ)} {v : S → ℝ} {y : I → I → ℝ} {L R : Scheme I S}
variable {P : File I S} {d : I → S → I → ℝ} {a₀ : ℝ}

namespace File.Frame
variable (h : P.Frame D η c V b U α H v g)
    (red : P.plan.Reduced R G D.m η α H C g v)
    (land : G.Landscape D η c V) (tu : D.Tuple η V b U)

/-- Reconstruct the file after updating its contact data. -/
def rebuild (P : File I S) (R : Scheme I S) (α : I → ℝ) (C : Finset S)
    (d : I → S → I → ℝ) : File I S where
  plan := R.rebase (increments C α d) (outside C)
  scope i := if i ∈ R.book.members then P.scope i else C
  label i := if i ∈ R.book.members then P.label i else d i
  pt := P.pt

include h red

theorem contacts (d : I → S → I → ℝ) :
    (rebuild P R α C d).Contacts D η V b U C := by
  have hn (i : I) (hi : i ∉ R.book.members) : i ∉ P.plan.book.members :=
    fun hu => hi (red.extend hu)
  refine ⟨fun i hi t ht => h.point i (hn _ hi) t (red.subset ht),
    fun i hi t ht => h.facing i (hn _ hi) t (red.subset ht),
    fun i hi t ht => h.height i (hn _ hi) t (red.subset ht),?_⟩
  intro i hi t ht
  change R.row i = weights (V t) (P.pt i) i R.book.seed
  rw [red.row,red.seed,h.row i (hn _ hi) t (red.subset ht)]

theorem state (hu : U ≤ Y)
    (points : ∀ i ∈ R.book.members, ∀ t ∈ P.scope i, P.pt i ∈ Y t)
    (ok : ∀ i, D.Inputs η (d i))
    (ext : ∀ i, i ∉ R.book.members → Guardian.Exterior D η U C (d i))
    (car : ∀ s ∈ C, (R.rebase (increments C α d) (outside C)).Carries G C s (v s))
    (hp : 0 < a₀) (small : a₀ ≤ g)
    (gap : ∀ i, i ∉ R.book.members → ∀ t ∉ C, G.live V t (d i t) ≤ b - a₀) :
    (rebuild P R α C d).State D η Y α C v a₀ := by
  classical
  refine ⟨red.ne,red.subset.trans (red.root.symm ▸ h.root),
    h.restore red ok hp small gap,car,?_,?_,?_,?_,?_,?_,h.owner,h.above,?_,?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ R.book.members
    · simpa only [rebuild,hi,↓reduceIte] using red.subset.trans (h.sub i)
    simp [rebuild,hi]
  · intro i t ht
    by_cases hi : i ∈ R.book.members
    · exact h.unsolved i t (by simpa only [rebuild,hi,↓reduceIte] using ht)
    exact h.live t (red.subset (by simpa only [rebuild,hi,↓reduceIte] using ht))
  · intro i
    simp only [rebuild]
    split
    · exact h.inputs i
    exact ok i
  · intro i
    by_cases hi : i ∈ R.book.members
    · simpa only [rebuild,hi,↓reduceIte] using (h.toState.upper hu).ext i
    simp only [rebuild,hi,↓reduceIte]
    exact fun t ht => ⟨(ext i hi t ht).1,fun hs =>
      ⟨hu t ((ext i hi t ht).2 hs).1,((ext i hi t ht).2 hs).2⟩⟩
  · exact fun i hi => ite_eq_right hi
  · intro i hi t ht
    exact points _ hi t (by
      change i ∈ R.book.members at hi
      simpa only [rebuild,hi,↓reduceIte] using ht)
  · intro i
    by_cases hi : i ∈ R.book.members
    · simpa only [rebuild,Scheme.rebase,hi,↓reduceIte,red.sameRay] using h.ray i
    simp [rebuild,Scheme.rebase,hi]
  · intro i t
    by_cases hi : i ∈ R.book.members
    · simpa only [rebuild,Scheme.rebase,hi,↓reduceIte,red.sameHigh] using h.high i t
    simp [rebuild,Scheme.rebase,hi,increments,excess]
  · intro i hi
    change i ∈ R.book.members at hi
    simpa only [rebuild,Scheme.rebase,hi,↓reduceIte] using red.active i hi
  intro i hi
  change i ∉ R.book.members at hi
  simp [rebuild,Scheme.rebase,hi]

include tu land in
theorem recover (hb : 0 < b) (hu : U ≤ Y)
    (points : ∀ i ∈ R.book.members, ∀ t ∈ P.scope i, P.pt i ∈ Y t)
    (full : R.Covered D.m η α C) :
    ∃ Q : File I S, ∃ a₀, Q.State D η Y α C v a₀ ∧ Q.Contacts D η V b U C ∧
      Q.plan.Covered D.m η α C ∧ Q.Gaps G V b C a₀ := by
  obtain ⟨d,ok,ext,car⟩ := h.move_labels red land tu
  have ev : ∀ᶠ a : ℝ in 𝓝 0, ∀ i, i ∉ R.book.members →
      ∀ t ∉ C, G.live V t (d i t) ≤ b-a := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun hi =>
      eventually_all.mpr fun t => eventually_all.mpr fun ht => ?_
    have lt := exterior_height tu hb (ext i hi) t ht
    filter_upwards [eventually_lt_nhds (sub_pos.mpr lt)] with a ha
    linarith only [ha]
  have ok' : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a ≤ g ∧
      ∀ i, i ∉ R.book.members → ∀ t ∉ C, G.live V t (d i t) ≤ b-a :=
    (show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and
      (((show ∀ᶠ a : ℝ in 𝓝 0, a ≤ g from ge_mem_nhds h.ready.gap).and ev).filter_mono
        nhdsWithin_le_nhds)
  obtain ⟨a,ha,small,le⟩ := ok'.exists
  refine ⟨_,a,h.state red hu points ok ext car ha small le,h.contacts red d,full,?_⟩
  intro i hi t ht
  change i ∉ R.book.members at hi
  simpa only [rebuild,hi,↓reduceIte] using le i hi t ht

end File.Frame
end

end MathEconLib.GameTheory.Stochastic.Game.Nested
end
