/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Nested.Normalize

/-!
# Nested Shift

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
open Morse
variable [∀ s i, Nonempty (A s i)]
variable {H : Finset S} {g : ℝ} {k : I}
    {U W Y : S → Set (I → ℝ)} {v : S → ℝ} {y : I → I → ℝ} {L R : Scheme I S}
variable {P : File I S} {d : I → S → I → ℝ} {a₀ : ℝ}
variable {β : I → ℝ} {F : (I → ℝ) → ℝ} {z : I → I → ℝ} {M n : ℝ}
open scoped ContDiff

/-! The neighborhood comparison uses one and the same cutoff for
all admissible systems with the given account and gap. -/
section
namespace File

namespace Position
variable (h : P.Position D η c V b U w α C v g)
    (hs : s ∈ C) (hy : Sites D η V b U α C P.plan y)
include h

include hs hy in
theorem ok : (P.shift (V s) (α,y)).Ready G D.m η α C g := by
  let L := P.shift (V s) (α,y)
  have sup := h.supported hs hy
  refine ⟨h.correct,sup,h.ready.valid.weaken h.le,?_,h.ready.gap⟩
  intro i
  by_cases hi : i ∈ P.plan.book.members
  · refine ((h.ready.rates i).mono (Subset.refl _) h.le).transfer
      (ite_eq_left hi) rfl (h.keep_high i hi) ?_
    intro j _ hn
    have hj : j ∈ P.plan.book.members := by_contra fun no => hn (h.ready.sup j no i)
    simp [shift,hj]
  intro t ht x hx a hz
  have he : L.ray i = outside C := h.toState.strong i hi
  have hhi : L.high i = excess C α (P.label i) i := by
    simp only [L,shift,h.current i hi]
  change (G.response x i a).mean (L.high i) = 0 at hz
  rw [hhi] at hz
  change (∑ j, L.row i j * L.pay i (G.response x i a) j) ≤ -g * (G.response x i a).mean (L.ray i)
  rw [he,← sup.sum,Scheme.value L i _ hi]
  exact ((h.owner' hs hy i hi).estimate (h.inputs i) ht hx hz).trans
    (SharedContact.direct_gap _ (h.gaps i hi))

theorem bounded : (P.shift F (α,y)).Bounded (2 * (G.B+1)) := by
  obtain ⟨s₀,hs₀⟩ := h.ne
  intro i t
  change excess (P.scope i) α (P.label i) i t ≤ _
  unfold excess
  split
  · linarith only [G.nonneg]
  have hv := ((h.inputs i).box h.reg.land.small.1.le t i).2
  have hl := (abs_le.mp (D.box_abs h.reg.land.small.2.le (h.reg.box s₀ hs₀) i)).1
  linarith only [hv,hl]

include hs hy in
theorem local_index {t : S} (ht : t ∈ C) :
    ∀ᶠ p in 𝓝 ((α,y) : Params I),
      ∀ a W, P.Position D η c V a W w p.1 C v g → Sites D η V a W p.1 C P.plan p.2 →
        ∀ n : ℝ, ((P.shift (V s) p).Carries G C t n ↔
          (P.shift (V s) (α,y)).Carries G C t n) := by
  let L := P.shift (V s)
  let Z := {p : Params I | ∃ a W, P.Position D η c V a W w p.1 C v g ∧
    Sites D η V a W p.1 C P.plan p.2}
  have mem : (α,y) ∈ Z := ⟨b,U,h,hy⟩
  have test : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ hr : 0 < r, ∀ p ∈ Z,
      ((L p).game r hr).Tested G C t := by
    have hm : 0 ≤ 2 * (G.B+1) := by linarith only [G.nonneg]
    filter_upwards [Scheme.common_tests h.ready.valid h.ready.gap hm] with r tests hr p hp
    obtain ⟨a,W,h',hy'⟩ := hp
    have ok := h'.ok hs hy'
    exact tests hr (L p) rfl p.1 h'.le ok.toCorrect
      (ok.rates.high ok.toCorrect ok.sup h'.bounded) t ht
  have near := Scheme.nearby (β := Prod.fst) (D := D) (η := η)
    (P.shift_family (h.reg.land.potential.smooth s)) ht Z mem
    (fun p hp => by obtain ⟨_,_,h',_⟩ := hp; exact h'.correct) test
  exact near.mono fun _ he a W ha hp => he ⟨a,W,ha,hp⟩

end Position
end File
end

/-! A site can be chosen independently at each level. -/
section
namespace File

/-- Witness that the current contact points suffice for the index bounds. -/
def Credit (P : File I S) (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ)
    (b : ℝ) (U : S → Set (I → ℝ)) (α : I → ℝ) (C : Finset S) (v : S → ℝ) :=
  ∃ y, Sites D η V b U α C P.plan y ∧
    ∀ s ∈ C, ∀ t ∈ C, (P.shift (V s) (α,y)).Carries G C t (v t)

theorem Present.sites (h : P.Present D η V b U α C v g) :
    Sites D η V b U α C P.plan
      (fun i => if i ∈ P.plan.book.members then 0 else P.pt i) := by
  refine ⟨?_,?_,?_,?_,?_,fun i hi => ite_eq_left hi⟩
  · intro i hi
    simp only [hi,↓reduceIte]
    exact h.point i hi
  · intro i hi
    simp only [hi,↓reduceIte]
    exact h.facing i hi
  · intro i hi
    simp only [hi,↓reduceIte]
    exact h.height i hi
  · intro i hi
    simp only [hi,↓reduceIte,h.owner]
  intro k hk i hi t ht
  simp only [hk,↓reduceIte,← h.row k hk t ht,h.ready.sup i hi k]

theorem Present.credit (h : P.Present D η V b U α C v g) :
    P.Credit D η V b U α C v := by
  refine ⟨_,h.sites,?_⟩
  intro s hs t ht
  have he (i : I) : excess (P.scope i) α (P.label i) i = P.plan.high i := by
    funext j
    rw [h.high]; rfl
  have hl : (fun i => if i ∈ P.plan.book.members then P.plan.low i else P.plan.high i) =
      P.plan.low := by
    funext i
    by_cases hi : i ∈ P.plan.book.members <;> simp [hi,h.free]
  let y (i : I) := if i ∈ P.plan.book.members then 0 else P.pt i
  have hr : (fun i => if i ∈ P.plan.book.members then P.plan.row i
      else weights (V s) (y i) i P.plan.book.seed) = P.plan.row := by
    funext i
    by_cases hi : i ∈ P.plan.book.members
    · simp [hi]
    simp [hi,y,← h.row i hi s hs]
  have eq : P.shift (V s) (α,y) = P.plan := by
    simp only [shift,he,hl,hr]
  change (P.shift (V s) (α,y)).Carries G C t (v t)
  rw [eq]
  exact h.carry t ht

namespace Position
variable (h : P.Position D η c V b U w α C v g)
    (cred : P.Credit D η V b U α C v) (hy : Sites D η V b U α C P.plan y)
include h cred

include hy in
theorem any_site (s : S) (hs : s ∈ C) (t : S) (ht : t ∈ C) :
    (P.shift (V s) (α,y)).Carries G C t (v t) := by
  obtain ⟨z,hz,hc⟩ := cred
  exact Scheme.same_rows (h.ok hs hz) (h.ok hs hy) rfl rfl rfl rfl ht (hc s hs t ht)

theorem realize : ∃ Q : File I S, Q.Present D η V b U α C v g ∧
    Q.plan.book = P.plan.book := by
  obtain ⟨s,hs⟩ := h.ne
  obtain ⟨y,hy,car⟩ := cred
  let Q : File I S := ⟨P.shift (V s) (α,y),P.scope,P.label,
    fun i => if i ∈ P.plan.book.members then P.pt i else y i⟩
  have eq (i : I) (hi : i ∉ P.plan.book.members) : Q.pt i = y i := ite_eq_right hi
  have st : Q.State D η U α C v g := by
    refine ⟨h.ne,h.root,h.ok hs hy,car s hs,h.sub,h.unsolved,h.inputs,h.ext,h.current,
      ?_,?_,?_,h.ray,fun _ _ => rfl,h.keep_low,?_⟩
    · intro i hi t ht
      change i ∈ P.plan.book.members at hi
      simpa only [Q,hi,↓reduceIte] using h.frozen i hi t ht
    · intro i
      by_cases hi : i ∈ P.plan.book.members
      · simp only [Q,hi,↓reduceIte,h.owner,h.fixed i hi]
      rw [eq i hi,hy.owner i hi]
    · intro i
      by_cases hi : i ∈ P.plan.book.members
      · simpa only [Q,hi,↓reduceIte] using h.le.trans (h.above i)
      rw [eq i hi]
      exact (h.minima s hs).lower _ (hy.point i hi s hs)
    intro i hi
    exact ite_eq_right hi
  refine ⟨Q,⟨st,?_,h.reg.unsolved,h.minima,h.common,h.comm⟩,rfl⟩
  constructor
  · intro i hi
    rw [eq i hi]
    exact hy.point i hi
  · intro i hi
    rw [eq i hi]
    exact hy.facing i hi
  · intro i hi t ht
    rw [eq i hi]
    exact hy.height i hi t ht
  intro i hi t ht
  rw [eq i hi]
  exact (h.owner' hs hy i hi).row t ht

end Position
end File
end

/-! Compactness is needed only for a finite collection of contact points.
The limiting points need not agree with an earlier selection. -/
section
namespace File

variable {T : Type*} {f : Filter T} [NeBot f] {r : T → ℝ} {β' : T → I → ℝ}
    {X : T → S → Set (I → ℝ)}

theorem Position.matching (h : P.Position D η c V b U w α C v g)
    (app : ∀ t ∈ C, Approaches (fun n => X n t) f (U t))
    (hr : Tendsto r f (𝓝 b))
    (tu : ∀ᶠ n in f, D.Tuple η V (r n) (X n))
    (pos : ∀ᶠ n in f, P.Position D η c V (r n) (X n) w (β' n) C v g)
    (cov : ∀ᶠ n in f, P.plan.Covered D.m η (β' n) C) :
    ∃ᶠ n in f, P.Credit D η V (r n) (X n) (β' n) C v ↔ P.Credit D η V b U α C v := by
  obtain ⟨s₀,hs₀⟩ := h.ne
  have hm := pos.mono fun _ p => p.minima
  have tend := (app s₀ hs₀).minima (h.minima s₀ hs₀) (hm.mono fun _ p => p s₀ hs₀)
  choose! Y hY using fun n (ht : D.Tuple η V (r n) (X n))
    (hp : P.Position D η c V (r n) (X n) w (β' n) C v g)
    (hc : P.plan.Covered D.m η (β' n) C) =>
      sites_exists h.reg.land ht h.ne h.reg.unsolved hp.minima hp.common hc h.ready.sup
  have he : ∀ᶠ n in f, Sites D η V (r n) (X n) (β' n) C P.plan (Y n) := by
    filter_upwards [tu,pos,cov] with n ht hp hc
    exact hY n ht hp hc
  obtain ⟨l,hl,ne,z,tz,hz⟩ := sites_limit h.reg.land h.ne h.reg.unsolved h.minima h.common
    h.ready.sup app hr tu hm (pos.mono fun _ p => p.common) he cov
  have ht := (tend.mono_left hl).prodMk_nhds tz
  have near : ∀ᶠ n in l, ∀ s ∈ C, ∀ t ∈ C, (P.shift (V s) (β' n,Y n)).Carries G C t (v t) ↔
      (P.shift (V s) (α,z)).Carries G C t (v t) := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun hs =>
      eventually_all.mpr fun t => eventually_all.mpr fun htc => ?_
    filter_upwards [ht.eventually (h.local_index hs hz htc),pos.filter_mono hl,he.filter_mono hl]
      with n heq hp hy
    exact heq _ _ hp hy _
  refine Frequently.filter_mono (f := l) (Eventually.frequently ?_) hl
  filter_upwards [pos.filter_mono hl,he.filter_mono hl,near] with n hp hy hnear
  exact ⟨fun hc => ⟨z,hz,fun s hs t ht => (hnear s hs t ht).mp (hp.any_site hc hy s hs t ht)⟩,
    fun hc => ⟨Y n,hy,fun s hs t ht => (hnear s hs t ht).mpr (h.any_site hc hz s hs t ht)⟩⟩

/-- Conditions preserved while moving to a higher level. -/
structure Travel (P : File I S) (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ)
    (b : ℝ) (U : S → Set (I → ℝ)) (w α : I → ℝ) (C : Finset S)
    (v : S → ℝ) (g : ℝ) : Prop extends P.Position D η c V b U w α C v g where
  full : P.plan.Covered D.m η α C
  credit : P.Credit D η V b U α C v

theorem Travel.real (h : P.Travel D η c V b U w α C v g) :
    ∃ Q : File I S, Q.Present D η V b U α C v g ∧ Q.plan.Covered D.m η α C := by
  obtain ⟨Q,hQ,eq⟩ := h.toPosition.realize h.credit
  exact ⟨Q,hQ,by unfold Scheme.Covered; rw [eq]; exact h.full⟩

end File
end

/-! Continuation immediately to the right of either a regular
component or a closed component following the last activation. -/
section
namespace File

namespace Travel
variable (h : P.Travel D η c V b U w α C v g)
    (strong : G.StrongComm D.m α η C)
    (part : ∀ t ∈ C, closure (U t) ∈ parts (through (V t) (D.lo η t) (G.high t) b))
include h part

omit h [∀ s i, Nonempty (A s i)] in
theorem hit (hu : U ≤ W) (hs : s ∈ C) : (closure (U s) ∩ W s).Nonempty := by
  obtain ⟨z,hz⟩ := part_nonempty (part s hs)
  obtain ⟨x,_,hx⟩ := mem_closure_iff_nhds.mp hz Set.univ univ_mem
  exact ⟨x,subset_closure hx,hu s hx⟩

include strong
theorem ahead :
    ∀ᶠ r in 𝓝[>] b, ∀ W, D.Tuple η V r W → U ≤ W →
      ∃ β, P.Position D η c V r W w β C v g ∧ P.plan.Covered D.m η β C := by
  obtain ⟨s₀,hs₀⟩ := h.ne
  let L := closure (U s₀)
  have top (s : S) (hs : s ∈ C) : L ∈ parts (through (V s) (D.lo η s) (G.high s) b) := by
    unfold L
    rw [h.common s₀ hs₀ s hs]
    exact part s hs
  have act (i : I) (hi : i ∈ P.plan.book.members) (s : S) (hs : s ∈ C) :
      α i = D.lo η s i := (h.toPosition.fixed i hi).symm.trans (h.toState.tight i hi s hs)
  have floor : Regular.Floors D η C α := by
    intro s hs i he t ht
    by_cases hi : i ∈ P.plan.book.members
    · exact act i hi t ht
    unfold Data.lo at he
    linarith only [he,h.full i hi s hs]
  have mn : Minima L α := (h.minima s₀ hs₀).closure_eq
  have same := h.reg.upper_common top mn floor
  have floors : ∀ᶠ r in 𝓝[>] b, ∀ s ∈ C, ∀ X ∈ parts (below (V s) (D.lo η s) (G.high s) r),
      (L ∩ X).Nonempty → ∀ β, Minima X β → ∀ i, β i = D.lo η s i ↔ α i = D.lo η s i :=
    eventually_all.mpr fun s => eventually_all.mpr fun hs =>
      h.reg.land.upper_floors (top s hs) mn
  have near := h.reg.land.upper_near (top s₀ hs₀) mn
    (Q := {β | G.StrongComm D.m β η C}) strong.near
  filter_upwards [self_mem_nhdsWithin,same,floors,near] with r hr hs hf hn W tu sub
  have strict (s : S) (hs : s ∈ C) := (tu s).2 (h.reg.unsolved s hs)
  have meets (s : S) (hs : s ∈ C) : (L ∩ W s).Nonempty := by
    unfold L
    rw [h.common s₀ hs₀ s hs]
    exact hit part sub hs
  have eq (s : S) (hsc : s ∈ C) (t : S) (ht : t ∈ C) : W s = W t :=
    hs s hsc t ht _ (strict s hsc) _ (strict t ht) (meets s hsc) (meets t ht)
  obtain ⟨β,hβ⟩ := part_minima (strict s₀ hs₀)
  have hm (s : S) (hs : s ∈ C) : Minima (W s) β := by rwa [eq s hs s₀ hs₀]
  have comm : G.StrongComm D.m β η C := hn _ (strict s₀ hs₀) (meets s₀ hs₀) β hβ
  have box (s : S) (hs : s ∈ C) : β ∈ D.box η s := by
    rw [Data.box_eq]
    exact (hm s hs).bounds ((part_subset (strict s hs)).trans Set.inter_subset_left)
  have reg := comm.weak.region h.reg.land h.reg.unsolved box
  have le := hβ.le (h.minima s₀ hs₀) (sub s₀)
  refine ⟨β,⟨h.toState.upper sub,le.trans h.le,reg,comm.weak,hm,eq,?_⟩,?_⟩
  · intro i hi t ht
    exact (h.gaps i hi t ht).trans (sub_le_sub (le_of_lt hr) le_rfl)
  intro i hi s hsc
  have lt : D.lo η s i < β i := by
    refine lt_of_le_of_ne (box s hsc i).1 ?_
    intro he
    have old := (hf s hsc _ (strict s hsc) (meets s hsc) β (hm s hsc) i).mp he.symm
    unfold Data.lo at old
    linarith only [old,h.full i hi s hsc]
  unfold Data.lo at lt
  linarith only [lt]

theorem forward :
    ∀ᶠ r in 𝓝[>] b, ∀ W, D.Tuple η V r W → U ≤ W →
      ∃ β, P.Travel D η c V r W w β C v g := by
  by_contra hn
  obtain ⟨r,hr,bad⟩ := frequently_iff_seq_forall.mp
    ((not_eventually.mp hn).and_eventually (h.ahead strong part))
  have ex (n : ℕ) : ∃ W β, D.Tuple η V (r n) W ∧ U ≤ W ∧
      P.Position D η c V (r n) W w β C v g ∧ P.plan.Covered D.m η β C ∧
        ¬ P.Credit D η V (r n) W β C v := by
    obtain ⟨no,ok⟩ := bad n
    push Not at no
    obtain ⟨W,tu,hu,hno⟩ := no
    obtain ⟨β,p,hc⟩ := ok W tu hu
    exact ⟨W,β,tu,hu,p,hc,fun cred => hno β ⟨p,hc,cred⟩⟩
  choose X β tu hu pos cov no using ex
  have app (t : S) (ht : t ∈ C) : Approaches (fun n => X n t) atTop (U t) := by
    have smooth := h.reg.land.potential.smooth
    have ha : Approaches (fun n => X n t) atTop (closure (U t)) :=
      approaches_above (smooth t).continuous (part t ht)
        (h.reg.land.generic.finite_through smooth t b) hr (Eventually.of_forall fun n =>
          ⟨(tu n t).2 (h.reg.unsolved t ht),hit part (hu n) ht⟩)
    exact ⟨fun T ho hu => ha.outer T ho (by rwa [closure_closure]),
      fun y hy => ha.inner y (subset_closure hy)⟩
  obtain ⟨n,iff⟩ := (h.toPosition.matching app (hr.mono_right nhdsWithin_le_nhds)
    (Eventually.of_forall tu) (Eventually.of_forall pos) (Eventually.of_forall cov)).exists
  exact no n (iff.mpr h.credit)

end Travel
end File
end

/-! A fixed account and exterior witnesses pass to the upper endpoint.
At a critical endpoint only strictness on the open component survives. -/
section
namespace File
variable {a₁ r l : ℝ} (R₀ : Regular D η c V a₁ b U W)

include R₀ in
theorem travel_limit (ne : C.Nonempty) (live : ∀ t ∈ C, ¬ G.Statewise t)
    (hl : l ∈ Set.Ico a₁ b) (hr : r ∈ Set.Ioc l b)
    (hm : R₀.Common C r α)
    (prior : ∀ t ∈ Set.Ico l r, ∃ β, R₀.Common C t β ∧
      P.Travel D η c V t (R₀.levels t) w β C v g) :
    P.Position D η c V r (R₀.levels r) w α C v g ∧
    P.Credit D η V r (R₀.levels r) α C v ∧
    (∀ i, i ∉ P.plan.book.members → ∀ t ∈ C, ∀ z ∈ R₀.levels r t, α i < z i) ∧
    (r ∉ heights V (D.lo η) G.high → P.plan.Covered D.m η α C) := by
  obtain ⟨s₀,hs₀⟩ := ne
  obtain ⟨β,hm₀,h₀⟩ := prior l ⟨le_rfl,hr.1⟩
  have seg := R₀.segment hl.1 hr.2 hr.1
  have start := hl.1.trans_lt hr.1
  have ev : ∀ᶠ t in 𝓝[<] r, D.Tuple η V t (R₀.levels t) ∧
      P.Travel D η c V t (R₀.levels t) w (R₀.coord s₀ t) C v g := by
    filter_upwards [Ioo_mem_nhdsLT hr.1] with t ht
    have low := hl.1.trans ht.1.le
    obtain ⟨γ,hγ,trav⟩ := prior t ⟨ht.1.le,ht.2⟩
    rw [R₀.coord_eq (live s₀ hs₀) low (hγ s₀ hs₀).1]
    exact ⟨R₀.tuple low,trav⟩
  have comm := weakComm_limit (R₀.tendsto_minima_left (live s₀ hs₀) start (hm s₀ hs₀).1)
    (ev.mono fun _ h => h.2.comm)
  have region := comm.region R₀.land live (fun t ht => by
    rw [Data.box_eq]
    exact (hm t ht).1.bounds ((part_subset ((seg.upper t).2 (live t ht))).trans
      Set.inter_subset_left))
  have pos : P.Position D η c V r (R₀.levels r) w α C v g := by
    refine ⟨h₀.toState.upper seg.sub,((hm s₀ hs₀).1.le (hm₀ s₀ hs₀).1 (seg.sub s₀)).trans h₀.le,
      region,comm,fun t ht => (hm t ht).1,fun t ht => (hm t ht).2,?_⟩
    exact fun i hi t ht => (h₀.gaps i hi t ht).trans (sub_le_sub hr.1.le le_rfl)
  have near := pos.matching (fun t ht => R₀.approach_left (live t ht) start)
    (r := id) (β' := R₀.coord s₀) (X := R₀.levels)
    (tendsto_id.mono_right nhdsWithin_le_nhds) (ev.mono fun _ h => h.1)
    (ev.mono fun _ h => h.2.toPosition) (ev.mono fun _ h => h.2.full)
  obtain ⟨t,iff,_,p⟩ := (near.and_eventually ev).exists
  have strict (i : I) (hi : i ∉ P.plan.book.members) (s : S) (hs : s ∈ C) :
      D.lo η s i < β i := by
    unfold Data.lo
    linarith only [h₀.full i hi s hs]
  refine ⟨pos,iff.mp p.credit,fun i hi s hs =>
    seg.strict_top (live s hs) (hm₀ s hs).1 (hm s hs).1 (strict i hi s hs),?_⟩
  intro hn i hi s hs
  have gap (t) (ht : t ∈ Set.Icc l r) : t ∉ heights V (D.lo η) G.high := by
    rcases ht.2.eq_or_lt with he | ht'
    · exact he.symm ▸ hn
    exact seg.gap t ⟨ht.1,ht'⟩
  have hf := R₀.land.generic.minima_floor_iff R₀.land.potential.smooth
    hr.1 gap ((seg.lower s).2 (live s hs)) ((seg.upper s).2 (live s hs))
      (seg.sub s) (hm₀ s hs).1 (hm s hs).1 i
  have hn' : α i ≠ D.lo η s i := fun e => (strict i hi s hs).ne' (hf.mpr e)
  have lt : D.lo η s i < α i := lt_of_le_of_ne (region.box s hs i).1 hn'.symm
  unfold Data.lo at lt
  linarith only [lt]

end File
end

/-! Regular ascent, with restarts only after a strict fall in the
number of states. The index allocation stays fixed on a regular interval. -/
section
namespace File
variable {a₁ r l : ℝ} (R₀ : Regular D η c V a₁ b U W)

theorem Present.travel (p : P.Present D η V b U α C v g)
    (land : G.Landscape D η c V) (tu : D.Tuple η V b U) (hb : 0 < b)
    (hc : P.plan.Covered D.m η α C) :
    ∃ d, P.Travel D η c V b U α α C v d := by
  obtain ⟨d,hd,le,gap⟩ := p.toState.gaps tu hb
  exact ⟨d,⟨p.toState.relax hd le,le_rfl,p.region land tu,p.comm,p.minima,p.common,gap⟩,hc,p.credit⟩

/-- Data retained while following a regular interval. -/
abbrev Memory (I S : Type) := File I S × (I → ℝ) × ℝ

/-- The stored witness remains valid along the chosen interval. -/
def along (m : Memory I S) (K : Finset S) (t : ℝ) (β : I → ℝ) :=
  m.1.Travel D η c V t (R₀.levels t) m.2.1 β K R₀.lower.N m.2.2

include R₀
theorem advance (ne : C.Nonempty) (hr : r ∈ Set.Ico a₁ b)
    (m : Memory I S) (h : along R₀ m C r α) :
    R₀.Progress (along R₀) m C r α := by
  change m.1.Travel D η c V r (R₀.levels r) m.2.1 α C R₀.lower.N m.2.2 at h
  by_cases strong : G.StrongComm D.m α η C
  · refine .inl ⟨h.reg,?_⟩
    have up := h.forward strong (fun s hs => R₀.closure_part hr (h.reg.unsolved s hs))
    filter_upwards [self_mem_nhdsWithin,up] with t ht hu β hm
    obtain ⟨γ,hγ⟩ := hu (R₀.levels t) (R₀.tuple (hr.1.trans (le_of_lt ht)))
      (R₀.mono hr.1 (le_of_lt ht))
    obtain ⟨s,hs⟩ := ne
    rw [(hm s hs).1.unique (hγ.minima s hs)]
    exact hγ
  obtain ⟨Q,p,hc⟩ := h.real
  have pos := R₀.pos.trans_le hr.1
  obtain ⟨d,frm⟩ := p.frame R₀.land (R₀.tuple hr.1) pos
  obtain ⟨B,hB,com,R,e,hR,cov⟩ := frm.neutral R₀.land (R₀.tuple hr.1) pos hc
  obtain ⟨f,hf⟩ := hR.travel R₀.land (R₀.tuple hr.1) pos cov
  refine .inr ⟨B,⟨hB,?_⟩,hR.ne,(R,α,f),hf⟩
  intro sub
  exact strong ((Finset.Subset.antisymm hB sub) ▸ com)

theorem endpoint (ne : C.Nonempty) (live : ∀ t ∈ C, ¬ G.Statewise t)
    (hl : l ∈ Set.Ico a₁ b) (hr : r ∈ Set.Ioc l b) (m : Memory I S)
    (hm : R₀.Common C r α)
    (prior : ∀ t ∈ Set.Ico l r, ∃ β, R₀.Common C t β ∧ along R₀ m C t β) :
    (r < b → along R₀ m C r α) ∧
    (r = b → D.Boundary η V (Reg D η V) (Arr D η V) b W C) := by
  obtain ⟨pos,cred,strict,full⟩ := travel_limit R₀ (P := m.1) (w := m.2.1) (g := m.2.2)
    (v := R₀.lower.N) ne live hl hr hm prior
  constructor
  · exact fun lt => ⟨pos,full (R₀.gap _ ⟨hl.1.trans hr.1.le,lt⟩),cred⟩
  intro he
  subst r
  obtain ⟨Q,hQ,eq⟩ := pos.realize cred
  rw [R₀.right] at hQ strict
  have p := hQ.number (n := R₀.upper.N) (fun s hs => R₀.indices (live s hs))
  by_cases ev : b ∈ heights V (D.lo η) G.high
  · rw [Data.Boundary,ite_eq_left ev]
    exact ⟨R₀.upper,Q,α,m.2.2,p,by rw [eq]; exact strict⟩
  rw [Data.Boundary,ite_eq_right ev]
  exact ⟨R₀.upper,Q,α,m.2.2,p,by unfold Scheme.Covered; rw [eq]; exact full ev⟩

theorem ascent (K : Finset S) (obs : Reg D η V a₁ U K) :
    ∃ B, D.Boundary η V (Reg D η V) (Arr D η V) b W B := by
  obtain ⟨_,P,α,g,p,full⟩ := obs
  obtain ⟨d,tr⟩ := p.travel R₀.land R₀.lower R₀.pos full
  have init : along R₀ (P,α,d) K a₁ α := by
    unfold along
    rw [R₀.left]
    exact tr
  have comm : R₀.Common K a₁ α := by
    intro s hs
    simp only [R₀.left]
    exact ⟨p.minima s hs,p.common s hs⟩
  obtain ⟨B,_,_,_,_,_,arr⟩ := R₀.ascent_with_cuts
    (T := fun _ C _ => D.Boundary η V (Reg D η V) (Arr D η V) b W C)
    p.ne p.live comm (p.toState.floors full) init
    (fun _ _ ne _ hr m _ _ _ hy => advance R₀ ne hr m hy)
    (fun _ sub ne _ hl _ hr m _ hm prior =>
      endpoint R₀ ne (fun s hs => p.live s (sub hs)) hl hr m hm prior)
  exact ⟨B,arr⟩

end File
end

end MathEconLib.GameTheory.Stochastic.Game.Nested
end
