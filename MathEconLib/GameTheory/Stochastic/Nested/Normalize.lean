/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Nested.Birth

/-!
# Nested Normalize

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Nested

/-! Two uses of the same reconstruction. A regular level does not
change the frozen set. At a critical level, points frozen there
belong to the selected closed component. -/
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

theorem State.number (h : P.State D η U α H v g) {n : S → ℝ}
    (eq : ∀ t ∈ H, v t = n t) : P.State D η U α H n g :=
  { h with carry := fun t ht => by rw [← eq _ ht]; exact h.carry t ht }

theorem Present.number (h : P.Present D η V b U α H v g) {n : S → ℝ}
    (eq : ∀ t ∈ H, v t = n t) : P.Present D η V b U α H n g :=
  { h with carry := fun t ht => by rw [← eq _ ht]; exact h.carry t ht }

theorem State.floors (h : P.State D η U α H v g) (full : P.plan.Covered D.m η α H) :
    Regular.Floors D η H α := by
  intro s hs i he t ht
  by_cases hi : i ∈ P.plan.book.members
  · exact h.tight i hi t ht
  unfold Data.lo at he
  linarith only [he,full i hi s hs]

namespace Frame
variable (h : P.Frame D η c V b U α H v g)
    (land : G.Landscape D η c V) (tu : D.Tuple η V b U)
include h land tu

theorem neutral (hb : 0 < b) (full : P.plan.Covered D.m η α H) :
    ∃ B ⊆ H, G.StrongComm D.m α η B ∧ ∃ Q : File I S, ∃ a,
      Q.Present D η V b U α B v a ∧ Q.plan.Covered D.m η α B := by
  obtain ⟨B,hB,red,hc,comm⟩ :=
    (h.ready.reduction h.ne h.low h.free h.carry).bottom land.small.1 full
  obtain ⟨Q,a,st,cont,cov,_⟩ := h.recover red land tu hb le_rfl h.frozen hc
  exact ⟨B,hB,comm,Q,a,⟨st,cont,fun t ht => h.live t (hB ht),fun t ht => h.minima t (hB ht),
    fun s hs t ht => h.common s (hB hs) t (hB ht),comm.weak⟩,cov⟩

theorem normalize (hb : 0 < b) (hu : U ≤ Y) (eq : ∀ t ∈ H, Y t = closure (U t)) :
    ∃ B ⊆ H, G.StrongComm D.m α η B ∧ ∃ Q : File I S, ∃ a,
      Q.Present D η V b Y α B v a ∧ Q.plan.Covered D.m η α B ∧ Q.Gaps G V b B a := by
  obtain ⟨K,R,red,full⟩ :=
    (h.ready.reduction h.ne h.low h.free h.carry).complete h.toState.bound
  obtain ⟨B,_,final,hc,comm⟩ := red.bottom land.small.1 full
  have pts (i : I) (_ : i ∈ R.book.members) (t : S) (ht : t ∈ P.scope i) : P.pt i ∈ Y t := by
    by_cases hi : i ∈ P.plan.book.members
    · exact hu t (h.frozen i hi t ht)
    rw [h.current i hi] at ht
    rw [eq t ht]
    exact h.in_closure i t ht
  obtain ⟨Q,a,st,cont,cov,gap⟩ := h.recover final land tu hb hu pts hc
  have sub := final.subset
  have cont' : Q.Contacts D η V b Y B :=
    { cont with point := fun i hi t ht => closure_mono (hu t) (cont.point i hi t ht) }
  refine ⟨B,sub,comm,Q,a,⟨st,cont',fun t ht => h.live t (sub ht),?_,?_,comm.weak⟩,cov,gap⟩
  · intro t ht
    rw [eq t (sub ht)]
    exact (h.minima t (sub ht)).closure_eq
  intro s hs t ht
  rw [eq s (sub hs),eq t (sub ht),h.common s (sub hs) t (sub ht)]

end Frame
end File
end

/-! Any two permitted owner rows at the same minimum give the same
index. The loss estimate is linear in the row, while its hypothesis
only uses the high increment. -/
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
variable {β : I → ℝ} {F : (I → ℝ) → ℝ} {z : I → I → ℝ} {M n : ℝ}

namespace Scheme

/-- Interpolate between two schemes. -/
def blend (L R : Scheme I S) (eq : L.book = R.book) (t : Set.Icc (0 : ℝ) 1) : Scheme I S :=
  { L with
    row := fun k i => interp t.val (L.row k i) (R.row k i)
    row_nonneg := fun k i => le_interp t.property (L.row_nonneg k i) (R.row_nonneg k i)
    diagonal := fun i => by rw [L.diagonal,R.diagonal,eq,interp_self] }

omit [Fintype I] [DecidableEq I] [Fintype S] [∀ s i, Nonempty (A s i)] in
theorem blend_family (eq : L.book = R.book) : Family (blend L R eq) := by
  refine ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ => by simp only [blend]; exact continuous_const,
    fun _ _ => by simp only [blend]; exact continuous_const,
    fun _ _ => by simp only [blend]; exact continuous_const,
    fun _ _ => by simp only [blend]; exact continuous_const,?_⟩
  intro k i
  simp only [blend,interp]
  fun_prop

theorem same_rows (h : L.Ready G D.m η α C g) (h' : R.Ready G D.m η α C g)
    (eq : L.book = R.book) (lo : L.low = R.low) (hi : L.high = R.high) (ray : L.ray = R.ray)
    (hs : s ∈ C) (hc : L.Carries G C s n) : R.Carries G C s n := by
  let _ : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have sup (t : Set.Icc (0 : ℝ) 1) : (blend L R eq t).Supported := by
    intro i hn k
    change i ∉ L.book.members at hn
    simp only [blend,h.sup i hn k,h'.sup i (eq ▸ hn) k,interp_self]
  have rates (t : Set.Icc (0 : ℝ) 1) : (blend L R eq t).Rates G D.m η α C g := by
    intro k s hs x hx d hz
    let p := G.response x k d
    have hz' : p.mean (R.high k) = 0 := by rw [← hi]; exact hz
    have hr := h'.rates k s hs x hx d hz'
    have hp : L.pay k p = R.pay k p := by
      funext i
      unfold pay changed
      rw [lo,hi]
    change (∑ i, R.row k i * R.pay k p i) ≤ -g * p.mean (R.ray k) at hr
    rw [← ray,← hp] at hr
    refine le_trans ?_ (interp_le t.property (h.rates k s hs x hx d hz) hr)
    change (∑ i, interp t.val (L.row k i) (R.row k i) * L.pay k p i) ≤ _
    simp only [interp,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    exact le_rfl
  have zero : blend L R eq 0 = L := by
    simp only [blend,Set.Icc.coe_zero,interp_zero]
  have one : blend L R eq 1 = R := by
    simp only [blend,Set.Icc.coe_one,interp_one]
    congr
  rw [← one]
  obtain ⟨M,hM,bd⟩ := L.bounded
  have ok (t : Set.Icc (0 : ℝ) 1) : (blend L R eq t).Correct D.m η α C :=
    ⟨h.tight,h.vanish,h.ray,h.floor,h.limits⟩
  refine move (F := blend L R eq) (β := fun _ => α) (blend_family eq)
    ok hs ?_ 0 1 (by rwa [zero])
  filter_upwards [common_tests h.valid h.gap hM] with r tests hr t
  exact tests hr (blend L R eq t) rfl _ le_rfl (ok t) ((rates t).high (ok t) (sup t) bd) s hs

end Scheme
end

/-! Regular obstructions require every newly active floor to have
already been processed. At an incoming limit, a free coordinate may
attain its floor on the closure while remaining strict on the component. -/
section
open Filter Topology Morse

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {η c : ℝ} {D : G.Data} {V : S → (I → ℝ) → ℝ}

/-- Regular obstruction coming from a nested scheme. -/
def Reg (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) (b : ℝ)
    (U : S → Set (I → ℝ)) (C : Finset S) : Prop :=
  ∃ tu : D.Tuple η V b U, ∃ P : File I S, ∃ α g, P.Present D η V b U α C tu.N g ∧
    P.plan.Covered D.m η α C

/-- Arrival obstruction coming from a nested scheme. -/
def Arr (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) (b : ℝ)
    (U : S → Set (I → ℝ)) (C : Finset S) : Prop :=
  ∃ tu : D.Tuple η V b U, ∃ P : File I S, ∃ α g, P.Present D η V b U α C tu.N g ∧
    ∀ i, i ∉ P.plan.book.members → ∀ t ∈ C, ∀ z ∈ U t, α i < z i

/-- The two propagation lemmas suffice for the complete descent interface.
In the single-incoming case the limiting file is first normalized on
the closed tuple, where its newly frozen sites are available as labels. -/
theorem sources_of (land : G.Landscape D η c V)
    (asc : ∀ {a b U W}, Regular D η c V a b U W → ∀ K, Reg D η V a U K →
      ∃ B, D.Boundary η V (Reg D η V) (Arr D η V) b W B)
    (persist : ∀ {a U α C v g} {P : File I S},
      P.Present D η V a U α C v g → P.plan.Covered D.m η α C →
      P.Gaps G V a C g → G.StrongComm D.m α η C →
      (∀ t ∈ C, U t ∈ parts (through (V t) (D.lo η t) (G.high t) a)) →
      (∀ᶠ r in 𝓝[>] a, ∀ W, ∀ tu : D.Tuple η V r W, U ≤ W →
        (∀ s, ¬ G.Statewise s → v s = tu.N s) → Reg D η V r W C)) :
    Sources D η c V (Reg D η V) (Arr D η V) := by
  refine ⟨land,?_,asc,?_,?_,?_,?_,?_⟩
  · intro b W _ _ tu box num K ob
    obtain ⟨_,P,α,g,p,full⟩ := ob
    exact p.top full (fun s hs => box s (p.live s hs)) (fun s hs => num s (p.live s hs))
  · intro a U n E _ app w H u W C F birth _
    obtain ⟨r,⟨⟨Y,tu,sub,_,eq,avoid⟩,upper⟩,hr⟩ :=
      ((app.and birth.upper).and (show ∀ᶠ r in 𝓝[>] a, a < r from self_mem_nhdsWithin)).exists
    obtain ⟨α,P,g,state,cont,cov,hm,same,shared⟩ := upper Y tu sub
    have pos := E.height.trans hr
    obtain ⟨d,hd,le,gap⟩ := state.gaps tu pos
    have frame : P.Frame D η c V r Y α C n d :=
      ⟨state.relax hd le,cont,fun t ht => birth.1.unsolved t (birth.1.sub ht),hm,same,shared,gap⟩
    obtain ⟨B,_,_,Q,δ,p,hf⟩ := frame.neutral land tu pos cov
    exact avoid B ⟨tu,Q,α,δ,p.number (fun s hs => eq s (p.live s hs)),hf⟩
  · intro a U n E _ app w H u W F one Y h _ K ob
    obtain ⟨tu,P,α,g,p,strict⟩ := ob
    have floors (s : S) (hs : s ∈ K) (i : I) (hit : ∃ z ∈ Y s, z i = D.lo η s i)
        (t : S) (ht : t ∈ K) : α i = D.lo η t i := by
      by_cases hi : i ∈ P.plan.book.members
      · exact p.toState.tight i hi t ht
      obtain ⟨z,hz,he⟩ := hit
      have low := ((p.minima s hs).bounds
        ((part_subset ((tu s).2 (p.live s hs))).trans Set.inter_subset_left)).1 i
      exact ((strict i hi s hs z hz).not_ge (he.trans_le low)).elim
    rcases h.pending_dichotomy F one (p.region land tu) p.minima p.common floors with sub | dis
    · exact sub
    have eq (s : S) (hs : s ∈ K) : U s = closure (Y s) := by
      have hn := Finset.disjoint_left.mp dis hs
      rw [one s hn,h.fixed s hn]
    obtain ⟨d,frame⟩ := p.frame land tu E.height
    obtain ⟨B,sub,com,Q,δ,q,cov,gap⟩ := frame.normalize land tu E.height h.subset eq
    have numbers (s : S) (hs : s ∈ B) : tu.N s = n s :=
      tu.single land E.height (q.live s hs) h.subset (eq s (sub hs))
        (fun v hv => E.value v hv s (q.live s hs))
    have above := persist (q.number numbers) cov gap com
      (fun t ht => (E.upper t).2 (q.live t ht))
    obtain ⟨r,⟨Z,tz,su,_,hz,avoid⟩,keep⟩ := (app.and above).exists
    exact (avoid B (keep Z tz su hz)).elim
  · rintro a Y C ⟨_,_,_,_,p,_⟩
    exact p.ne
  · rintro a Y C ⟨_,_,_,_,p,_⟩
    exact p.common
  rintro a U n w H u W F Y C h _ _ ⟨tu,_,_,_,p,_⟩
  exact p.toState.hasIncoming tu (fun _ _ => rfl) p.minima p.comm
end

/-! Move the minima, retaining the account, all exterior labels and
the sites of all activated players. -/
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
variable {β : I → ℝ} {F : (I → ℝ) → ℝ} {z : I → I → ℝ} {M n : ℝ}
open scoped ContDiff
namespace File

/-- Parameters for shifting the contact data. -/
abbrev Params (I : Type) := (I → ℝ) × (I → I → ℝ)

/-- Scheme obtained by shifting the recorded payoffs. -/
def shift (P : File I S) (F : (I → ℝ) → ℝ) (p : Params I) : Scheme I S where
  book := P.plan.book
  low i := if i ∈ P.plan.book.members then P.plan.low i
    else excess (P.scope i) p.1 (P.label i) i
  high i := excess (P.scope i) p.1 (P.label i) i
  ray := P.plan.ray
  row i := if i ∈ P.plan.book.members then P.plan.row i
    else weights F (p.2 i) i P.plan.book.seed
  seed_nonneg := P.plan.seed_nonneg
  row_nonneg i := by
    split
    · exact P.plan.row_nonneg i
    exact weights_nonneg _ _ _ (P.plan.seed_nonneg i)
  diagonal i := by
    split
    · exact P.plan.diagonal i
    exact weights_self _ _ _ _

omit [Fintype S] [∀ s i, Nonempty (A s i)] in
theorem shift_family (P : File I S) (smooth : ContDiff ℝ ∞ F) : Scheme.Family (P.shift F) := by
  have hc (i : I) (t : S) :
      Continuous (fun p : Params I => excess (P.scope i) p.1 (P.label i) i t) := by
    by_cases ht : t ∈ P.scope i
    · simp only [excess,ht,↓reduceIte]
      exact continuous_const
    simp only [excess,ht,↓reduceIte]
    fun_prop
  refine ⟨fun _ _ => rfl,fun _ _ _ => rfl,
    fun _ => by simp only [shift]; exact continuous_const,?_,hc,
    fun _ _ => by simp only [shift]; exact continuous_const,?_⟩
  · intro i t
    by_cases hi : i ∈ P.plan.book.members
    · simp only [shift,hi,↓reduceIte]
      exact continuous_const
    simpa only [shift,hi,↓reduceIte] using hc i t
  intro i j
  by_cases hi : i ∈ P.plan.book.members
  · simp only [shift,hi,↓reduceIte]
    exact continuous_const
  simp only [shift,hi,↓reduceIte]
  exact (continuous_apply j).comp ((continuous_weights smooth i P.plan.book.seed).comp
    ((continuous_apply i).comp continuous_snd))

/-- Position of the updated scheme relative to the selected regions. -/
structure Position (P : File I S) (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ)
    (b : ℝ) (U : S → Set (I → ℝ)) (w α : I → ℝ) (C : Finset S)
    (v : S → ℝ) (g : ℝ) : Prop extends P.State D η U w C v g where
  le : α ≤ w
  reg : Region D η c V C α
  comm : G.WeakComm D.m α η C
  minima : ∀ t ∈ C, Minima (U t) α
  common : ∀ s ∈ C, ∀ t ∈ C, U s = U t
  gaps : P.Gaps G V b C g

namespace Position
variable (h : P.Position D η c V b U w α C v g)
    (hs : s ∈ C) (hy : Sites D η V b U α C P.plan y)
include h

theorem fixed (i : I) (hi : i ∈ P.plan.book.members) : w i = α i := by
  obtain ⟨t,ht⟩ := h.ne
  exact le_antisymm ((h.toState.tight i hi t ht).trans_le (h.reg.box t ht i).1) (h.le i)

theorem keep_low (i : I) (hi : i ∈ P.plan.book.members) :
    (P.shift F (α,y)).low i = Scheme.delta D.m η α i := by
  change (if i ∈ P.plan.book.members then P.plan.low i else _) = _
  rw [ite_eq_left hi,h.toState.low i hi]
  funext t
  simp [Scheme.delta,h.fixed i hi]

theorem keep_high (i : I) (hi : i ∈ P.plan.book.members) :
    (P.shift F (α,y)).high i = P.plan.high i := by
  funext t
  simp only [shift,excess,h.toState.high,h.fixed i hi]

theorem correct : (P.shift F (α,y)).Correct D.m η α C := by
  refine ⟨fun i hi t ht => by rw [← h.fixed i hi]; exact h.ready.tight i hi t ht,
    ?_,h.ready.ray,?_,?_⟩
  · intro i t ht
    have hz : (P.shift F (α,y)).high i t = 0 := ite_eq_left (h.sub i ht)
    refine ⟨?_,hz,(h.ready.vanish i t ht).2.2⟩
    by_cases hi : i ∈ P.plan.book.members
    · simpa only [shift,hi,↓reduceIte] using (h.ready.vanish i t ht).1
    exact (congrFun (ite_eq_right hi) t).trans hz
  · intro i t
    by_cases hi : i ∈ P.plan.book.members
    · rw [h.keep_high i hi,← h.fixed i hi]
      simpa only [shift,hi,↓reduceIte] using h.ready.floor i t
    simp only [shift,hi,↓reduceIte,excess,le_refl,and_true]
    split
    · rename_i ht
      rw [h.current i hi] at ht
      linarith only [(h.reg.box t ht i).1]
    linarith only [((h.inputs i).box h.reg.land.small.1.le t i).1]
  intro i hi t
  change i ∈ P.plan.book.members at hi
  rw [h.keep_high i hi]
  simpa only [shift,hi,↓reduceIte] using h.ready.limits i hi t

include hs hy in
theorem supported : (P.shift (V s) (α,y)).Supported := by
  intro i hi k
  by_cases hk : k ∈ P.plan.book.members
  · simpa only [shift,hk,↓reduceIte] using h.ready.sup i hi k
  simpa only [shift,hk,↓reduceIte] using hy.zero k hk i hi s hs

include hs hy in
theorem owner' (i : I) (hi : i ∉ P.plan.book.members) :
    Owner D η c V b C α (P.shift (V s) (α,y)) i (y i) := by
  have le := (h.minima s hs).lower _ (hy.point i hi s hs)
  have up := (hy.facing i hi s hs).box.2
  refine ⟨(h.reg.at_label le up).contact,hy.height i hi,le,hy.owner i hi,
    fun t ht j => (h.reg.box t ht j).1,hy.facing i hi,?_,hi,h.supported hs hy,?_,h.keep_low⟩
  · intro t ht
    simpa only [shift,hi,↓reduceIte] using
      weights_congr (h.reg.common_above hs ht le up) i P.plan.book.seed
  intro j hj t ht
  exact (h.toState.tight j hj t ht).symm.trans (h.fixed j hj)

end Position
end File
end

end MathEconLib.GameTheory.Stochastic.Game.Nested
end
