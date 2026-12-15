/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Nested.Rebase
public import MathEconLib.GameTheory.Stochastic.Guardian.Occupation

/-!
# Nested Incoming Strict

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Nested
open Finset Filter Topology Discounted Occupation Index Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {D : G.Data} {C : Finset S}
variable {α : I → ℝ} {η : ℝ} {L : Scheme I S}
variable {scope : I → Finset S} {label : I → S → I → ℝ} {y : I → I → ℝ}
variable {U : S → Set (I → ℝ)} {x : Mix A s}

/-! Strict exterior witnesses from strict tests at cofinally many cutoffs.
In the small-hazard case a single reachable contact can be moved
strictly down in the coordinate of the deviating player. -/
section
open Guardian Morse
variable {r a c : ℝ} {M : ∀ i, Finset (A s i)} {V : S → (I → ℝ) → ℝ}
variable {i : I} {d : A s i} {u : S → I → ℝ}

theorem interior_excess (land : Landscape D η c V) (tu : D.Tuple η V a U)
    (hu : ∀ t ∉ C, u t ∈ U t) (hn : excess G C α u x i d < 0) :
    ∃ v, Exterior D η U C v ∧ excess G C α v x i d < 0 := by
  let Z (t : S) := {w : I → ℝ | t ∉ C → (G.Statewise t → w = D.v t) ∧
    (¬ G.Statewise t → w ∈ U t ∧ w ∈ interior (D.box η t))}
  have hc : u ∈ closure (Set.univ.pi Z) := by
    rw [closure_pi_set]
    intro t _
    by_cases ht : t ∈ C
    · exact subset_closure (fun h => (h ht).elim)
    by_cases hs : G.Statewise t
    · have he := hu t ht
      rw [(tu t).1 hs] at he
      exact subset_closure (fun _ => ⟨fun _ => he,fun h => (h hs).elim⟩)
    refine mem_closure_iff_nhds.mpr ?_
    intro N hN
    obtain ⟨z,hz,hN',hz'⟩ := land.interior_label ((tu t).2 hs) (subset_closure (hu t ht)) hN
    exact ⟨z,hN',fun _ => ⟨fun h => (hs h).elim,fun _ => ⟨hz,hz'⟩⟩⟩
  have he : Continuous (fun v => excess G C α v x i d) := by
    refine cont_mean continuous_const ?_
    intro t
    by_cases ht : t ∈ C
    · simp only [ht,↓reduceIte]
      exact continuous_const
    simp only [ht,↓reduceIte]
    fun_prop
  obtain ⟨v,hv,hv'⟩ := mem_closure_iff_nhds.mp hc _ (he.continuousAt.eventually (gt_mem_nhds hn))
  exact ⟨v,fun t ht => hv' t (Set.mem_univ _) ht,hv⟩

namespace Incoming

/-- Use the contact point inside the scope and the exterior label elsewhere. -/
def base (scope : I → Finset S) (label : I → S → I → ℝ) (y : I → I → ℝ)
    (i : I) (t : S) := if t ∈ scope i then y i else label i t

variable (h : Incoming D η U α C L scope label y)
include h

theorem mem (tu : D.Tuple η V a U) (i : I) (t : S) (ht : t ∉ C) :
    base scope label y i t ∈ U t := by
  unfold base
  split
  · exact h.point i t ‹_› ht
  next hn =>
    by_cases hs : G.Statewise t
    · rw [(tu t).1 hs]
      exact ((h.ext i t hn).1 hs)
    exact ((h.ext i t hn).2 hs).1

theorem base_excess (x : Mix A s) (i : I) (d : A s i) :
    excess G C α (base scope label y i) x i d = (G.response x i d).mean (L.high i) := by
  apply Law.congr_support
  intro t _
  rw [h.high,base]
  by_cases ht : t ∈ C
  · rw [ite_eq_left ht,ite_eq_left (h.sub i ht)]
  rw [ite_eq_right ht]
  split
  · rw [h.owner,sub_self]
  rfl

theorem off (hx : G.Stays C x) (land : Landscape D η c V) (tu : D.Tuple η V a U)
    (hn : ∃ᶠ r in 𝓝[>] (0 : ℝ), ∃ hr, (L.game r hr).score G s x i d < 0) :
    ∃ v, Exterior D η U C v ∧ excess G C α v x i d < 0 := by
  rcases lt_or_ge 0 (chance G (scope i) x i d) with hp | hz
  · obtain ⟨r,⟨hr,hn'⟩,hl⟩ := (hn.and_eventually (eventually_lt_nhds hp |>.filter_mono
      nhdsWithin_le_nhds)).exists
    refine interior_excess land tu (h.mem tu i) ?_
    rwa [h.base_excess,← h.upper hx hr hl.le]
  obtain ⟨r,hr,hn'⟩ := hn.exists
  rw [h.lower hx hr hz] at hn'
  let p := G.response x i d
  have st : G.Stays (scope i) (Function.update x i (pointMass d)) := hazard_closed hz
  obtain ⟨t,ht,hl⟩ : ∃ t, 0 < p.mass t ∧ L.low i t < 0 := by
    by_contra! hle
    exact hn'.not_ge ((p.const 0).symm.le.trans (p.mono_support hle))
  have hs := st t ht
  have hout : t ∉ C := fun hit => hl.ne (h.ok.vanish i t hit).1
  have hi : i ∈ L.book.members := by
    by_contra hi
    rw [h.free i hi,h.high,ite_eq_left hs] at hl
    exact lt_irrefl _ hl
  rw [h.low i hi] at hl
  have hw : D.lo η t i < y i i := by rw [h.owner]; exact sub_neg.mp hl
  obtain ⟨z,hz',hl',_⟩ := land.decrease_label ((tu t).2 (h.unresolved i t hs hout))
    (h.point i t hs hout) hw
  rw [h.owner] at hl'
  let v := Function.update (base scope label y i) t z
  refine interior_excess (u := v) land tu ?_ ?_
  · intro j hj
    by_cases he : j = t
    · subst j
      simpa only [v,Function.update_self] using hz'
    rw [show v j = _ from Function.update_of_ne he _ _]
    exact h.mem tu i j hj
  apply Finset.sum_neg'
  · intro j _
    rcases (p.pos j).eq_or_lt with he | hp
    · change p.mass j * _ ≤ _
      rw [← he,zero_mul]
    refine mul_nonpos_of_nonneg_of_nonpos hp.le ?_
    dsimp only
    split
    · exact le_rfl
    apply sub_nonpos.mpr
    by_cases he : j = t
    · subst j
      simpa only [v,Function.update_self] using hl'.le
    rw [show v j = _ from Function.update_of_ne he _ _,base,ite_eq_left (st j hp),h.owner]
  refine ⟨t,mem_univ _,mul_neg_of_pos_of_neg ht ?_⟩
  simpa only [hout,↓reduceIte,v,Function.update_self] using (sub_neg.mpr hl')

theorem strict (hx : G.Stays C x) (land : Landscape D η c V) (tu : D.Tuple η V a U)
    (hn : ∃ᶠ r in 𝓝[>] (0 : ℝ), ∃ hr, Saddle.Strict (L.game r hr) G s M x) :
    Guardian.Strict D η U α C s M x := by
  intro i d hd
  refine h.off hx land tu (hn.mono ?_)
  rintro r ⟨hr,h'⟩
  exact ⟨hr,h' i d hd⟩

end Incoming
end

/-! A type-one obstruction supplies top equilibria. An exit at an
active floor either encounters a strict exterior minmax gap or is
supported on contact labels whose displacement is feasible. -/
section
open Guardian Morse
variable [∀ s i, Nonempty (A s i)]
variable {Y W : S → Set (I → ℝ)} {H : Finset S} {c a : ℝ} {w : I → ℝ}
variable {V : S → (I → ℝ) → ℝ} {u : S → I → ℝ} {n : S → ℝ}
variable {F : Phase D η c V a U n w H u W} {i : I} {d : A s i}

theorem Scheme.Carries.limit {r : ℝ} (h : L.Carries G C s r) (hp : 0 < r) :
    ∃ x, L.Accumulates G C s x := by
  by_contra! hn
  have hh := Scheme.cover (L := L) (G := G) (s := s) (C := C) (J := ∅)
    (fun _ hm => (notMem_empty _ hm).elim) (fun x hx => (hn x hx).elim)
  obtain ⟨z,hz,hz',pos⟩ := (hh.and (h.and (show ∀ᶠ z : ℝ in 𝓝[>] 0, 0 < z from
    self_mem_nhdsWithin))).exists
  have he : (L.game z pos).Z G C s = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨_,hm,_⟩ := hz pos x hx
    exact notMem_empty _ hm
  have hi := hp.trans_le (hz' pos)
  rw [Device.number,he,ind_empty ((L.game z pos).continuous_score G s)] at hi
  exact lt_irrefl _ hi

namespace Incoming
variable (h : Incoming D η Y α C L scope label y)
include h

omit [∀ s i, Nonempty (A s i)] in
theorem strict_minmax (he : 0 < η) (hx : L.Accumulates G C s x)
    (out : ¬ G.Stays (scope i) (Function.update x i (pointMass d))) :
    G.ordinary s D.m x i d < α i + η := by
  rw [ordinary,← response_mean,← sub_neg]
  let p := G.response x i d
  let g (t : S) := D.m t i - (α i + η)
  have heq : p.mean g = (G.response x i d).mean (fun t => D.m t i) - (α i + η) := by
    unfold g p
    rw [Law.sub,Law.const]
  rw [← heq]
  refine lt_of_lt_of_le ?_ (h.weak hx i d)
  apply Finset.sum_lt_sum
  · intro t _
    exact mul_le_mul_of_nonneg_left ((h.ok.floor i t).1.trans (h.ok.floor i t).2) (p.pos _)
  unfold Stays at out
  push Not at out
  obtain ⟨t,ht,hn⟩ := out
  refine ⟨t,mem_univ _,mul_lt_mul_of_pos_left ?_ ht⟩
  rw [h.high,ite_eq_right hn]
  unfold g
  linarith only [Exterior.lower he (h.ext i) hn i]

theorem lift (F : Phase D η c V a U n w H u W)
    (tu : Completion D η V a U H W Y) (ch : C ⊆ H) (reg : Region D η c V C α)
    (mins : ∀ t ∈ C, Morse.Minima (Y t) α) (hs : s ∈ C)
    (hx : L.Accumulates G C s x) : x ∈ eqSet (G.ordinary s u) := by
  have le := (mins s hs).lower w (F.approach tu (ch hs))
  have top := reg.at_label le (show w ≤ G.high s from fun i => (F.box (ch hs) i).2)
  have floor_eq (j) (hw : w j = D.lo η s j) : α j = w j :=
    (le j).antisymm (hw.trans_le (reg.box s hs j).1)
  refine F.lift tu ch reg mins hs (h.safe hx) ?_ ?_
  · intro i d _
    exact ⟨_,h.mem tu.tuple i,(h.base_excess x i d).le.trans (h.weak hx i d)⟩
  intro i hi d hout
  by_cases out : G.Stays (scope i) (Function.update x i (pointMass d))
  · exfalso
    let v (t : S) := if t ∈ C then tu.tuple.pick t else base scope label y i t
    have hv (t) : v t ∈ Y t := by
      unfold v
      split
      · exact tu.tuple.pick_mem _
      exact h.mem tu.tuple i t ‹_›
    have eq (t) (ht : t ∉ C) (hp : 0 < (G.response x i d).mass t) : v t = y i := by
      rw [show v t = _ from ite_eq_right ht,base,ite_eq_left (out t hp)]
    refine F.no_indifference tu ch top hs (h.safe hx) le hout hv ?_ ?_
    · intro j _ hj p ρ hp ex
      refine (ρ.const 0).symm.le.trans (ρ.mono_support ?_)
      intro t ht
      have off := ex.outside hp t ht
      have ht' := ex t
      rw [ite_eq_right off] at ht'
      rw [offset,eq t off ((mul_pos hp ht).trans_eq ht'.symm)]
      exact sub_nonneg.mpr ((floor_eq j hj).symm.le.trans (h.above i j))
    refine (Law.congr_support _ (g := fun _ => 0) ?_).trans (Law.const _ 0)
    intro t ht
    by_cases hn : t ∈ C
    · exact ite_eq_left hn
    rw [ite_eq_right hn,eq t hn ht,h.owner,floor_eq i hi,sub_self]
  have lt := h.strict_minmax F.land.small.1 hx out
  rwa [floor_eq i hi,hi,Data.lo,sub_add_cancel] at lt

end Incoming

theorem HasIncoming.lift (ha : HasIncoming D η V a Y C)
    (F : Phase D η c V a U n w H u W)
    (tu : Completion D η V a U H W Y) (hp : ∀ s, ¬ G.Statewise s → 0 < tu.tuple.N s)
    (ch : C ⊆ H) (ne : C.Nonempty) :
    (∀ s ∈ C, ∃ x ∈ eqSet (G.ordinary s u), G.Stays H x) ∧ G.Communicates D.m w (3 * η) C := by
  obtain ⟨_,α,L,scope,label,y,h,mins,comm,tests⟩ := ha
  have reg : Region D η c V C α := by
    refine comm.region F.land (fun t ht => F.unsolved t (ch ht)) ?_
    intro t ht
    rw [Data.box_eq]
    exact (mins t ht).bounds (fun x hx =>
      (part_subset ((tu.tuple t).2 (F.unsolved t (ch ht))) hx).1)
  constructor
  · intro s hs
    obtain ⟨x,hx⟩ := (tests s hs).2.limit (hp s (F.unsolved _ (ch hs)))
    exact ⟨x,h.lift F tu ch reg mins hs hx,(h.safe hx).1.mono ch⟩
  obtain ⟨s,hs⟩ := ne
  exact reg.comm.raise (fun i => add_le_add_left ((mins s hs).lower w (F.approach tu (ch hs)) i) _)
end

/-! Count the top rectangles supplied by the cutoff indices. A single
finite subfamily contributes cofinally, so each fixed protective
distribution in each retained row has a strict exterior witness. -/
section
open Guardian Morse
variable [∀ s i, Nonempty (A s i)]
variable {Y W : S → Set (I → ℝ)} {H : Finset S} {c a : ℝ} {w : I → ℝ}
variable {V : S → (I → ℝ) → ℝ} {u : S → I → ℝ} {n : S → ℝ}
variable {F : Phase D η c V a U n w H u W} {i : I} {d : A s i}

variable {R : Finset S} {J : Finset (∀ i, Finset (A s i))} {r : ℝ}

theorem Incoming.count (h : Incoming D η Y α C L scope label y)
    (land : Landscape D η c V) (tu : D.Tuple η V a Y) (hs : s ∈ C)
    (box : ∀ t ∈ C, ∀ i, D.m t i ≤ ceiling α η i)
    (test : L.Passes G C s) (num : L.Carries G C s r)
    (wall : ∀ M ∈ J, Saddle.Wall G C s M)
    (disj : ∀ M ∈ J, ∀ N ∈ J, M ≠ N → Disjoint (rectangle M) (rectangle N))
    (lim : ∀ x, L.Accumulates G C s x → ∃ M ∈ J, x ∈ rectangle M) :
    ∃ K ⊆ J, r ≤ (K.card : ℝ) ∧ ∀ M ∈ K,
      (∃ z, Allowed G D.m (ceiling α η) s M z) ∧
        ∀ z, Allowed G D.m (ceiling α η) s M z → Guardian.Strict D η Y α C s M z := by
  have he : ∀ᶠ q : ℝ in 𝓝[>] 0, ∃ K ⊆ J, r ≤ (K.card : ℝ) ∧ ∃ hq,
      ∀ M ∈ K, (∃ z, Allowed G D.m (ceiling α η) s M z) ∧
        ∀ z, Allowed G D.m (ceiling α η) s M z → Saddle.Strict (L.game q hq) G s M z := by
    filter_upwards [test,num,Scheme.cover wall lim,self_mem_nhdsWithin] with q ht hn hc hp
    have hq : 0 < q := hp
    have sound := h.ok.sound hq
    obtain ⟨K,hK,eq,good⟩ := Saddle.count sound (sound.loss (ht hq)) hs
      (D.floors.converges D.caps) box wall disj (hc hq)
    exact ⟨K,hK,(hn hq).trans_eq eq,hq,good⟩
  obtain ⟨K,hK⟩ := frequently_exists.mp he.frequently
  obtain ⟨q,hsub,hnum,hq,good⟩ := hK.exists
  refine ⟨K,hsub,hnum,fun M hm => ⟨(good M hm).1,fun z hz => ?_⟩⟩
  refine h.strict ((wall M (hsub hm)).stays hz.1) land tu (hK.mono ?_)
  rintro q ⟨_,_,hq,good⟩
  exact ⟨hq,(good M hm).2 z hz⟩

theorem HasIncoming.count (ha : HasIncoming D η V a Y C)
    (L : F.Switch R) (tu : Completion D η V a U H W Y)
    (cr : C ⊆ R) (hs : s ∈ C) :
    ∃ J ⊆ L.J s, tu.tuple.N s ≤ (J.card : ℝ) ∧
      ∀ M ∈ J, ∃ D' α, L.Restricted s M C D' ∧ Morse.Minima (Y s) α ∧
        (∃ x, Allowed G D.m (ceiling α η) s D' x) ∧
          ∀ x, Allowed G D.m (ceiling α η) s D' x → Guardian.Strict D η Y α C s D' x := by
  obtain ⟨_,α,T,scope,label,y,h,mins,comm,tests⟩ := ha
  have ch := cr.trans L.block.sub
  have reg : Region D η c V C α := by
    refine comm.region F.land (fun t ht => F.unsolved t (ch ht)) ?_
    intro t ht
    rw [Data.box_eq]
    exact (mins t ht).bounds (fun x hx =>
      (part_subset ((tu.tuple t).2 (F.unsolved t (ch ht))) hx).1)
  have box (t) (ht : t ∈ C) (i) : D.m t i ≤ ceiling α η i :=
    sub_le_iff_le_add.mp (reg.box t ht i).1
  let B := (L.J s).filter fun M => L.hits s M C
  let f := fun M => L.restrict s M C
  have val (M) (hm : M ∈ B) : M ∈ L.J s ∧ L.Restricted s M C (f M) :=
    ⟨(mem_filter.mp hm).1,L.restricted (cr hs) (mem_filter.mp hm).1 (mem_filter.mp hm).2⟩
  have wall (N) (hn : N ∈ B.image f) : Saddle.Wall G C s N := by
    obtain ⟨M,hm,rfl⟩ := mem_image.mp hn
    exact (val M hm).2.wall (cr hs) (val M hm).1 ch
  have disj : ∀ M ∈ B.image f, ∀ N ∈ B.image f, M ≠ N → Disjoint (rectangle M) (rectangle N) := by
    intro M hm N hn ne
    obtain ⟨m,h₁,rfl⟩ := mem_image.mp hm
    obtain ⟨n,h₂,rfl⟩ := mem_image.mp hn
    have hd := (L.fam s (cr hs)).2.1 m (val m h₁).1 n (val n h₂).1 (fun e => ne (congrArg f e))
    refine Set.disjoint_left.mpr ?_
    intro z hz hz'
    exact Set.disjoint_left.mp hd (show z ∈ rectangle m from
      fun i d hp => (val m h₁).2.sub i (hz i d hp)) (show z ∈ rectangle n from
      fun i d hp => (val n h₂).2.sub i (hz' i d hp))
  have lim (x : Mix A s) (hx : T.Accumulates G C s x) : ∃ M ∈ B.image f, x ∈ rectangle M := by
    have eq := h.lift F tu ch reg mins hs hx
    have st := (h.safe hx).1
    obtain ⟨M,hm,hM⟩ := ((L.fam s (cr hs)).2.2 x eq).mp
      ((F.top_iff (ch hs) eq).mpr (st.mono ch))
    have hr := L.restrict_stays (cr hs) hm hM st
    exact ⟨f M,mem_image_of_mem f (mem_filter.mpr ⟨hm,hr.1⟩),hr.2⟩
  obtain ⟨K,hK,hnum,good⟩ := h.count F.land tu.tuple hs box
    (tests s hs).1 (tests s hs).2 wall disj lim
  let J := B.filter fun M => f M ∈ K
  refine ⟨J,fun _ hm => (val _ (mem_filter.mp hm).1).1,hnum.trans ?_,?_⟩
  · have sub : K ⊆ J.image f := by
      intro N hn
      obtain ⟨M,hm,rfl⟩ := mem_image.mp (hK hn)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hm,hn⟩)
    exact Nat.cast_le.mpr ((card_le_card sub).trans card_image_le)
  intro M hm
  obtain ⟨hb,hk⟩ := mem_filter.mp hm
  exact ⟨f M,α,(val M hb).2,mins s hs,good _ hk⟩
end

/-! Simultaneous descent. Both obstruction types use the same pool,
hence the same pairing exclusion, even when the two incoming witnesses
at a row have different types. -/
section
open Guardian Morse
variable [∀ s i, Nonempty (A s i)]
variable {Y W : S → Set (I → ℝ)} {H : Finset S} {c a : ℝ} {w : I → ℝ}
variable {V : S → (I → ℝ) → ℝ} {u : S → I → ℝ} {n : S → ℝ}
variable {F : Phase D η c V a U n w H u W} {i : I} {d : A s i}

variable {R : Finset S} {Reg Arr : Obstacle I S}

/-- Union of the two kinds of obstruction. -/
def combine (A B : Obstacle I S) : Obstacle I S := fun a Y C => A a Y C ∨ B a Y C

theorem approaches {E : Event D η c V a U n} {P Q : Obstacle I S}
    (h : E.Approach (combine P Q)) : E.Approach P ∧ E.Approach Q := by
  constructor
  · filter_upwards [h] with t ht
    obtain ⟨Y,hy,sub,hn,hi,good⟩ := ht
    exact ⟨Y,hy,sub,hn,hi,fun K hK => good K (.inl hK)⟩
  filter_upwards [h] with t ht
  obtain ⟨Y,hy,sub,hn,hi,good⟩ := ht
  exact ⟨Y,hy,sub,hn,hi,fun K hK => good K (.inr hK)⟩

theorem protected_parts {E : Event D η c V a U n} {P Q : Obstacle I S}
    (h : E.Protected (combine P Q a) H W) :
    E.Protected (P a) H W ∧ E.Protected (Q a) H W :=
  ⟨fun Y hy hp K ob => h Y hy hp K (.inl ob),fun Y hy hp K ob => h Y hy hp K (.inr ob)⟩

namespace Sources
variable (P : Sources D η c V Reg Arr)
include P

theorem supplies (L : F.Switch R) : L.Supplies L.pool (Arr a) := by
  apply L.supplies
  intro X _ Y hy hp K sub ob s hs
  have h := hy.earlier L.block.sub
  have arr := P.arrival F h hp (sub.trans L.block.sub) ob
  obtain ⟨B,hB,num,rows⟩ := arr.count L h sub hs
  refine ⟨B,hB,num,?_⟩
  intro M hm
  obtain ⟨D',α,rr,mins,rest⟩ := rows M hm
  exact ⟨D',α,rr,fun t ht => P.common ob t ht s hs,mins,rest⟩

theorem arrivals (E : Event D η c V a U n) (ha : a ∈ heights V (D.lo η) G.high)
    (h : E.Approach (combine Reg (Guardian.Reg D η V))) :
    E.Arrivals (combine Arr (Guardian.Bad D η V) a) := by
  obtain ⟨h₁,h₂⟩ := approaches h
  have avoid := Guardian.no_persistence E h₂
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro w H u W F one Y hy hp K ob
    exact ob.elim (P.start E ha h₁ F one Y hy hp K) (Guardian.start E avoid F one Y hy hp K)
  · intro Y K ob
    exact ob.elim P.nonempty Guardian.Bad.nonempty
  · intro Y K ob
    exact ob.elim P.common Guardian.Bad.common
  · intro w H u W F prior Y hy hp K kh ob
    rcases ob with hK | hK
    · exact (P.arrival F hy hp kh hK).lift F hy hp kh (P.nonempty hK)
    exact Guardian.lift E F (protected_parts prior).2 Y hy hp K kh hK
  intro w H u W R F _ L
  have cert : L.pool.Certified := fun _ _ _ _ hM => L.pool_mem hM
  refine ⟨L.pool,?_,cert.pairing avoid⟩
  intro X xr Y hy hp K kr ob s hs
  rcases ob with ob | ob
  · exact P.supplies L X xr Y hy hp K kr ob s hs
  exact Guardian.supplies L X xr Y hy hp K kr ob s hs

variable [Nonempty I]

theorem descent :
    Descent D η c V (combine Reg (Guardian.Reg D η V)) (combine Arr (Guardian.Bad D η V)) := by
  refine Descent.of_ascent P.land ?_ ?_ (fun E ha h => P.arrivals E ha h) ?_
  · intro b W hp hn hw box hi K hk
    exact hk.elim (P.top hp hn hw box hi K) (Guardian.high P.land hp hn hw box hi K)
  · intro a b Y W R K ob
    rcases ob with ob | ob
    · obtain ⟨B,hB⟩ := P.asc R K ob
      refine ⟨B,?_⟩
      unfold Data.Boundary at *
      split at hB <;> rename_i hh
      · rw [ite_eq_left hh]; exact Or.inl hB
      rw [ite_eq_right hh]; exact Or.inl hB
    obtain ⟨B,hB⟩ := Guardian.ascent R K ob
    refine ⟨B,?_⟩
    unfold Data.Boundary at *
    split at hB <;> rename_i hh
    · rw [ite_eq_left hh]; exact Or.inr hB
    rw [ite_eq_right hh]; exact Or.inr hB
  intro a U n E ha h w H u W R F birth prior
  exact P.birth E ha (approaches h).1 F birth (protected_parts prior).1

theorem solved (s : S) : G.Statewise s := P.descent.solved s

end Sources
end

end MathEconLib.GameTheory.Stochastic.Game.Nested
end
