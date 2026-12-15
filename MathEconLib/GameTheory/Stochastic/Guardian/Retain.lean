/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Guardian.Uniform

/-!
# Top Guardian Retain

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Guardian
open Finset Filter Topology Discounted Game.Occupation Game.Top Index Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s t : S}

/-! A cut retains the old protective tests even when the controller
becomes a singleton. An omitted action exits the new class with
certainty and reaches a strictly lower floor. -/
section
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C B : Finset S}
variable {M : ∀ i, Finset (A s i)} {x y : Mix A s} {a : Joint A s}
variable {J : Menu A} {H : Finset I} {k : I} {d : A s k}

theorem cut_card (G : Game A) (m : S → I → ℝ) (c : I → ℝ)
    (s : S) (M : ∀ i, Finset (A s i)) (i : I) :
    (cut G m c s M i).card ≤ (M i).card := card_le_card (filter_subset _ _)

omit [Fintype I] [Fintype S] [DecidableEq I] in
theorem narrow (hv : ∀ j, ¬ 1 < (M j).card) (hx : x ∈ rectangle M)
    (hy : y ∈ rectangle M) : x = y := by
  funext j
  obtain ⟨b,hb⟩ := (x j).some_mass
  have eq (z : Mix A s) (hz : z ∈ rectangle M) : z j = pointMass b := by
    apply mass_injective
    funext a
    have hh : (z j).mean (fun d => if d = a then 1 else 0) = (if b = a then 1 else 0) := by
      refine ((z j).congr_support (g := fun _ => if b = a then 1 else 0) ?_).trans
        ((z j).const _)
      intro d hd
      have he : d = b := by_contra fun hn =>
        hv j (one_lt_card.mpr ⟨_,hz j _ hd,_,hx j _ hb,hn⟩)
      rw [he]
    simpa [Law.mean,pointMass,eq_comm] using hh
  exact (eq x hx).trans (eq y hy).symm

variable [∀ s i, Nonempty (A s i)]
namespace Contact
variable (R : Contact G m c C s M)
include R

theorem omitting_owner (hm : Converges G m) (hd : d ∈ M k)
    (hn : d ∉ cut G m c s M k) : Controls M k := by
  intro j hj hv
  have ctrl : Controls M j := fun i hi hi' => hi (R.unique i j hi' hv)
  rw [R.full hm ctrl k (Ne.symm hj)] at hn
  exact hn hd

theorem kept_test (hm : Converges G m) : ∃ x, Allowed G m c s (cut G m c s M) x := by
  by_cases h : ∃ k, 1 < (cut G m c s M k).card ∧ m s k = c k
  · obtain ⟨k,hk,hc⟩ := h
    obtain ⟨a,ha⟩ := Classical.axiomOfChoice R.ne
    have size (i) := cut_card G m c s M i
    have ctrl : Controls M k := fun j hj hv =>
      hj (R.unique _ _ hv (hk.trans_le (size k)))
    obtain ⟨x,hx,hp⟩ := R.protect hm ctrl ha hc
    refine ⟨x,hx,?_⟩
    intro l hl _ i hi d
    have eq := R.unique l k (hl.trans_le (size l)) (hk.trans_le (size k))
    subst l
    simpa only [neg_zero,ctrl.baseline_eq ha (cut_sub hx)] using hp i hi d
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice (R.retained hm)
  exact ⟨_,pure_mem ha,fun k hv ht => (h ⟨k,hv,ht⟩).elim⟩

theorem old_test (hm : Converges G m) (hx : Allowed G m c s (cut G m c s M) x) :
    Allowed G m c s M x := by
  refine ⟨cut_sub hx.1,?_⟩
  intro k hk ht i hi d
  by_cases hv : 1 < (cut G m c s M k).card
  · exact hx.2 k hv ht i hi d
  have ctrl : Controls M k := fun j hj h => hj (R.unique _ _ h hk)
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice R.ne
  obtain ⟨y,hy,hp⟩ := R.protect hm ctrl ha ht
  have eq : x = y := narrow (fun j hj => by
    by_cases h : j = k
    · exact hv (h ▸ hj)
    exact ctrl j h (hj.trans_le (cut_card _ _ _ _ _ _))) hx.1 hy
  subst y
  simpa only [neg_zero,ctrl.baseline_eq ha (cut_sub hx.1)] using hp i hi d

end Contact

namespace Pruned
variable (P : Pruned G m c C J B H) (N : Network G C J) (L : Layer G m c C J)
include P N L

theorem omission (hm : Converges G m) (hs : s ∈ B) (hM : M ∈ J s)
    (ha : ∀ i, a i ∈ M i) (hd : d ∈ M k) (hn : d ∉ cut G m c s M k) :
    m s k = c k ∧ ∃ t ∈ C, t ∉ B ∧ (G.move s (Function.update a k d)).mass t = 1 ∧ m t k < c k := by
  have R := L.contact _ (P.sub hs) M hM
  obtain ⟨ht,hl⟩ := R.omitted (R.omitting_owner hm hd hn) ha d hd hn
  obtain ⟨t,hc,he⟩ := N.targets _ (P.sub hs) _ hM _ (own_corner ha hd)
  have low : m t k < c k := by
    have eq : (G.move s (Function.update a k d)).mean (fun z => m z k) = m t k := by
      refine (Law.congr_support _ (g := fun _ => m t k) ?_).trans (Law.const _ _)
      intro z hz
      rw [Law.mass_one_unique _ he hz]
    exact eq ▸ sub_neg.mp hl
  refine ⟨ht,t,hc,?_,he,low⟩
  intro htb
  have hh : k ∈ tight m c s := mem_filter.mpr ⟨mem_univ _,ht⟩
  rw [P.common _ hs,← P.common _ htb] at hh
  exact low.ne (mem_filter.mp hh).2

theorem network (hm : Converges G m) : Network G B (trim G m c J) := by
  refine ⟨P.ne,fun _ hs => N.active _ (P.sub hs),P.rows,P.separate,?_,?_,?_,P.connect⟩
  · intro s hs M hM i j hi hj
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hM
    exact N.unique _ (P.sub hs) _ hT i j (hi.trans_le (cut_card _ _ _ _ _ _))
      (hj.trans_le (cut_card _ _ _ _ _ _))
  · intro s hs M hM a ha
    obtain ⟨T,hT,eq⟩ := mem_image.mp hM
    subst M
    obtain ⟨t,_,he⟩ := N.targets _ (P.sub hs) _ hT a (fun i => (mem_filter.mp (ha i)).1)
    exact ⟨t,P.stay _ hs t ⟨_,hM,a,ha,zero_lt_one.trans_eq he.symm⟩,he⟩
  intro s hs M hM a ha i d hd
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hM
  have ha' (j) : a j ∈ T j := (mem_filter.mp (ha j)).1
  by_cases hin : d ∈ T i
  · obtain ⟨_,t,_,hn,he,_⟩ := P.omission N L hm hs hT ha' hin hd
    exact ⟨t,hn,zero_lt_one.trans_eq he.symm⟩
  obtain ⟨t,hn,ht⟩ := N.exits _ (P.sub hs) _ hT a ha' i d hin
  exact ⟨t,fun h => hn (P.sub h),ht⟩

end Pruned
end

/-! When a class shrinks, assign labels near the old coordinate
minimum at newly exterior states. A uniform margin for the old
tests absorbs their total contribution, independently of the product. -/
section
variable {G : Game A} {C B : Finset S} {M : ∀ i, Finset (A s i)} {x : Mix A s}
variable {D : G.Data} {V : S → (I → ℝ) → ℝ} {η c a b : ℝ} {α β : I → ℝ}
variable {U W : S → Set (I → ℝ)} {J : Menu A} {H : Finset I}
variable {i : I} {d : A s i}

/-- Only an upper approximation to the old infimum is required at a
newly exterior state. The original component can be enlarged freely. -/
theorem extend_test {K : Set (Mix A s)} (hc : IsCompact K) (hn : K.Nonempty)
    (sub : B ⊆ C) (active : ∀ t ∈ C, ¬ G.Statewise t)
    (test : ∀ x ∈ K, ∃ u, Exterior D η U C u ∧ excess G C α u x i d < 0)
    (near : ∀ t ∈ C, ∀ e : ℝ, 0 < e →
      ∃ z ∈ U t, z i < α i + e ∧ z ∈ interior (D.box η t)) :
    ∃ v, Exterior D η U B v ∧ ∀ x ∈ K, excess G B α v x i d < 0 := by
  obtain ⟨u,hu,r,hr,h⟩ := uniform hc hn d test
  obtain ⟨w,hw⟩ : ∃ w : S → I → ℝ, ∀ t ∈ C,
      w t ∈ U t ∧ w t i < α i + r/2 ∧ w t ∈ interior (D.box η t) := by
    choose! w h1 h2 h3 using fun t ht => near t ht (r/2) (half_pos hr)
    exact ⟨w,fun t ht => ⟨h1 t ht,h2 t ht,h3 t ht⟩⟩
  let v (t : S) := if t ∈ C then w t else u t
  refine ⟨v,?_,?_⟩
  · intro t _
    by_cases ht : t ∈ C
    · simp only [v,ht,↓reduceIte]
      refine ⟨?_,fun _ => ⟨(hw t ht).1,(hw t ht).2.2⟩⟩
      intro hs
      exact (active t ht hs).elim
    simp only [v,ht,↓reduceIte]
    exact hu t ht
  intro x hx
  have cmp : excess G B α v x i d ≤ excess G C α u x i d + r/2 := by
    unfold excess
    rw [← Law.const (transition G (Function.update x i (pointMass d))) (r/2),
      ← Law.add]
    refine Law.mono _ fun t => ?_
    by_cases ht : t ∈ B
    · simp [ht,sub ht,(half_pos hr).le]
    by_cases ht' : t ∈ C
    · simp only [ht,ht',↓reduceIte,v,zero_add]
      linarith only [(hw t ht').2.1]
    simp [v,ht,ht',(half_pos hr).le]
  linarith only [cmp,h x hx,hr]

theorem near_test {K : Set (Mix A s)} (hc : IsCompact K) (u : S → I → ℝ)
    (h : ∀ x ∈ K, excess G B α u x i d < 0) :
    ∀ᶠ β in 𝓝 α, ∀ x ∈ K, excess G B β u x i d < 0 := by
  let P (β : I → ℝ) (x : Mix A s) := excess G B β u x i d < 0
  refine hc.eventually_forall_of_forall_eventually (P := P) ?_
  intro x hx
  exact ((excess_cont G B u i d).tendsto (α,x)).eventually (gt_mem_nhds (h x hx))

/-- Both a strict lower component and the closed union of two incoming
components have this property. Only members need approximation. -/
structure LowerSets (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) (a : ℝ)
    (U : S → Set (I → ℝ)) (α : I → ℝ) (C : Finset S) : Prop where
  ne : ∀ s ∈ C, (U s).Nonempty
  height : ∀ s ∈ C, closure (U s) ⊆ through (V s) (D.lo η s) (G.high s) a
  approx : ∀ i, ∀ t ∈ C, ∀ e : ℝ, 0 < e →
      ∃ z ∈ U t, z i < α i + e ∧ z ∈ interior (D.box η t)

theorem Arrival.lower (P : Arrival D η U α C J) (land : Landscape D η c V)
    (tu : D.Tuple η V a U) : LowerSets D η V a U α C :=
  ⟨fun s hs => part_nonempty ((tu s).2 (P.active s hs)),
    fun s hs => part_closure_subset (land.potential.smooth s).continuous
      ((tu s).2 (P.active s hs)),
    fun i t ht _ he => land.approx_label ((tu t).2 (P.active t ht))
      (P.minima t ht) (lt_add_of_pos_right (α i) he)⟩

theorem Arrival.old_near (P : Arrival D η U α C J)
    (tu : LowerSets D η V a U α C) (sub : B ⊆ C) :
    ∀ᶠ β in 𝓝 α, ∀ s ∈ C, ∀ M ∈ J s, ∀ i d, d ∉ M i →
      ∃ u, Exterior D η U B u ∧ ∀ x, Allowed G D.m (ceiling α η) s M x →
        excess G B β u x i d < 0 := by
  refine eventually_all.mpr fun s => eventually_all.mpr fun hs =>
    eventually_all.mpr fun M => eventually_all.mpr fun hM =>
    eventually_all.mpr fun i => eventually_all.mpr fun d => eventually_all.mpr fun hd => ?_
  let K := {x | Allowed G D.m (ceiling α η) s M x}
  obtain ⟨u,hu,h⟩ := extend_test (K := K) allowed_compact (P.prepared s hs M hM) sub
    P.active (fun x hx => P.tests s hs M hM x hx i d hd) (tu.approx i)
  exact (near_test allowed_compact u h).mono fun _ hh => ⟨u,hu,hh⟩
end

/-! A freshly omitted controller action leads, with probability one,
to a former member whose lower face is strictly below the retained
one. Its upper component supplies a new strict witness. -/
section
variable {G : Game A} {C B : Finset S} {M : ∀ i, Finset (A s i)} {x : Mix A s}
variable {D : G.Data} {V : S → (I → ℝ) → ℝ} {η c a b : ℝ} {α β : I → ℝ}
variable {U W : S → Set (I → ℝ)} {J : Menu A} {H : Finset I}
variable {i : I} {d : A s i}

theorem exterior_at (land : Landscape D η c V) (tw : D.Tuple η V b W)
    (ht : ¬ G.Statewise t) {z : I → ℝ} (hz : z ∈ W t) (hz' : z ∈ interior (D.box η t)) :
    ∃ u, Exterior D η W B u ∧ u t = z := by
  have ex (v : S) : ∃ w, (G.Statewise v → w = D.v v) ∧
      (¬ G.Statewise v → w ∈ W v ∧ w ∈ interior (D.box η v)) := by
    by_cases h : G.Statewise v
    · exact ⟨_,fun _ => rfl,fun hn => (hn h).elim⟩
    obtain ⟨y,hy⟩ := part_nonempty ((tw v).2 h)
    obtain ⟨w,hw,_,hw'⟩ := land.interior_label ((tw v).2 h) (subset_closure hy) Filter.univ_mem
    exact ⟨_,fun hs => (h hs).elim,fun _ => ⟨hw,hw'⟩⟩
  choose v hv using ex
  refine ⟨fun p => if p = t then z else v p,?_,by simp⟩
  intro p _
  by_cases he : p = t
  · subst p
    simp only [↓reduceIte]
    exact ⟨fun h => (ht h).elim,fun _ => ⟨hz,hz'⟩⟩
  simp only [he,↓reduceIte]
  exact hv p

theorem floor_iff : D.m s i = ceiling α η i ↔ α i = D.lo η s i := by
  unfold ceiling Data.lo
  constructor <;> intro h <;> linarith only [h]

variable [∀ s i, Nonempty (A s i)]
theorem Arrival.omitted (P : Arrival D η U α C J) (land : Landscape D η c V)
    (tu : LowerSets D η V a U α C) (tw : D.Tuple η V b W) (hab : a < b) (sub : U ≤ W)
    (pr : Pruned G D.m (ceiling α η) C J B H) (hs : s ∈ B) (hM : M ∈ J s)
    (keep : ∀ j, α j = D.lo η s j → β j = D.lo η s j)
    (hx : x ∈ rectangle M) (hd : d ∈ M i) (hn : d ∉ cut G D.m (ceiling α η) s M i) :
    ∃ u, Exterior D η W B u ∧ excess G B β u x i d < 0 := by
  have L := P.layer land.small.1
  have R := L.contact _ (pr.sub hs) _ hM
  have hm := D.floors.converges D.caps
  have ctrl := R.omitting_owner hm hd hn
  obtain ⟨z,hz⟩ := Classical.axiomOfChoice R.ne
  obtain ⟨he,t,hc,hout,ht,hl⟩ := pr.omission P.toNetwork L hm hs hM hz hd hn
  have heq : β i = α i := (keep i (floor_iff.mp he)).trans (floor_iff.mp he).symm
  obtain ⟨w,hw,hwi⟩ := (P.minima t hc).attain i
  have act := P.active t hc
  have h' := (tw t).2 act
  have hw' : w ∈ W t := part_mem_of_closure h'
    (through_below hab (tu.height t hc hw)) (closure_mono (sub t) hw)
  have hlo : D.lo η t i < w i := by
    unfold Data.lo
    unfold ceiling at hl
    linarith only [hwi,hl]
  obtain ⟨v,hv,low,hv'⟩ := land.decrease_label h' hw' hlo
  obtain ⟨u,hu,eq⟩ := exterior_at (B := B) land tw act hv hv'
  refine ⟨u,hu,?_⟩
  let f (t : S) := if t ∈ B then 0 else u t i - β i
  have hm' : (G.move s (Function.update z i d)).mean f = f t := by
    refine (Law.congr_support _ (g := fun _ => f t) ?_).trans (Law.const _ _)
    intro q hq
    rw [Law.mass_one_unique _ ht hq]
  change (transition G (Function.update x i (pointMass d))).mean f < 0
  rw [transition_mean]
  change (play i x d).mean (fun a => (G.move s a).mean f) < 0
  rw [← ctrl.baseline_eq hz hx,at_corner,hm']
  unfold f
  rw [ite_eq_right hout,eq,heq,← hwi]
  exact sub_neg.mpr low
end

end MathEconLib.GameTheory.Stochastic.Game.Guardian
end

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Phase.Switch.Offers
open Filter Topology Discounted Index Occupation Morse Finset Guardian

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s t : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {H R : Finset S} {w : I → ℝ} {n : S → ℝ}
variable {F : Phase D η c V a U n w H u W} {X Y E K C : Finset S}
variable {L : F.Switch R} {O : L.Offers} {M N : ∀ i, Finset (A s i)}
variable {α β : I → ℝ} {z : Joint A s}

/-! Replace the original lower member sets with the common sink. Both
lower rows can now be tested using the selected upper label sets, with
each row still compared against its own coordinate minima. -/
section
/-- Part of the certificate retained after restricting states and rows. -/
structure Piece (D : G.Data) (η : ℝ) (U : S → Set (I → ℝ)) (C : Finset S)
    (s : S) (M N : ∀ i, Finset (A s i)) (α : I → ℝ) : Prop where
  sub : ∀ i, N i ⊆ M i
  prepared : ∃ x, Allowed G D.m (ceiling α η) s N x
  tests : ∀ x, Allowed G D.m (ceiling α η) s N x → Strict D η U α C s N x

namespace Pair
variable (P : O.Pair X Y E K C)
include P

theorem pieces (hs : s ∈ C) (hM : M ∈ O.both X Y E K s)
    (hp : Minima (L.pos s) α) (hn : Minima (L.neg s) β) :
    ∃ (M₀ M₁ : ∀ i, Finset (A s i)),
      Piece D η U C s M M₀ β ∧ Piece D η U C s M M₁ α ∧
      (∀ i, O.row X Y E K s M i ⊆ M₀ i) ∧ (∀ i, O.row X Y E K s M i ⊆ M₁ i) ∧
      O.row X Y E K s M = if (G.switchRow s L.e M).highOne then M₀ else M₁ := by
  classical
  obtain ⟨B,hB,_,W₀,M₀,δ,h₀,r₀,e₀,same₀,hm₀,pre₀,test₀⟩ := P.left hs hM
  obtain ⟨T,hT,_,W₁,M₁,γ,h₁,r₁,e₁,same₁,hm₁,pre₁,test₁⟩ := P.right hs hM
  have neg (t) (ht : t ∈ C) : W₀ t = L.neg s := by
    rw [h₀.chose (P.cr ht),side,ite_eq_right
      (mem_sdiff.mp (P.ey (mem_inter.mp (P.sub ht)).1)).2]
    exact (P.same hs ht).1
  have pos (t) (ht : t ∈ C) : W₁ t = L.pos s := by
    rw [h₁.chose (P.cr ht),side,ite_eq_left
      (mem_sdiff.mp (P.ky (mem_inter.mp (P.sub ht)).2)).1]
    exact (P.same hs ht).2
  have hm₀' : Minima (W₀ s) β := (neg s hs).symm ▸ hn
  have hm₁' : Minima (W₁ s) α := (pos s hs).symm ▸ hp
  have eq₀ := hm₀.unique hm₀'
  have eq₁ := hm₁.unique hm₁'
  subst δ γ
  have active (t : S) (ht : t ∈ R) := F.unsolved _ (L.block.sub ht)
  obtain ⟨proj,_,z,hz⟩ := P.projection hs hM
  have corner (y : Joint A s) (hy : ∀ i, y i ∈ O.row X Y E K s M i) :
      (∀ i, y i ∈ M₀ i) ∧ ∀ i, y i ∈ M₁ i := by
    have mem : Sigma.mk s y ∈ O.retained X Y E K s M :=
      proj.symm ▸ (G.switch_acts _ _ _).mpr ⟨_,hy,rfl⟩
    obtain ⟨l,r⟩ := mem_inter.mp mem
    rw [e₀] at l
    rw [e₁] at r
    obtain ⟨v,hv,he⟩ := (G.switch_acts _ _ _).mp l
    obtain ⟨u,hu,he'⟩ := (G.switch_acts _ _ _).mp r
    have eq : v = y := eq_of_heq (Sigma.mk.inj he).2
    have eq' : u = y := eq_of_heq (Sigma.mk.inj he').2
    subst v u
    exact ⟨hv,hu⟩
  refine ⟨M₀,M₁,⟨r₀.sub,pre₀,?_⟩,⟨r₁.sub,pre₁,?_⟩,?_,?_,?_⟩
  · intro x hx i d hd
    exact (test₀ x hx).transfer F.land h₀.tuple h₀.subset
      (fun t ht => active t (P.er (hB ht))) P.active same₀
      (fun t ht => (neg _ ht).trans (neg _ hs).symm) hm₀' rfl hd
  · intro x hx i d hd
    exact (test₁ x hx).transfer F.land h₁.tuple h₁.subset
      (fun t ht => active t (P.kr (hT ht))) P.active same₁
      (fun t ht => (pos _ ht).trans (pos _ hs).symm) hm₁' rfl hd
  · intro i d hd
    simpa only [Function.update_self] using (corner _ (own_corner hz hd)).1 i
  · intro i d hd
    simpa only [Function.update_self] using (corner _ (own_corner hz hd)).2 i
  have h := (P.low hs hM).2
  split at h
  · rw [ite_eq_left (by assumption)]
    exact project_eq (h.trans e₀) ⟨z,(corner z hz).1⟩
  rw [ite_eq_right (by assumption)]
  exact project_eq (h.trans e₁) ⟨z,(corner z hz).2⟩

end Pair
end

/-! On the low restriction, take the smaller coordinate minimum for
each owner. A varying owner is free on the high side, hence every
allowed product on the low side also passes the high-side tests. -/
section
omit [∀ s i, Nonempty (A s i)] in
theorem Piece.glue {T : ∀ i, Finset (A s i)}
    (lo : Piece D η U C s M N β) (hi : Piece D η U C s M T α)
    (sub : ∀ i, N i ⊆ T i)
    (order : ∀ i, 1 < (M i).card → D.lo η s i < α i ∧ β i ≤ α i) :
    Piece D η U C s M N (fun i => min (α i) (β i)) := by
  let δ := fun i => min (α i) (β i)
  have he (k : I) (hk : 1 < (N k).card) : δ k = β k :=
    min_eq_right (order k (hk.trans_le (card_le_card (lo.sub k)))).2
  have eq (x : Mix A s) : Allowed G D.m (ceiling δ η) s N x ↔
      Allowed G D.m (ceiling β η) s N x := by
    constructor
    · intro h
      refine ⟨h.1,fun k hk ht i hne d => ?_⟩
      have hh := h.2 k hk (by rw [ceiling,he k hk]; exact ht) i hne d
      unfold reference ceiling at hh
      rw [he k hk] at hh
      exact hh
    intro h
    refine ⟨h.1,fun k hk ht i hne d => ?_⟩
    unfold reference ceiling at ht ⊢
    rw [he _ hk] at ht ⊢
    exact h.2 _ hk ht _ hne _
  obtain ⟨x,hx⟩ := lo.prepared
  refine ⟨lo.sub,⟨x,(eq x).mpr hx⟩,?_⟩
  intro y hy i d hd
  by_cases hab : β i ≤ α i
  · obtain ⟨u,hu,low⟩ := lo.tests y ((eq y).mp hy) i d hd
    exact ⟨u,hu,by simpa only [excess,min_eq_right hab] using low⟩
  have hhi : Allowed G D.m (ceiling α η) s T y := by
    refine ⟨fun i d h => sub i (hy.1 i d h),?_⟩
    intro k hv ht
    exact ((order _ (hv.trans_le (card_le_card (hi.sub k)))).1.ne
      (floor_iff.mp ht).symm).elim
  have hd' : d ∉ T i := by
    intro h
    obtain ⟨a,ha⟩ := (y i).some_mass
    have mem := hy.1 i a ha
    exact hab (order i (one_lt_card.mpr
      ⟨d,hi.sub i h,a,lo.sub i mem,fun e => hd (e.symm ▸ mem)⟩)).2
  obtain ⟨u,hu,low⟩ := hi.tests y hhi i d hd'
  exact ⟨u,hu,by simpa only [excess,min_eq_left (le_of_not_ge hab)] using low⟩

namespace Pair
variable (P : O.Pair X Y E K C)
include P

theorem glued (hs : s ∈ C) (hM : M ∈ O.both X Y E K s)
    (hp : Minima (L.pos s) α) (hn : Minima (L.neg s) β) :
    Piece D η U C s M (O.row X Y E K s M) (fun i => min (α i) (β i)) := by
  obtain ⟨M₀,M₁,l,r,sl,sr,eq⟩ := P.pieces hs hM hp hn
  obtain ⟨_,sub,z,hz⟩ := P.projection hs hM
  have same := P.same hs (P.chosen hs hM hz).1
  have order (k : I) (hk : 1 < (M k).card) :=
    L.ordered (P.cr hs) (P.member hs hM) hk (fun i => sub i (hz i)) same.2 same.1 hp hn
  split at eq
  next h =>
    rw [eq] at sr ⊢
    refine l.glue r sr ?_
    intro k hk
    have ht := (L.better (P.cr hs) (P.member hs hM) hk).mp h
    obtain ⟨he,hl⟩ := (order k hk).2.1 ht
    rw [he]
    exact ⟨(order k hk).1,hl.le⟩
  next h =>
    rw [eq] at sl ⊢
    rw [show (fun i => min (α i) (β i)) = (fun i => min (β i) (α i)) from
      funext fun _ => min_comm _ _]
    refine r.glue l sl ?_
    intro k hk
    have ht : L.e k < 0 :=
      lt_of_le_of_ne (le_of_not_gt (mt (L.better (P.cr hs) (P.member hs hM) hk).mpr h))
        ((P.top hs hM).varies k hk)
    obtain ⟨he,hl⟩ := (order k hk).2.2 ht
    rw [he]
    exact ⟨(order k hk).1,hl.le⟩

end Pair
end

end MathEconLib.GameTheory.Stochastic.Game.Phase.Switch.Offers
end
