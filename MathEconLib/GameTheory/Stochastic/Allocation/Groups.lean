/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Allocation.Basic
public import MathEconLib.GameTheory.Stochastic.RectangleData
public import MathEconLib.ForMathlib.Combinatorics.RestrictedRows

/-!
# Allocation Groups

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Filter Topology Discounted Index Occupation Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]

/-! Local index contributions from a finite family of disjoint strict rectangles. -/
section
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}
variable {Q : Set (S → I → ℝ)}
variable {M : ∀ i, Finset (A s i)} {J K : Finset (∀ i, Finset (A s i))}

/-- All best responses on the rectangle are internal. -/
def confines (G : Game A) (s : S) (M : ∀ i, Finset (A s i)) (u : S → I → ℝ) : Prop :=
  ∀ x ∈ rectangle M, ∀ i d, (∀ b, G.ordinary s u x i b ≤ G.ordinary s u x i d) → d ∈ M i

/-- The equilibrium group attached to this rectangle. -/
def group (G : Game A) (s : S) (M : ∀ i, Finset (A s i)) (u : S → I → ℝ) :=
  eqSet (G.ordinary s u) ∩ rectangle M

/-- Union of a finite collection of equilibrium groups. -/
def groups (G : Game A) (s : S) (J : Finset (∀ i, Finset (A s i))) (u : S → I → ℝ) :
    Set (Mix A s) := {x | ∃ M ∈ J, x ∈ G.group s M u}

omit [∀ s i, Nonempty (A s i)] in
theorem confines.eventually (h : G.confines s M u) :
    ∀ᶠ v in 𝓝 u, G.confines s M v := by
  let bad (i : I) (d : A s i) : Set ((S → I → ℝ) × Mix A s) :=
    ⋂ b, {q | G.ordinary s q.1 q.2 i b ≤ G.ordinary s q.1 q.2 i d}
  have closed (i : I) (d : A s i) : IsClosed (bad i d) := by
    have hc := (continuous_apply i).comp (G.continuous_ordinary s)
    exact isClosed_iInter fun b => isClosed_le ((continuous_apply b).comp hc)
      ((continuous_apply d).comp hc)
  let T := ⋃ i, ⋃ d ∉ M i, bad i d
  have ht : IsClosed T := isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun d =>
    isClosed_iUnion_of_finite fun _ => closed i d
  have he : ∀ᶠ v in 𝓝 u, ∀ x ∈ rectangle M, (v,x) ∉ T := by
    refine (rectangle_closed M).isCompact.eventually_forall_of_forall_eventually
      (P := fun v x => (v,x) ∉ T) ?_
    intro x hx
    refine ht.isOpen_compl.mem_nhds ?_
    simp only [Set.mem_compl_iff,T,bad,Set.mem_iUnion,Set.mem_iInter,Set.mem_ofPred_eq]
    exact fun ⟨i,d,hn,hd⟩ => hn (h _ hx i d hd)
  filter_upwards [he] with v hv x hx i d hd
  by_contra hn
  apply hv x hx
  simp only [T,bad,Set.mem_iUnion,Set.mem_iInter,Set.mem_ofPred_eq]
  exact ⟨i,d,hn,hd⟩

theorem piece_group (h : ∀ v ∈ Q, G.confines s M v) : G.Piece s Q (G.group s M) where
  sub _ _ _ hx := hx.1
  closed := by
    intro P _ w hw _
    have hc : Continuous (fun q : P × Mix A s => (w q.1,q.2)) :=
      (hw.comp continuous_fst).prodMk continuous_snd
    exact ((G.isClosed_ordinary s).preimage hc).inter ((rectangle_closed M).preimage continuous_snd)
  other := by
    intro P _ w hw hm
    have hc : Continuous (fun q : P × Mix A s => (w q.1,q.2)) :=
      (hw.comp continuous_fst).prodMk continuous_snd
    have hg := (G.continuous_ordinary s).comp hc
    simp only [Function.comp_def] at hg
    have eq : {q : P × Mix A s | q.2 ∈ G.rest s (G.group s M) (w q.1)} =
        {q : P × Mix A s | q.2 ∈ eqSet (G.ordinary s (w q.1)) \ rectangle M} := by
      ext q
      exact ⟨fun hx => ⟨hx.1,fun hy => hx.2 ⟨hx.1,hy⟩⟩,fun hx => ⟨hx.1,fun hy => hx.2 hy.2⟩⟩
    rw [eq]
    exact rectangle_complement (F := fun p => G.ordinary s (w p)) hg (fun p => h _ (hm p))

omit [∀ s i, Nonempty (A s i)] in
theorem groups_empty (G : Game A) (s : S) : G.groups s ∅ = fun _ => ∅ := by
  ext u x
  simp [groups]

omit [∀ s i, Nonempty (A s i)] in
theorem groups_insert (G : Game A) (M : ∀ i, Finset (A s i)) (J : Finset (∀ i, Finset (A s i))) :
    G.groups s (insert M J) = fun v => G.group s M v ∪ G.groups s J v := by
  ext u x
  simp [groups]

theorem piece_groups (h : ∀ v ∈ Q, ∀ M ∈ J, G.confines s M v) :
    G.Piece s Q (G.groups s J) := by
  induction J using Finset.induction_on with
  | empty => rw [groups_empty]; exact Piece.empty _ _ _
  | @insert M J _ ih =>
    rw [groups_insert]
    exact (piece_group (fun _ hv => h _ hv _ (Finset.mem_insert_self M J))).union
      (ih fun _ hv _ hm => h _ hv _ (Finset.mem_insert_of_mem hm))

theorem groups_index (h : ∀ M ∈ J, G.confines s M u)
    (hd : ∀ M ∈ J, ∀ N ∈ J, M ≠ N → Disjoint (rectangle M) (rectangle N))
    (hi : ∀ M ∈ J, ind (G.ordinary s u) (G.group s M u) = 1) :
    ind (G.ordinary s u) (G.groups s J u) = (J.card : ℝ) := by
  induction J using Finset.induction_on with
  | empty => rw [groups_empty,ind_empty (G.ordinary_continuous s u)]; simp
  | @insert M J hm ih =>
    have hM := Finset.mem_insert_self M J
    have hJ : J ⊆ insert M J := Finset.subset_insert M J
    have hc : ∀ v ∈ ({u} : Set _), ∀ N ∈ insert M J, G.confines s N v := by
      rintro v rfl
      exact h
    have hs : u ∈ ({u} : Set _) := rfl
    have h₁ := (piece_group (fun _ hv => hc _ hv _ hM)).isolated hs
    have h₂ := (piece_groups (J := J) (fun _ hv _ hh => hc _ hv _ (hJ hh))).isolated hs
    have dis : Disjoint (G.group s M u) (G.groups s J u) := by
      refine Set.disjoint_left.mpr ?_
      rintro x hx ⟨N,hN,hn⟩
      exact Set.disjoint_left.mp (hd M hM N (hJ hN) (fun he => hm (he.symm ▸ hN))) hx.2 hn.2
    rw [groups_insert,ind_union (G.ordinary_continuous s u) h₁ h₂ dis,hi M hM,
      ih (fun _ hn => h _ (hJ hn)) (fun _ hn _ ho => hd _ (hJ hn) _ (hJ ho))
        (fun _ hn => hi _ (hJ hn)),Finset.card_insert_of_notMem hm,Nat.cast_succ,add_comm]
end

/-! The two sides of a saddle get a constant non-top offset and the
number of disjoint top rectangles directed to that side. -/
section
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}
variable {M : ∀ i, Finset (A s i)} {J K : Finset (∀ i, Finset (A s i))}
variable {H R : Finset S} {w e : I → ℝ} {B : Block D η c V H R a w u}

namespace Block

omit [∀ s i, Nonempty (A s i)] in
theorem Rect.confined (h : B.Rect s e M) : G.confines s M u :=
  fun x hx i d => (h.best x hx i d).mpr

theorem Rect.one (h : B.Rect s e M) : ind (G.ordinary s u) (G.group s M u) = 1 := by
  obtain ⟨hi,hv⟩ := rectangle_index (G.ordinary_continuous s u) h.ne h.best
  rw [group, Set.inter_eq_self_of_subset_right hi.1,hv]

omit [∀ s i, Nonempty (A s i)] in
theorem Family.strict (h : B.Family s e J) :
    ∀ x ∈ G.rest s (G.groups s J) u, V s (G.output u x) < a := by
  intro x hx
  have hh := B.land.potential.closed B.land.small.1.le B.land.small.2.le B.inputs hx.1
    B.height B.toPending.inputs_le
  refine lt_of_le_of_ne hh.1 fun he => ?_
  obtain ⟨M,hm,hx'⟩ := (h.2.2 x hx.1).mp he
  exact hx.2 ⟨M,hm,hx.1,hx'⟩

theorem Family.neighborhood (h : B.Family s e J) :
    ∃ Q : Set (S → I → ℝ), u ∈ Q ∧
      (∀ᶠ v in 𝓝 u, D.Inputs η v → v ∈ Q) ∧
      (∀ v ∈ Q, ∀ M ∈ J, G.confines s M v) ∧
      (∀ v ∈ Q, ∀ M ∈ J, ind (G.ordinary s v) (G.group s M v) = 1) ∧
      (∀ v ∈ Q, ∀ x ∈ G.rest s (G.groups s J) v, G.output v x ∈
        below (V s) (D.lo η s) (G.high s) a) := by
  let Z := {v | ∀ M ∈ J, G.confines s M v}
  have hu : u ∈ Z := fun _ hm => (h.1 _ hm).confined
  have hz : ∀ᶠ v in 𝓝 u, v ∈ Z :=
    (eventually_all_finset J).mpr fun _ hm => (h.1 _ hm).confined.eventually
  have hp := piece_groups (Q := Z) (J := J) (G := G) (s := s) (fun _ hv => hv)
  have he : ∀ᶠ v in 𝓝 u, ∀ M ∈ J, v ∈ Z → ind (G.ordinary s v) (G.group s M v) = 1 := by
    refine (eventually_all_finset J).mpr fun M hm => ?_
    have ht := piece_group (Q := Z) (M := M) (G := G) (s := s) (fun _ hv => hv M hm)
    filter_upwards [ht.stable hu] with v hv hv'
    exact (hv hv').trans (h.1 _ hm).one
  let Q := {v | v ∈ Z ∧ D.Inputs η v ∧ (∀ M ∈ J, ind (G.ordinary s v) (G.group s M v) = 1) ∧
    ∀ x ∈ G.rest s (G.groups s J) v, V s (G.output v x) < a}
  refine ⟨Q,⟨hu,B.inputs,fun M hm => (h.1 _ hm).one,h.strict⟩,?_,fun _ hv => hv.1,
    fun _ hv => hv.2.2.1,fun v hv x hx => ?_⟩
  · filter_upwards [hz,he,hp.compl.strict hu (B.land.potential.smooth s).continuous h.strict]
      with v hv hi hl hw
    exact ⟨hv,hw,fun M hm => hi M hm hv,hl hv⟩
  exact ⟨D.box_eq η s ▸ hv.2.1.output B.land.small.1.le hx.1,hv.2.2.2 _ hx⟩

/-- The non-top part splits by incoming label, while every top group counts once. -/
theorem Family.allocated (h : B.Family s e J)
    (hc : C ∈ parts (below (V s) (D.lo η s) (G.high s) a))
    (hl : L ∈ parts (below (V s) (D.lo η s) (G.high s) a))
    (hne : C ≠ L) (hw : w ∈ closure C) :
    ∃ p : ℝ, ∀ᶠ v in 𝓝 u, D.Inputs η v → ∀ K ⊆ J,
      (∀ M ∈ J, ∀ x ∈ G.group s M v, G.output v x ∈ if M ∈ K then C else L) →
      G.allocation s v C = p + (K.card : ℝ) ∧
      G.allocation s v L = G.allocation s u (closure C ∪ closure L) - (p + (K.card : ℝ)) := by
  obtain ⟨Q,hq,hn,hf,hi,ho⟩ := h.neighborhood
  let W := G.rest s (G.groups s J)
  let Y (C : Set (I → ℝ)) (v : S → I → ℝ) : Set (Mix A s) :=
    W v ∩ (fun x : Mix A s => G.output v x) ⁻¹' C
  have hp : G.Piece s Q W := (piece_groups hf).compl
  have pc : G.Piece s Q (Y C) := hp.cut (B.land.potential.smooth s).continuous hc ho
  have pl : G.Piece s Q (Y L) := hp.cut (B.land.potential.smooth s).continuous hl ho
  have dis (v) : Disjoint (Y C v) (Y L v) :=
    Set.disjoint_left.mpr fun _ hx hy => hne (part_eq_of_meet hc hl hx.2 hy.2)
  have dg (v) (A : Set (I → ℝ)) (K) (hk : K ⊆ J) : Disjoint (Y A v) (G.groups s K v) := by
    refine Set.disjoint_left.mpr ?_
    rintro x hx ⟨M,hm,hx'⟩
    exact hx.1.2 ⟨M,hk hm,hx'⟩
  have pg (K) (hk : K ⊆ J) : G.Piece s Q (G.groups s K) :=
    piece_groups (fun _ hv M hm => hf _ hv M (hk hm))
  have sg (v) (hv : v ∈ Q) (K) (hk : K ⊆ J) :
      ind (G.ordinary s v) (G.groups s K v) = (K.card : ℝ) :=
    groups_index (fun M hm => hf _ hv M (hk hm))
      (fun M hm N hn => h.2.1 M (hk hm) N (hk hn)) (fun M hm => hi _ hv M (hk hm))
  have eq : G.selected s u (closure C ∪ closure L) = (Y C u ∪ Y L u) ∪ G.groups s J u := by
    ext x
    constructor
    · intro hx
      by_cases hg : x ∈ G.groups s J u
      · exact Or.inr hg
      have hy : x ∈ W u := ⟨hx.1,hg⟩
      rcases hx.2 with hc' | hl'
      · exact Or.inl (Or.inl ⟨hy, part_mem_of_closure hc (ho _ hq x hy) hc'⟩)
      exact Or.inl (Or.inr ⟨hy,part_mem_of_closure hl (ho _ hq x hy) hl'⟩)
    rintro ((hx | hx) | ⟨M,hm,hx⟩)
    · exact ⟨hx.1.1,Or.inl (subset_closure hx.2)⟩
    · exact ⟨hx.1.1,Or.inr (subset_closure hx.2)⟩
    have stay := ((h.1 M hm).play _ hx.2).1
    have he : G.output u x = w := by
      funext i
      exact ((transition G x).congr_support (f := fun t => u t i) (g := fun _ => w i)
        (fun t ht => by rw [B.fixed t (B.sub (stay t ht))])).trans ((transition G x).const _)
    exact ⟨hx.1,Or.inl (he.symm ▸ hw)⟩
  let p := ind (G.ordinary s u) (Y C u)
  let q := ind (G.ordinary s u) (Y L u)
  have total : G.allocation s u (closure C ∪ closure L) = p + q + (J.card : ℝ) := by
    rw [allocation,eq,ind_union (G.ordinary_continuous s u) ((pc.union pl).isolated hq)
      ((pg J subset_rfl).isolated hq) (Disjoint.union_left (dg _ C J subset_rfl)
        (dg _ L J subset_rfl)),ind_union (G.ordinary_continuous s u)
      (pc.isolated hq) (pl.isolated hq) (dis u),sg _ hq _ subset_rfl]
  refine ⟨p,?_⟩
  filter_upwards [hn,pc.stable hq,pl.stable hq] with v hv hpc hpl hv' K hk ht
  have hm := hv hv'
  have side {M x} (hh : M ∈ J) (hx : x ∈ G.group s M v) :
      (G.output v x ∈ C ↔ M ∈ K) ∧ (G.output v x ∈ L ↔ M ∉ K) := by
    have hh' := ht _ hh _ hx
    by_cases hmk : M ∈ K
    · simp [hmk] at hh' ⊢
      exact ⟨hh',fun hh'' => hne (part_eq_of_meet hc hl hh' hh'')⟩
    simp [hmk] at hh' ⊢
    exact ⟨fun hh'' => hne (part_eq_of_meet hc hl hh'' hh'),hh'⟩
  -- Separate the fixed part of the index from the moving rectangles.
  have alloc (A : Set (I → ℝ)) (F) (hF : F ⊆ J) (pa : G.Piece s Q (Y A))
      (hs : ∀ M ∈ J, ∀ x ∈ G.group s M v, G.output v x ∈ A ↔ M ∈ F) :
      G.allocation s v A = ind (G.ordinary s v) (Y A v) + (F.card : ℝ) := by
    have hg : G.selected s v A = Y A v ∪ G.groups s F v := by
      ext x
      constructor
      · intro hx
        by_cases hmem : x ∈ G.groups s J v
        · obtain ⟨M,hh,hy⟩ := hmem
          exact Or.inr ⟨M,(hs _ hh _ hy).mp hx.2,hy⟩
        exact Or.inl ⟨⟨hx.1,hmem⟩,hx.2⟩
      rintro (hx | ⟨M,hh,hy⟩)
      · exact ⟨hx.1.1,hx.2⟩
      exact ⟨hy.1,(hs _ (hF hh) _ hy).mpr hh⟩
    rw [allocation,hg,ind_union (G.ordinary_continuous s v) (pa.isolated hm)
      ((pg F hF).isolated hm) (dg _ A F hF),sg _ hm F hF]
  rw [alloc C K hk pc (fun _ hh _ hx => (side hh hx).1),hpc hm,
    alloc L (J \ K) Finset.sdiff_subset pl (fun M hh _ hx => by
      simp only [Finset.mem_sdiff,hh,true_and]; exact (side hh hx).2),
    hpl hm,total,Finset.card_sdiff_of_subset hk,Nat.cast_sub (Finset.card_le_card hk)]
  change p + _ = _ ∧ q + _ = _
  constructor
  · rfl
  · ring

end Block
end

/-! Encoding a top rectangle as a switch. Joint actions carry the tag of their source
state, giving a common finite action type for the switching system. -/
section
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}
variable {M : ∀ i, Finset (A s i)} {J K : Finset (∀ i, Finset (A s i))}
variable {H R X : Finset S} {w e z₁ z₀ : I → ℝ} {B : Block D η c V H R a w u}
variable {x : Mix A s}

/-- Successor assigned to a state and action pair. -/
def destination (G : Game A) (p : Σ t, Joint A t) : S :=
  if h : ∃ t, (G.move p.1 p.2).mass t = 1 then h.choose else p.1

/-- Row of destinations associated with a critical action rectangle. -/
def switchRow (G : Game A) (s : S) (e : I → ℝ) (M : ∀ i, Finset (A s i)) :
    Switching.Row S (Σ t, Joint A t) where
  acts := (Finset.univ.filter (fun a : Joint A s => ∀ i, a i ∈ M i)).image (Sigma.mk s)
  target := G.destination
  highOne := decide (∃ i, 1 < (M i).card ∧ 0 < e i)

theorem switch_acts (G : Game A) (s : S) (e : I → ℝ) (M : ∀ i, Finset (A s i))
    {p : Σ t, Joint A t} :
    p ∈ (G.switchRow s e M).acts ↔ ∃ z : Joint A s, (∀ i, z i ∈ M i) ∧ Sigma.mk s z = p := by
  simp [switchRow]

theorem switch_high (G : Game A) (s : S) (e : I → ℝ) (M : ∀ i, Finset (A s i)) :
    (G.switchRow s e M).highOne = true ↔ ∃ i, 1 < (M i).card ∧ 0 < e i := by
  simp [switchRow]

namespace Block.Rect

theorem deterministic (r : B.Rect s e M) {z : Joint A s} (hz : ∀ i, z i ∈ M i) :
    G.destination ⟨s,z⟩ ∈ R ∧ (G.move s z).mass (G.destination ⟨s,z⟩) = 1 := by
  obtain ⟨t,ht,he⟩ := r.targets z hz
  have hn : ∃ t, (G.move s z).mass t = 1 := ⟨_,he⟩
  have hh : (G.move s z).mass (G.destination ⟨s,z⟩) = 1 := by
    unfold destination
    rw [dite_eq_left hn]
    exact hn.choose_spec
  exact ⟨(Law.mass_one_unique _ he (hh.symm ▸ zero_lt_one)).symm ▸ ht,hh⟩

theorem target_mem (r : B.Rect s e M) {p : Σ t, Joint A t}
    (hp : p ∈ (G.switchRow s e M).acts) : G.destination p ∈ R := by
  obtain ⟨z,hz,rfl⟩ := (G.switch_acts s e M).mp hp
  exact (r.deterministic hz).1

theorem corner_score (r : B.Rect s e M) (hx : x ∈ rectangle M)
    {i : I} (hi : 1 < (M i).card) {z : Joint A s} (hz : ∀ j, z j ∈ M j)
    (v : S → I → ℝ) :
    G.ordinary s v x i (z i) = v (G.destination ⟨s,z⟩) i := by
  unfold ordinary
  refine ((Discounted.play i x (z i)).congr_support
    (g := fun _ => v (G.destination ⟨s,z⟩) i) ?_).trans (Law.const _ _)
  intro y hy
  have he : y = z := by
    funext j
    have hh := supported_coord (x := Function.update x i (pointMass (z i))) hy j
    by_cases hj : j = i
    · subst j
      by_contra hn
      simp [pointMass,hn] at hh
    rw [Function.update_of_ne hj] at hh
    by_contra hn
    exact hj (r.unique j i (Finset.one_lt_card.mpr ⟨_,hx j _ hh,_,hz j,hn⟩) hi)
  subst y
  refine ((G.move s z).congr_support (g := fun _ => v (G.destination ⟨s,z⟩) i) ?_).trans
    (Law.const _ _)
  intro t ht
  rw [Law.mass_one_unique _ (r.deterministic hz).2 ht]

/-- Every supported corner is sent to the preferred color, if attainable.
A different corner changes the action of the unique varying player. -/
theorem preferred (r : B.Rect s e M) (hx : x ∈ G.group s M v)
    (hv : ∀ t ∈ R, v t = if t ∈ X then z₁ else z₀)
    (hz : ∀ i, (z₁ i < z₀ i ↔ e i < 0) ∧ (z₀ i < z₁ i ↔ 0 < e i))
    {y : Joint A s} (hy : 0 < (joint x).mass y) {p : Σ t, Joint A t}
    (hp : p ∈ (G.switchRow s e M).acts)
    (better : G.destination p ∈ X ↔ (G.switchRow s e M).highOne = true) :
    G.destination ⟨s,y⟩ ∈ X ↔ (G.switchRow s e M).highOne = true := by
  have hmy : ∀ j, y j ∈ M j := fun j => hx.2 _ _ (supported_coord hy j)
  obtain ⟨z,hmz,rfl⟩ := (G.switch_acts s e M).mp hp
  by_cases he : y = z
  · subst y; exact better
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  have hc : 1 < (M i).card := Finset.one_lt_card.mpr ⟨_,hmy i,_,hmz i,hi⟩
  have hb := hx.1 i (y i) (supported_coord hy i) (z i)
  rw [r.corner_score hx.2 hc hmz, r.corner_score hx.2 hc hmy,
    hv _ (r.deterministic hmz).1, hv _ (r.deterministic hmy).1] at hb
  rcases lt_or_gt_of_ne (r.varies i hc) with hn | hn
  · have hh : (G.switchRow s e M).highOne ≠ true := by
      rw [ne_eq, G.switch_high]
      rintro ⟨j,hj,hpos⟩
      exact hn.not_ge ((r.unique j i hj hc) ▸ hpos.le)
    have hno := mt better.mp hh
    simp only [hno,↓reduceIte] at hb
    exact ⟨fun hy' => by rw [ite_eq_left hy'] at hb; exact ((hz i).1.mpr hn).not_ge hb |>.elim,
      fun h => (hh h).elim⟩
  have hh := (G.switch_high s e M).mpr ⟨i,hc,hn⟩
  rw [ite_eq_left (better.mpr hh)] at hb
  refine ⟨fun _ => hh,fun _ => ?_⟩
  by_contra hno
  rw [ite_eq_right hno] at hb
  exact ((hz i).2.mpr hn).not_ge hb

theorem color (r : B.Rect s e M) (hx : x ∈ G.group s M v)
    (hv : ∀ t ∈ R, v t = if t ∈ X then z₁ else z₀)
    (hz : ∀ i, (z₁ i < z₀ i ↔ e i < 0) ∧ (z₀ i < z₁ i ↔ 0 < e i))
    {y : Joint A s} (hy : 0 < (joint x).mass y) :
    G.destination ⟨s,y⟩ ∈ X ↔ (G.switchRow s e M).One X := by
  have hmy : Sigma.mk s y ∈ (G.switchRow s e M).acts :=
    (G.switch_acts _ _ _).mpr ⟨_,fun j => hx.2 _ _ (supported_coord hy j),rfl⟩
  unfold Switching.Row.One
  split
  · next hh =>
    refine ⟨fun ht => ⟨_,hmy,ht⟩,?_⟩
    rintro ⟨p,hp,ht⟩
    exact (r.preferred hx hv hz hy hp (iff_of_true ht hh)).mpr hh
  · next hh =>
    refine ⟨fun ht p hp => ?_,fun h => h _ hmy⟩
    by_contra hn
    exact hh ((r.preferred hx hv hz hy hp (iff_of_false hn hh)).mp ht)

theorem output (r : B.Rect s e M) (hx : x ∈ G.group s M v)
    (hv : ∀ t ∈ R, v t = if t ∈ X then z₁ else z₀)
    (hz : ∀ i, (z₁ i < z₀ i ↔ e i < 0) ∧ (z₀ i < z₁ i ↔ 0 < e i)) :
    G.output v x = if (G.switchRow s e M).One X then z₁ else z₀ := by
  funext i
  rw [Game.output,transition_mean]
  refine ((joint x).congr_support (g := fun _ =>
    (if (G.switchRow s e M).One X then z₁ else z₀) i) ?_).trans (Law.const _ _)
  intro y hy
  have hh := r.deterministic (z := y) (fun j => hx.2 _ _ (supported_coord hy j))
  refine ((G.move s y).congr_support (g := fun _ =>
    (if (G.switchRow s e M).One X then z₁ else z₀) i) ?_).trans (Law.const _ _)
  intro t ht
  rw [Law.mass_one_unique _ hh.2 ht,hv _ hh.1]
  simp only [r.color hx hv hz hy]

end Block.Rect
end

end MathEconLib.GameTheory.Stochastic.Game
end
