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

/-! Compute the two indices at the saddle. Each rectangle can be assigned
in advance to either branch. Only a pointwise check at the saddle is needed
to transfer that count to the perturbed game. -/
section
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}
variable {M : ∀ i, Finset (A s i)} {J K : Finset (∀ i, Finset (A s i))}
variable {H R : Finset S} {w e : I → ℝ} {B : Block D η c V H R a w u}

/-- Equilibria supported on the given action rectangle. -/
def group (G : Game A) (s : S) (M : ∀ i, Finset (A s i)) (u : S → I → ℝ) :=
  eqSet (G.ordinary s u) ∩ rectangle M

namespace Block

/-- Count the equilibria strictly on side C together with the rectangles assigned to it. -/
def assigned (G : Game A) (s : S) (K : Finset (∀ i, Finset (A s i)))
    (u : S → I → ℝ) (C : Set (I → ℝ)) : Set (Mix A s) :=
  {x | x ∈ eqSet (G.ordinary s u) ∧ (G.output u x ∈ C ∨ ∃ M ∈ K, x ∈ rectangle M)}

omit [∀ s i, Nonempty (A s i)] in
theorem Family.below_of_not_top (h : B.Family s e J) {x : Mix A s}
    (hx : x ∈ eqSet (G.ordinary s u)) (hn : ¬ ∃ M ∈ J, x ∈ rectangle M) :
    G.output u x ∈ below (V s) (D.lo η s) (G.high s) a := by
  have hh := B.land.potential.closed B.land.small.1.le B.land.small.2.le B.inputs hx
    B.height B.toPending.inputs_le
  exact ⟨D.box_eq η s ▸ B.inputs.output B.land.small.1.le hx,
    lt_of_le_of_ne hh.1 (mt (h.2.2 x hx).mp hn)⟩

/-- The count made at the saddle works whenever the perturbation realizes
the assignment. There is no need to continue individual equilibria. -/
theorem Family.stable (h : B.Family s e J)
    (hc : C ∈ parts (below (V s) (D.lo η s) (G.high s) a)) (hk : K ⊆ J) :
    Isolated (G.ordinary s u) (assigned G s K u C) ∧
    ∀ᶠ v in 𝓝 u, D.Inputs η v →
      (∀ M ∈ J, ∀ x ∈ G.group s M v, G.output v x ∈ C ↔ M ∈ K) →
      G.allocation s v C = ind (G.ordinary s u) (assigned G s K u C) := by
  let E (v) := D.Inputs η v ∧ ∀ M ∈ J, ∀ x ∈ G.group s M v, G.output v x ∈ C → M ∈ K
  have hu : E u := by
    refine ⟨B.inputs, fun M hm x hx hy => ?_⟩
    exact ((part_subset hc hy).2.ne ((h.2.2 x hx.1).mpr ⟨M,hm,hx.2⟩)).elim
  have tag {v M x} (hv : E v) (hm : M ∈ J) (hx : x ∈ G.group s M v) :
      x ∈ assigned G s K v C ↔ M ∈ K := by
    refine ⟨fun hy => ?_, fun hh => ⟨hx.1,Or.inr ⟨M,hh,hx.2⟩⟩⟩
    rcases hy.2 with hy | ⟨N,hn,hy⟩
    · exact hv.2 _ hm _ hx hy
    by_contra hh
    exact Set.disjoint_left.mp (h.2.1 M hm N (hk hn) (fun he => hh (he ▸ hn))) hx.2 hy
  have keep : Isolated (G.ordinary s u) (assigned G s K u C) ∧
      ∀ᶠ v in 𝓝 u, E v → ind (G.ordinary s v) (assigned G s K v C) =
        ind (G.ordinary s u) (assigned G s K u C) := by
    refine ind_local (G := G.ordinary s) (B := fun v => assigned G s K v C)
      (G.continuous_ordinary s) (fun _ _ hx => hx.1) hu ?_
    intro x hx
    by_cases top : ∃ M ∈ J, x ∈ rectangle M
    · obtain ⟨M,hm,hx'⟩ := top
      filter_upwards [eventually_rectangle (F := G.ordinary s) (p := u) (x := x) (D := M)
        (G.continuous_ordinary s) (fun i d => ((h.1 M hm).best _ hx' i d).mpr)] with q hq hv he
      exact (tag hv hm ⟨he,hq he⟩).trans (tag hu hm ⟨hx,hx'⟩).symm
    have closed : IsClosed {y | ∃ M ∈ K, y ∈ rectangle M} := by
      rw [show {y | ∃ M ∈ K, y ∈ rectangle M} = ⋃ M ∈ K, rectangle M by ext; simp]
      exact isClosed_biUnion_finset fun M _ => rectangle_closed M
    have hn : ¬ ∃ M ∈ K, x ∈ rectangle M := fun ⟨M,hm,hy⟩ => top ⟨M,hk hm,hy⟩
    filter_upwards [(continuous_snd.tendsto (u,x)).eventually (closed.isOpen_compl.mem_nhds hn),
      (G.continuous_output s).continuousAt.eventually (eventually_mem_part_iff
        (B.land.potential.smooth s).continuous hc (h.below_of_not_top hx top))] with q hq ho hv he
    exact and_congr (iff_of_true he hx) (or_congr
      (ho (D.box_eq η s ▸ hv.1.output B.land.small.1.le he)) (iff_of_false hq hn))
  refine ⟨keep.1, ?_⟩
  filter_upwards [keep.2] with v hv hi side
  have eq : G.selected s v C = assigned G s K v C := by
    ext x
    exact ⟨fun hx => ⟨hx.1, Or.inl hx.2⟩, fun hx => ⟨hx.1, hx.2.elim id
      (fun ⟨M,hm,hy⟩ => (side M (hk hm) x ⟨hx.1,hy⟩).mpr hm)⟩⟩
  rw [allocation,eq]
  exact hv ⟨hi, fun M hm x hx => (side M hm x hx).mp⟩

/-- Add the unit indices of the assigned rectangles in the original game. -/
theorem Family.count (h : B.Family s e J)
    (hc : C ∈ parts (below (V s) (D.lo η s) (G.high s) a)) (hk : K ⊆ J) :
    ind (G.ordinary s u) (assigned G s K u C) = G.allocation s u C + K.card := by
  induction K using Finset.induction_on with
  | empty => simp [assigned, allocation, selected]
  | @insert M K hm ih =>
    have hM := hk (Finset.mem_insert_self M K)
    have hK : K ⊆ J := (Finset.subset_insert M K).trans hk
    obtain ⟨iso,one⟩ := rectangle_index (G.ordinary_continuous s u) (h.1 M hM).ne (h.1 M hM).best
    have eq : assigned G s (insert M K) u C = assigned G s K u C ∪ rectangle M := by
      ext x
      simp only [assigned, Set.mem_ofPred_eq, Finset.exists_mem_insert, Set.mem_union]
      by_cases hx : x ∈ rectangle M
      · simp [hx,iso.1 hx]
      simp [hx]
    have dis : Disjoint (assigned G s K u C) (rectangle M) := by
      refine Set.disjoint_left.mpr fun x hx hy => ?_
      rcases hx.2 with hz | ⟨N,hn,hz⟩
      · exact (part_subset hc hz).2.ne ((h.2.2 _ hx.1).mpr ⟨M,hM,hy⟩)
      exact Set.disjoint_left.mp (h.2.1 M hM N (hK hn) (fun he => hm (he ▸ hn))) hy hz
    rw [eq, ind_union (G.ordinary_continuous s u) (h.stable hc hK).1 iso dis, ih hK, one,
      Finset.card_insert_of_notMem hm, Nat.cast_succ, add_assoc]

/-- The two branch counts exhaust the old component. -/
theorem Family.allocated (h : B.Family s e J)
    (hc : C ∈ parts (below (V s) (D.lo η s) (G.high s) a))
    (hl : L ∈ parts (below (V s) (D.lo η s) (G.high s) a))
    (hne : C ≠ L) (hw : w ∈ closure C) :
    ∃ p : ℝ, ∀ᶠ v in 𝓝 u, D.Inputs η v → ∀ K ⊆ J,
      (∀ M ∈ J, ∀ x ∈ G.group s M v, G.output v x ∈ if M ∈ K then C else L) →
      G.allocation s v C = p + (K.card : ℝ) ∧
      G.allocation s v L = G.allocation s u (closure C ∪ closure L) - (p + (K.card : ℝ)) := by
  have eq : G.selected s u (closure C ∪ closure L) =
      assigned G s J u C ∪ G.selected s u L := by
    ext x
    constructor
    · intro hx
      by_cases ht : ∃ M ∈ J, x ∈ rectangle M
      · exact Or.inl ⟨hx.1,Or.inr ht⟩
      have hy := h.below_of_not_top hx.1 ht
      exact hx.2.imp (fun hz => ⟨hx.1,Or.inl (part_mem_of_closure hc hy hz)⟩)
        (fun hz => ⟨hx.1,part_mem_of_closure hl hy hz⟩)
    rintro (⟨hx,hx' | ⟨M,hm,hx'⟩⟩ | hx)
    · exact ⟨hx,Or.inl (subset_closure hx')⟩
    · have he := ((h.1 M hm).play _ hx').1.constant (fun t ht => B.fixed t (B.sub ht))
      exact ⟨hx,Or.inl (he.symm ▸ hw)⟩
    exact ⟨hx.1,Or.inr (subset_closure hx.2)⟩
  have dis : Disjoint (assigned G s J u C) (G.selected s u L) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    exact hx.2.elim (fun hz => hne (part_eq_of_meet hc hl hz hy.2))
      (fun ht => (part_subset hl hy.2).2.ne ((h.2.2 _ hx.1).mpr ht))
  have iso : Isolated (G.ordinary s u) (G.selected s u L) := by
    simpa [assigned,selected] using (h.stable hl (Finset.empty_subset J)).1
  have total : G.allocation s u (closure C ∪ closure L) =
      G.allocation s u C + J.card + G.allocation s u L := by
    rw [allocation,eq,ind_union (G.ordinary_continuous s u) (h.stable hc subset_rfl).1 iso dis,
      h.count hc subset_rfl]
    rfl
  refine ⟨G.allocation s u C, ?_⟩
  have side_count {T} (hp : T ∈ parts (below (V s) (D.lo η s) (G.high s) a)) :
      ∀ᶠ v in 𝓝 u, ∀ K ⊆ J, D.Inputs η v →
        (∀ M ∈ J, ∀ x ∈ G.group s M v, G.output v x ∈ T ↔ M ∈ K) →
        G.allocation s v T = G.allocation s u T + K.card := by
    refine eventually_all.mpr fun K => eventually_all.mpr fun hk => ?_
    filter_upwards [(h.stable hp hk).2] with v hv hi hs
    exact (hv hi hs).trans (h.count hp hk)
  filter_upwards [side_count hc,side_count hl] with v hvc hvl hi K hk ht
  have side {M x} (hh : M ∈ J) (hx : x ∈ G.group s M v) :
      (G.output v x ∈ C ↔ M ∈ K) ∧ (G.output v x ∈ L ↔ M ∉ K) := by
    have hh' := ht _ hh _ hx
    by_cases hmk : M ∈ K
    · rw [ite_eq_left hmk] at hh'
      exact ⟨iff_of_true hh' hmk,
        iff_of_false (fun hy => hne (part_eq_of_meet hc hl hh' hy)) (not_not.mpr hmk)⟩
    rw [ite_eq_right hmk] at hh'
    exact ⟨iff_of_false (fun hy => hne (part_eq_of_meet hc hl hy hh')) hmk,iff_of_true hh' hmk⟩
  refine ⟨hvc K hk hi (fun _ hh _ hx => (side hh hx).1), ?_⟩
  rw [hvl (J \ K) Finset.sdiff_subset hi (fun M hh _ hx => by
    simp only [Finset.mem_sdiff,hh,true_and]; exact (side hh hx).2),
    total,Finset.card_sdiff_of_subset hk,Nat.cast_sub (Finset.card_le_card hk)]
  ring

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
