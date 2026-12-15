/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Index.Basic
public import MathEconLib.ForMathlib.Analysis.Morse.Continuation
public import MathEconLib.GameTheory.Stochastic.Saddles

/-!
# Allocation

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Filter Topology Discounted Index Occupation Morse

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}

/-! Indices of ordinary equilibria classified by their output component.
Clopen graph separation gives both constancy on input tuples and
local constancy near arbitrary inputs whose equilibria have strict outputs. -/
section
/-- Stage equilibria whose expected continuation payoff lies in the given region. -/
def selected (G : Game A) (s : S) (u : S → I → ℝ) (C : Set (I → ℝ)) : Set (Mix A s) :=
  {x | x ∈ eqSet (G.ordinary s u) ∧ G.output u x ∈ C}

/-- Index of the selected equilibria. -/
def allocation (G : Game A) (s : S) (u : S → I → ℝ) (C : Set (I → ℝ)) : ℝ :=
  ind (G.ordinary s u) (G.selected s u C)

omit [∀ s i, Nonempty (A s i)] in
theorem ordinary_continuous (G : Game A) (s : S) (u : S → I → ℝ) :
    Continuous (G.ordinary s u) :=
  (G.continuous_ordinary s).comp (continuous_const.prodMk continuous_id)

/-- All equilibrium outputs lie in the stated set. -/
def mapsTo (G : Game A) (s : S) (u : S → I → ℝ) (T : Set (I → ℝ)) : Prop :=
  ∀ x ∈ eqSet (G.ordinary s u), G.output u x ∈ T

omit [∀ s i, Nonempty (A s i)] in
theorem mapsTo.selected_eq (h : G.mapsTo s u C) : G.selected s u C = eqSet (G.ordinary s u) :=
  Set.ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, h x hx⟩⟩

theorem mapsTo.one (h : G.mapsTo s u C) : G.allocation s u C = 1 := by
  rw [allocation, h.selected_eq, ind_all (G.ordinary_continuous s u)]

variable {f : (I → ℝ) → ℝ} {l r : I → ℝ}

/-- Classify outputs at the original game. At nearby parameters they
only have to stay in the box. -/
theorem allocation_local (hf : Continuous f) (hp : C ∈ parts (below f l r a))
    (h : G.mapsTo s u (below f l r a)) :
    Isolated (G.ordinary s u) (G.selected s u C) ∧
    ∀ᶠ v in 𝓝 u, G.mapsTo s v (Set.Icc l r) → G.allocation s v C = G.allocation s u C := by
  refine ind_local (G := G.ordinary s) (B := fun v => G.selected s v C)
    (G.continuous_ordinary s) (fun _ _ hx => hx.1) (E := fun v => G.mapsTo s v (Set.Icc l r))
    (fun x hx => (h x hx).1) ?_
  intro x hx
  filter_upwards [(G.continuous_output s).continuousAt.eventually
    (eventually_mem_part_iff hf hp (h x hx))] with q hq hm he
  exact and_congr (iff_of_true he hx) (hq (hm _ he))

theorem isolated_selected (hf : Continuous f) (hp : C ∈ parts (below f l r a))
    (h : G.mapsTo s u (below f l r a)) :
    Isolated (G.ordinary s u) (G.selected s u C) :=
  (allocation_local hf hp h).1

theorem allocation_constant {Q : Set (S → I → ℝ)} (hQ : IsPreconnected Q)
    (hf : Continuous f) (hp : C ∈ parts (below f l r a))
    (h : ∀ w ∈ Q, G.mapsTo s w (below f l r a)) (hu : u ∈ Q) (hv : v ∈ Q) :
    G.allocation s u C = G.allocation s v C := by
  let _ : PreconnectedSpace Q := isPreconnected_iff_preconnectedSpace.mp hQ
  refine (IsLocallyConstant.iff_eventually_eq
    (fun w : Q => G.allocation s w.val C)).mpr ?_ |>.apply_eq_of_preconnectedSpace ⟨u,hu⟩ ⟨v,hv⟩
  intro w
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (allocation_local hf hp (h _ w.property)).2] with z hz
  exact hz (fun x hx => (h _ z.property x hx).1)

theorem allocation_stable (H : G.Landscape D η c V) (hu : D.Inputs η u)
    (hp : C ∈ parts (below (V s) (D.lo η s) (G.high s) a))
    (h : ∀ x ∈ eqSet (G.ordinary s u), V s (G.output u x) < a) :
    ∀ᶠ v in 𝓝 u, D.Inputs η v → G.allocation s v C = G.allocation s u C := by
  have hf := (H.potential.smooth s).continuous
  have hm : G.mapsTo s u (below (V s) (D.lo η s) (G.high s) a) := by
    exact fun x hx => ⟨D.box_eq η s ▸ hu.output H.small.1.le hx, h x hx⟩
  filter_upwards [(allocation_local hf hp hm).2] with v hv hw
  exact hv (fun _ hx => D.box_eq η s ▸ hw.output H.small.1.le hx)

namespace Data

/-- A compatible choice of one payoff region per state at a given height. -/
def Tuple (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) (a : ℝ)
    (U : S → Set (I → ℝ)) : Prop :=
  ∀ t, (G.Statewise t → U t = {D.v t}) ∧
    (¬ G.Statewise t → U t ∈ parts (below (V t) (D.lo η t) (G.high t) a))

namespace Tuple

omit [∀ s i, Nonempty (A s i)] in
theorem nonempty (h : D.Tuple η V a U) (t : S) : (U t).Nonempty := by
  by_cases ht : G.Statewise t
  · rw [(h t).1 ht]
    exact Set.singleton_nonempty _
  exact part_nonempty ((h t).2 ht)

omit [∀ s i, Nonempty (A s i)] in
theorem preconnected (h : D.Tuple η V a U) : IsPreconnected (Set.univ.pi U) := by
  refine isPreconnected_univ_pi fun t => ?_
  by_cases ht : G.Statewise t
  · rw [(h t).1 ht]
    exact isPreconnected_singleton
  exact part_preconnected ((h t).2 ht)

/-- An arbitrary point of the chosen region. -/
def pick (h : D.Tuple η V a U) (t : S) : I → ℝ := (h.nonempty t).choose

omit [∀ s i, Nonempty (A s i)] in
theorem pick_mem (h : D.Tuple η V a U) (t : S) : h.pick t ∈ U t :=
  (h.nonempty t).choose_spec

omit [∀ s i, Nonempty (A s i)] in
theorem inputs (h : D.Tuple η V a U) (hu : ∀ t, u t ∈ U t) : D.Inputs η u := by
  intro t
  constructor
  · intro ht
    simpa only [(h t).1 ht, Set.mem_singleton_iff] using hu t
  intro ht
  rw [D.box_eq]
  exact (part_subset ((h t).2 ht) (hu t)).1

omit [∀ s i, Nonempty (A s i)] in
theorem outputs (h : D.Tuple η V a U) (H : G.Landscape D η c V)
    (ha : 0 < a) (hu : ∀ t, u t ∈ U t) (s : S) :
    G.mapsTo s u (below (V s) (D.lo η s) (G.high s) a) := by
  intro x hx
  have hw := h.inputs hu
  exact ⟨D.box_eq η s ▸ hw.output H.small.1.le hx,
    H.potential.strict H.small.1.le H.small.2.le hw hx ha
      (fun t ht => (part_subset ((h t).2 ht) (hu t)).2)⟩

/-- Index computed at a representative of the tuple. -/
def N (h : D.Tuple η V a U) (s : S) := G.allocation s h.pick (U s)

theorem N_eq (h : D.Tuple η V a U) (H : G.Landscape D η c V)
    (ha : 0 < a) (hu : ∀ t, u t ∈ U t) (hs : ¬ G.Statewise s) :
    h.N s = G.allocation s u (U s) :=
  allocation_constant h.preconnected (H.potential.smooth s).continuous ((h s).2 hs)
    (fun _ hw => h.outputs H ha (fun t => hw t (Set.mem_univ _)) s)
    (fun t _ => h.pick_mem t) (fun t _ => hu t)

theorem isolated (h : D.Tuple η V a U) (H : G.Landscape D η c V)
    (ha : 0 < a) (hu : ∀ t, u t ∈ U t) (hs : ¬ G.Statewise s) :
    Isolated (G.ordinary s u) (G.selected s u (U s)) :=
  isolated_selected (H.potential.smooth s).continuous ((h s).2 hs) (h.outputs H ha hu s)

end Tuple
end Data
end

/-! Transport of the ordinary-game indices through regular and critical levels. -/
section
omit [∀ s i, Nonempty (A s i)] in
theorem selected_congr (h : ∀ x ∈ eqSet (G.ordinary s u), G.output u x ∈ C ↔ G.output u x ∈ L) :
    G.selected s u C = G.selected s u L := by
  ext x
  exact and_congr_right (h x)

omit [∀ s i, Nonempty (A s i)] in
theorem mapsTo.selected_closure (h : G.mapsTo s u T) (hc : C ∈ parts T) :
    G.selected s u (closure C) = G.selected s u C :=
  selected_congr fun x hx => ⟨part_mem_of_closure hc (h x hx), fun h' => subset_closure h'⟩

omit [∀ s i, Nonempty (A s i)] in
theorem mapsTo.selected_predecessor {R : Set (I → ℝ)}
    (h : G.mapsTo s u T) (ht : T ⊆ R) (hl : L ∈ parts R)
    (hc : C ∈ parts T) (hcl : C ⊆ L) (hu : ∃! C, C ∈ parts T ∧ C ⊆ L) :
    G.selected s u L = G.selected s u C := by
  apply selected_congr
  intro x hx
  refine ⟨fun hxl => ?_, fun hxc => hcl hxc⟩
  have hz : connectedComponentIn T (G.output u x) ∈ parts T := ⟨_, h x hx, rfl⟩
  have hm := mem_connectedComponentIn (h x hx)
  rwa [hu.unique ⟨hc,hcl⟩ ⟨hz, part_grow ht hz hl hm hxl⟩]

namespace Data

/-- Closed sublevel labels attached to the event itself. -/
def Upper (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) (a : ℝ)
    (U : S → Set (I → ℝ)) : Prop :=
  ∀ t, (G.Statewise t → U t = {D.v t}) ∧
    (¬ G.Statewise t → U t ∈ parts (through (V t) (D.lo η t) (G.high t) a))

omit [∀ s i, Nonempty (A s i)] in
theorem Upper.inputs (h : D.Upper η V a U) (hu : ∀ t, u t ∈ U t) : D.Inputs η u := by
  intro t
  constructor
  · intro ht
    simpa only [(h t).1 ht, Set.mem_singleton_iff] using hu t
  intro ht
  rw [D.box_eq]
  exact (part_subset ((h t).2 ht) (hu t)).1

omit [∀ s i, Nonempty (A s i)] in
theorem Upper.le (h : D.Upper η V a U) (hu : ∀ t, u t ∈ U t) (s : S)
    (hs : ¬ G.Statewise s) : V s (u s) ≤ a := (part_subset ((h s).2 hs) (hu s)).2

omit [∀ s i, Nonempty (A s i)] in
theorem Upper.outputs (h : D.Upper η V a U) (H : G.Landscape D η c V)
    (ha : 0 < a) (hu : ∀ t, u t ∈ U t) (s : S) :
    G.mapsTo s u (through (V s) (D.lo η s) (G.high s) a) := by
  intro x hx
  have hw := h.inputs hu
  exact ⟨D.box_eq η s ▸ hw.output H.small.1.le hx,
    (H.potential.closed H.small.1.le H.small.2.le hw hx ha (h.le hu)).1⟩

theorem Tuple.upper (h : D.Tuple η V b U) (H : G.Landscape D η c V)
    (ha : 0 < a) (hab : a < b) (hgap : ∀ t ∈ Set.Ioo a b, t ∉ heights V (D.lo η) G.high) :
    ∃ L, D.Upper η V a L ∧ L ≤ U ∧ ∀ u, (∀ t, u t ∈ L t) →
      ∀ s, ¬ G.Statewise s → h.N s = G.allocation s u (L s) := by
  have ex (s : S) : ∃ C : Set (I → ℝ), C ⊆ U s ∧ (G.Statewise s → C = {D.v s}) ∧
      (¬ G.Statewise s → C ∈ parts (through (V s) (D.lo η s) (G.high s) a)) := by
    by_cases hs : G.Statewise s
    · exact ⟨U s, subset_rfl, (h s).1, fun hn => (hn hs).elim⟩
    obtain ⟨C,⟨hc,hcu⟩,_⟩ :=
      H.generic.through_continuation H.potential.smooth hab hgap ((h s).2 hs)
    exact ⟨C,hcu,fun hn => (hs hn).elim,fun _ => hc⟩
  choose L sub sol act using ex
  have hl : D.Upper η V a L := fun s => ⟨sol s,act s⟩
  refine ⟨L,hl,sub,fun u hu s hs => ?_⟩
  have ht := hl.outputs H ha hu s
  have eq := ht.selected_predecessor
    (show through (V s) (D.lo η s) (G.high s) a ⊆ below (V s) (D.lo η s) (G.high s) b from
      fun _ hz => ⟨hz.1, lt_of_le_of_lt hz.2 hab⟩)
    ((h s).2 hs) ((hl s).2 hs) (sub s)
    (H.generic.through_continuation H.potential.smooth hab hgap ((h s).2 hs))
  rw [h.N_eq H (ha.trans hab) (u := u) (fun t => sub t (hu t)) hs, allocation, eq]
  rfl

theorem Tuple.regular (h : D.Tuple η V b U) (H : G.Landscape D η c V)
    (ha : 0 < a) (hab : a < b) (hgap : ∀ t ∈ Set.Ico a b, t ∉ heights V (D.lo η) G.high) :
    ∃ W, ∃ hW : D.Tuple η V a W, W ≤ U ∧ ∀ s, ¬ G.Statewise s → h.N s = hW.N s := by
  obtain ⟨L,hl,hlu,ht⟩ := h.upper H ha hab (fun t hz => hgap t ⟨hz.1.le,hz.2⟩)
  have ex (s : S) : ∃ C : Set (I → ℝ), C ⊆ L s ∧ (G.Statewise s → C = {D.v s}) ∧
      (¬ G.Statewise s → C ∈ parts (below (V s) (D.lo η s) (G.high s) a)) ∧ L s = closure C := by
    by_cases hs : G.Statewise s
    · exact ⟨L s, subset_rfl, (hl s).1, fun hn => (hn hs).elim,
        by rw [(hl s).1 hs, closure_singleton]⟩
    obtain ⟨C,hc,hcl⟩ := H.generic.no_peak_single H.potential.smooth
      ((hl s).2 hs) (hgap _ ⟨le_rfl,hab⟩)
    exact ⟨C,hcl.symm ▸ subset_closure,fun hn => (hs hn).elim,fun _ => hc,hcl⟩
  choose W sub sol act eq using ex
  have hw : D.Tuple η V a W := fun s => ⟨sol s,act s⟩
  refine ⟨W,hw,fun s => (sub s).trans (hlu s),fun s hs => ?_⟩
  have hm := hw.outputs H ha hw.pick_mem s
  rw [ht _ (fun t => sub t (hw.pick_mem t)) _ hs, eq, allocation,
    hm.selected_closure ((hw s).2 hs)]
  rfl

theorem initial (H : G.Landscape D η c V)
    (ha : ∀ s, ∀ x ∈ D.box η s, V s x < a) :
    ∃ U, ∃ h : D.Tuple η V a U, ∀ s, ¬ G.Statewise s → h.N s = 1 := by
  classical
  let U := fun s => if G.Statewise s then {D.v s} else D.box η s
  have h : D.Tuple η V a U := by
    intro s
    refine ⟨fun hs => by simp [U,hs],fun hs => ?_⟩
    have eq : below (V s) (D.lo η s) (G.high s) a = D.box η s := by
      rw [below,← D.box_eq]
      exact Set.inter_eq_self_of_subset_left (fun x hx => ha s x hx)
    simp only [U,hs,↓reduceIte,eq,D.box_eq]
    have hx : D.lo η s ∈ Set.Icc (D.lo η s) (G.high s) :=
      ⟨le_rfl, fun i => (D.nondegenerate H.small.1.le s i).le⟩
    exact ⟨_,hx,(convex_Icc _ _).isPreconnected.connectedComponentIn hx⟩
  refine ⟨U,h,fun s hs => mapsTo.one ?_⟩
  intro x hx
  simp only [U,hs,↓reduceIte]
  exact (h.inputs h.pick_mem).output H.small.1.le hx

theorem eventually_initial (H : G.Landscape D η c V) :
    ∀ᶠ a : ℝ in atTop, ∃ U, ∃ h : D.Tuple η V a U, ∀ s, ¬ G.Statewise s → h.N s = 1 := by
  have h : ∀ᶠ a in atTop, ∀ s, ∀ x ∈ D.box η s, V s x < a := by
    rw [eventually_all]
    intro s
    obtain ⟨b,hb⟩ := ((D.box_compact η s).image (H.potential.smooth s).continuous).bddAbove
    exact (eventually_gt_atTop b).mono fun _ ha x hx => (hb (Set.mem_image_of_mem _ hx)).trans_lt ha
  exact h.mono (fun _ ha => initial H ha)

end Data
end

/-! Side allocations below an event and the transient freezing step. -/
section
omit [∀ s i, Nonempty (A s i)] in
theorem selected_union (G : Game A) (s : S) (u : S → I → ℝ) (C L : Set (I → ℝ)) :
    G.selected s u (C ∪ L) = G.selected s u C ∪ G.selected s u L := by
  ext x
  exact and_or_left

omit [∀ s i, Nonempty (A s i)] in
theorem selected_disjoint (G : Game A) (s : S) (u : S → I → ℝ)
    (hc : C ∈ parts T) (hl : L ∈ parts T) (hne : C ≠ L) :
    Disjoint (G.selected s u C) (G.selected s u L) :=
  Set.disjoint_left.mpr fun _ hx hy => hne (part_eq_of_meet hc hl hx.2 hy.2)

theorem mapsTo.split {f : (I → ℝ) → ℝ} {l r : I → ℝ}
    (h : G.mapsTo s u (below f l r a)) (hf : Continuous f)
    (hc : C ∈ parts (below f l r a)) (hl : L ∈ parts (below f l r a)) (hne : C ≠ L) :
    G.allocation s u (closure C ∪ closure L) = G.allocation s u C + G.allocation s u L := by
  rw [allocation, selected_union, h.selected_closure hc, h.selected_closure hl]
  exact ind_union (G.ordinary_continuous s u) (isolated_selected hf hc h)
    (isolated_selected hf hl h) (G.selected_disjoint s u hc hl hne)

theorem Data.Tuple.single (hw : D.Tuple η V a W) (H : G.Landscape D η c V)
    (ha : 0 < a) (hs : ¬ G.Statewise s) (hwu : W ≤ U) (he : U s = closure (W s))
    {n : ℝ} (h : ∀ u, (∀ t, u t ∈ U t) → n = G.allocation s u (U s)) : hw.N s = n := by
  have hm := hw.outputs H ha hw.pick_mem s
  rw [h _ (fun t => hwu t (hw.pick_mem t)),he,allocation,hm.selected_closure ((hw s).2 hs)]
  rfl

theorem Data.Upper.transient (h : D.Upper η V a U) (H : G.Landscape D η c V)
    (ha : 0 < a) (hu : ∀ t, u t ∈ U t) (hs : ¬ G.Statewise s)
    (hpos : 0 < G.allocation s u (U s))
    (hlt : ∀ x ∈ eqSet (G.ordinary s u), V s (G.output u x) < a) :
    ∃ C ∈ parts (below (V s) (D.lo η s) (G.high s) a), closure C ⊆ U s ∧
      (∀ᶠ v in 𝓝 u, D.Inputs η v → 0 < G.allocation s v C) := by
  have hm : G.mapsTo s u (below (V s) (D.lo η s) (G.high s) a) :=
    fun x hx => ⟨(h.outputs H ha hu s x hx).1,hlt x hx⟩
  suffices ∃ C ∈ parts (below (V s) (D.lo η s) (G.high s) a), closure C ⊆ U s ∧
      0 < G.allocation s u C by
    obtain ⟨C,hc,hcu,hp⟩ := this
    refine ⟨C,hc,hcu,?_⟩
    filter_upwards [allocation_stable H (h.inputs hu) hc hlt] with v hv hw
    exact hp.trans_eq (hv hw).symm
  cases H.generic.classify H.potential.smooth ((h s).2 hs) with
  | birth x hp he =>
    have hem : G.selected s u (U s) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun y hy => ?_
      have heq : G.output u y = x := Set.mem_singleton_iff.mp (he ▸ hy.2)
      exact (hlt y hy.1).ne (heq ▸ hp.2.1)
    rw [allocation,hem,ind_empty (G.ordinary_continuous s u)] at hpos
    exact (lt_irrefl _ hpos).elim
  | single C hc he =>
    rw [he,allocation,hm.selected_closure hc] at hpos
    exact ⟨C,hc,he.ge,hpos⟩
  | merger x d C L _ _ _ hc hl ne he =>
    rw [he,hm.split (H.potential.smooth s).continuous hc hl ne] at hpos
    rcases lt_or_ge 0 (G.allocation s u C) with hp | hn
    · exact ⟨C,hc,he.symm ▸ Set.subset_union_left,hp⟩
    exact ⟨L,hl,he.symm ▸ Set.subset_union_right,by linarith⟩

theorem Pending.transient {F : Finset S} {w : I → ℝ} (P : Pending D η c V F a w u)
    (h : D.Upper η V a U) (hu : ∀ t, u t ∈ U t) (hs : s ∈ F)
    (hpos : 0 < G.allocation s u (U s))
    (hno : ∀ x ∈ eqSet (G.ordinary s u), ¬ G.Stays F x) :
    ∃ C ∈ parts (below (V s) (D.lo η s) (G.high s) a), closure C ⊆ U s ∧
      (∀ᶠ v in 𝓝 u, D.Inputs η v → 0 < G.allocation s v C) := by
  refine h.transient P.land P.height hu (P.unsolved s hs) hpos fun x hx => ?_
  exact lt_of_le_of_ne (h.outputs P.land P.height hu s x hx).2
    (fun he => hno x hx ((P.top_iff hs hx).mp he))
end

end MathEconLib.GameTheory.Stochastic.Game
end
