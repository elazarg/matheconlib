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

theorem isClosed_ordinary (G : Game A) (s : S) :
    IsClosed {q : (S → I → ℝ) × Mix A s | q.2 ∈ eqSet (G.ordinary s q.1)} := by
  simp_rw [← nash_iff]
  exact isClosed_eq (continuous_nash (g := fun q : (S → I → ℝ) × Mix A s => G.ordinary s q.1)
    continuous_snd (G.continuous_ordinary s)) continuous_snd

/-- All equilibrium outputs lie in the stated set. -/
def mapsTo (G : Game A) (s : S) (u : S → I → ℝ) (T : Set (I → ℝ)) : Prop :=
  ∀ x ∈ eqSet (G.ordinary s u), G.output u x ∈ T

omit [∀ s i, Nonempty (A s i)] in
theorem mapsTo.selected_eq (h : G.mapsTo s u C) : G.selected s u C = eqSet (G.ordinary s u) :=
  Set.ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, h x hx⟩⟩

theorem mapsTo.one (h : G.mapsTo s u C) : G.allocation s u C = 1 := by
  rw [allocation, h.selected_eq, ind_all (G.ordinary_continuous s u)]

variable {f : (I → ℝ) → ℝ} {l r : I → ℝ}

theorem selected_closed {P : Type} [TopologicalSpace P] {w : P → S → I → ℝ}
    (hw : Continuous w) (hf : Continuous f) (hp : C ∈ parts (below f l r a))
    (h : ∀ p, G.mapsTo s (w p) (below f l r a)) :
    IsClosed {q : P × Mix A s | q.2 ∈ G.selected s (w q.1) C} ∧
    IsClosed {q : P × Mix A s | q.2 ∈ eqSet (G.ordinary s (w q.1)) \ G.selected s (w q.1) C} := by
  have hc : Continuous (fun q : P × Mix A s => (w q.1, q.2)) :=
    (hw.comp continuous_fst).prodMk continuous_snd
  have he : IsClosed {q : P × Mix A s | q.2 ∈ eqSet (G.ordinary s (w q.1))} :=
    (G.isClosed_ordinary s).preimage hc
  have ho := (G.continuous_output s).comp hc
  simp only [Function.comp_def] at ho
  constructor
  · have eq : {q : P × Mix A s | q.2 ∈ G.selected s (w q.1) C} =
        {q | q.2 ∈ eqSet (G.ordinary s (w q.1))} ∩
        (fun q : P × Mix A s => G.output (w q.1) q.2) ⁻¹' closure C := by
      ext q
      exact ⟨fun hx => ⟨hx.1, subset_closure hx.2⟩,
        fun hx => ⟨hx.1, part_mem_of_closure hp (h _ _ hx.1) hx.2⟩⟩
    rw [eq]
    exact he.inter (isClosed_closure.preimage ho)
  · have eq : {q : P × Mix A s | q.2 ∈ eqSet (G.ordinary s (w q.1)) \ G.selected s (w q.1) C} =
        {q | q.2 ∈ eqSet (G.ordinary s (w q.1))} ∩
        (fun q : P × Mix A s => G.output (w q.1) q.2) ⁻¹' closure (below f l r a \ C) := by
      ext q
      refine ⟨fun hx => ⟨hx.1, subset_closure ⟨h _ _ hx.1, fun hy => hx.2 ⟨hx.1, hy⟩⟩⟩, ?_⟩
      rintro ⟨hx, hy⟩
      refine ⟨hx, fun hz => ?_⟩
      obtain ⟨O, hO, hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (part_nhds hf hp hz.2)
      obtain ⟨y, hyO, hy', hyn⟩ := mem_closure_iff_nhds.mp hy O hO
      exact hyn (hs ⟨hyO, hy'.1⟩)
    rw [eq]
    exact he.inter (isClosed_closure.preimage ho)

theorem isolated_selected (hf : Continuous f) (hp : C ∈ parts (below f l r a))
    (h : G.mapsTo s u (below f l r a)) :
    Isolated (G.ordinary s u) (G.selected s u C) := by
  obtain ⟨h₁,h₂⟩ := selected_closed (w := fun _ : Unit => u) continuous_const hf hp (fun _ => h)
  have hc : Continuous (fun x : Mix A s => ((),x)) := continuous_const.prodMk continuous_id
  exact ⟨fun _ hx => hx.1, h₁.preimage hc, h₂.preimage hc⟩

theorem allocation_constant {Q : Set (S → I → ℝ)} (hQ : IsPreconnected Q)
    (hf : Continuous f) (hp : C ∈ parts (below f l r a))
    (h : ∀ w ∈ Q, G.mapsTo s w (below f l r a)) (hu : u ∈ Q) (hv : v ∈ Q) :
    G.allocation s u C = G.allocation s v C := by
  let _ : PreconnectedSpace Q := isPreconnected_iff_preconnectedSpace.mp hQ
  obtain ⟨h₁,h₂⟩ := selected_closed (w := fun t : Q => t.val)
    continuous_subtype_val hf hp (fun t => h _ t.property)
  have hw : Continuous (fun q : Q × Mix A s => (q.1.val,q.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hc := (G.continuous_ordinary s).comp hw
  simp only [Function.comp_def] at hc
  exact ind_constant (G := fun t : Q => G.ordinary s t.val) (B := fun t => G.selected s t.val C)
    hc (fun _ _ hx => hx.1) h₁ h₂ ⟨u,hu⟩ ⟨v,hv⟩

theorem allocation_eventually (hf : Continuous f) (hp : C ∈ parts (below f l r a))
    (h : G.mapsTo s u (below f l r a)) :
    ∀ᶠ v in 𝓝 u, G.mapsTo s v (below f l r a) → G.allocation s v C = G.allocation s u C := by
  let Q := {v | G.mapsTo s v (below f l r a)}
  apply (eventually_nhdsWithin_iff (s := Q)
    (p := fun v => G.allocation s v C = G.allocation s u C)).mp
  rw [nhdsWithin_eq_map_subtype_coe (show u ∈ Q from h),
    eventually_map]
  obtain ⟨h₁,h₂⟩ := selected_closed (w := fun t : Q => t.val)
    continuous_subtype_val hf hp (fun t => t.property)
  have hw : Continuous (fun q : Q × Mix A s => (q.1.val,q.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hc := (G.continuous_ordinary s).comp hw
  simp only [Function.comp_def] at hc
  exact ind_locally_constant (G := fun t : Q => G.ordinary s t.val)
    (B := fun t => G.selected s t.val C)
    hc (fun _ _ hx => hx.1) h₁ h₂ ⟨u,h⟩

theorem eventually_strict (hf : Continuous f)
    (h : ∀ x ∈ eqSet (G.ordinary s u), f (G.output u x) < a) :
    ∀ᶠ v in 𝓝 u, ∀ x ∈ eqSet (G.ordinary s v), f (G.output v x) < a := by
  have he : ∀ᶠ v in 𝓝 u, ∀ x ∈ (Set.univ : Set (Mix A s)),
      x ∈ eqSet (G.ordinary s v) → f (G.output v x) < a := by
    refine isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun v x => x ∈ eqSet (G.ordinary s v) → f (G.output v x) < a) ?_
    intro x _
    by_cases hx : x ∈ eqSet (G.ordinary s u)
    · filter_upwards [(hf.comp (G.continuous_output s)).continuousAt.eventually
        (gt_mem_nhds (h x hx))] with q hq
      exact fun _ => hq
    · filter_upwards [(G.isClosed_ordinary s).isOpen_compl.mem_nhds
        (show (u,x) ∈ _ from hx)] with q hq
      exact fun h => (hq h).elim
  exact he.mono (fun _ hv x => hv x (Set.mem_univ _))

theorem allocation_stable (H : G.Landscape D η c V) (hu : D.Inputs η u)
    (hp : C ∈ parts (below (V s) (D.lo η s) (G.high s) a))
    (h : ∀ x ∈ eqSet (G.ordinary s u), V s (G.output u x) < a) :
    ∀ᶠ v in 𝓝 u, D.Inputs η v → G.allocation s v C = G.allocation s u C := by
  have hf := (H.potential.smooth s).continuous
  have hm : G.mapsTo s u (below (V s) (D.lo η s) (G.high s) a) := by
    exact fun x hx => ⟨D.box_eq η s ▸ hu.output H.small.1.le hx, h x hx⟩
  filter_upwards [allocation_eventually hf hp hm, eventually_strict hf h] with v hv hv' hw
  exact hv (fun x hx => ⟨D.box_eq η s ▸ hw.output H.small.1.le hx, hv' x hx⟩)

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
omit [DecidableEq I] in
theorem part_interior_approx {f : (I → ℝ) → ℝ} {l r w : I → ℝ}
    (hf : Continuous f) (hl : ∀ i, l i < r i) (hp : C ∈ parts (below f l r a))
    (hw : w ∈ closure C) :
    w ∈ closure (C ∩ {y | ∀ i, l i < y i ∧ y i < r i}) := by
  let R := Set.univ.pi (fun i => Set.Ioo (l i) (r i))
  have sub : R ⊆ Set.Icc l r := fun y hy =>
    ⟨fun i => (hy i (Set.mem_univ _)).1.le,fun i => (hy i (Set.mem_univ _)).2.le⟩
  have hb : Set.Icc l r ⊆ closure R := by
    unfold R
    rw [closure_pi_set]
    intro x hx i _
    dsimp only
    rw [closure_Ioo (hl i).ne]
    exact ⟨hx.1 i,hx.2 i⟩
  refine closure_minimal ?_ isClosed_closure hw
  intro x hx
  obtain ⟨O,hO,ho⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (part_nhds hf hp hx)
  rw [mem_closure_iff_nhds]
  intro Z hZ
  obtain ⟨y,⟨hy,hyo⟩,hyr⟩ := mem_closure_iff_nhds.mp
    (hb (part_subset hp hx).1) (Z ∩ O) (inter_mem hZ hO)
  exact ⟨y,hy,ho ⟨hyo,sub hyr⟩,fun i => hyr i (Set.mem_univ _)⟩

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

/-! Continuation on any clopen part of the ordinary equilibrium graph,
including what remains after isolating the top rectangles. -/
section
variable {Q Z : Set (S → I → ℝ)}
variable {B F : (S → I → ℝ) → Set (Mix A s)}

/-- Equilibria outside the designated family. -/
def rest (G : Game A) (s : S) (B : (S → I → ℝ) → Set (Mix A s))
    (v : S → I → ℝ) : Set (Mix A s) := eqSet (G.ordinary s v) \ B v

/-- A portion of the equilibrium set followed as labels vary. -/
structure Piece (G : Game A) (s : S) (Q : Set (S → I → ℝ))
    (B : (S → I → ℝ) → Set (Mix A s)) : Prop where
  sub : ∀ v ∈ Q, B v ⊆ eqSet (G.ordinary s v)
  closed : ∀ {P : Type} [TopologicalSpace P] {w : P → S → I → ℝ},
    Continuous w → (∀ p, w p ∈ Q) → IsClosed {q : P × Mix A s | q.2 ∈ B (w q.1)}
  other : ∀ {P : Type} [TopologicalSpace P] {w : P → S → I → ℝ},
    Continuous w → (∀ p, w p ∈ Q) → IsClosed {q : P × Mix A s | q.2 ∈ G.rest s B (w q.1)}

namespace Piece
omit [∀ s i, Nonempty (A s i)] in
theorem shrink (h : G.Piece s Q B) (hz : Z ⊆ Q) : G.Piece s Z B where
  sub v hv := h.sub v (hz hv)
  closed hw hm := h.closed hw (fun p => hz (hm p))
  other hw hm := h.other hw (fun p => hz (hm p))

omit [∀ s i, Nonempty (A s i)] in
theorem compl (h : G.Piece s Q B) : G.Piece s Q (G.rest s B) where
  sub _ _ _ hx := hx.1
  closed hw hm := h.other hw hm
  other := by
    intro P _ w hw hm
    have eq : {q : P × Mix A s | q.2 ∈ G.rest s (G.rest s B) (w q.1)} =
        {q : P × Mix A s | q.2 ∈ B (w q.1)} := by
      ext q
      exact ⟨fun hx => by_contra (fun hn => hx.2 ⟨hx.1,hn⟩),
        fun hx => ⟨h.sub _ (hm _) hx,fun hn => hn.2 hx⟩⟩
    rw [eq]
    exact h.closed hw hm

omit [∀ s i, Nonempty (A s i)] in
theorem union (h : G.Piece s Q B) (hf : G.Piece s Q F) :
    G.Piece s Q (fun v => B v ∪ F v) where
  sub v hv := Set.union_subset (h.sub v hv) (hf.sub v hv)
  closed hw hm := (h.closed hw hm).union (hf.closed hw hm)
  other := by
    intro P _ w hw hm
    have eq : {q : P × Mix A s | q.2 ∈ G.rest s (fun v => B v ∪ F v) (w q.1)} =
        {q : P × Mix A s | q.2 ∈ G.rest s B (w q.1)} ∩
          {q : P × Mix A s | q.2 ∈ G.rest s F (w q.1)} := by
      ext q
      simp only [rest, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_union,Set.mem_inter_iff]
      tauto
    rw [eq]
    exact (h.other hw hm).inter (hf.other hw hm)

theorem empty (G : Game A) (s : S) (Q : Set (S → I → ℝ)) :
    G.Piece s Q (fun _ => ∅) where
  sub _ _ := Set.empty_subset _
  closed := by intros; simp
  other := by
    intro P _ w hw hm
    simp only [rest, Set.sdiff_empty]
    exact (G.isClosed_ordinary s).preimage ((hw.comp continuous_fst).prodMk continuous_snd)

omit [∀ s i, Nonempty (A s i)] in
theorem isolated (h : G.Piece s Q B) (hu : u ∈ Q) :
    Isolated (G.ordinary s u) (B u) := by
  have hc : Continuous (fun x : Mix A s => ((),x)) := continuous_const.prodMk continuous_id
  exact ⟨h.sub _ hu, (h.closed continuous_const (fun _ => hu)).preimage hc,
    (h.other continuous_const (fun _ => hu)).preimage hc⟩

theorem stable (h : G.Piece s Q B) (hu : u ∈ Q) :
    ∀ᶠ v in 𝓝 u, v ∈ Q → ind (G.ordinary s v) (B v) = ind (G.ordinary s u) (B u) := by
  rw [← eventually_nhdsWithin_iff, nhdsWithin_eq_map_subtype_coe hu,eventually_map]
  have hw : Continuous (fun q : Q × Mix A s => (q.1.val,q.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hc := (G.continuous_ordinary s).comp hw
  simp only [Function.comp_def] at hc
  exact ind_locally_constant (G := fun t : Q => G.ordinary s t.val)
    (B := fun t => B t.val) hc (fun t => h.sub _ t.property)
    (h.closed continuous_subtype_val (fun t => t.property))
    (h.other continuous_subtype_val (fun t => t.property)) ⟨u,hu⟩

variable {f : (I → ℝ) → ℝ} {l r : I → ℝ}

omit [∀ s i, Nonempty (A s i)] in
theorem strict (h : G.Piece s Q B) (hu : u ∈ Q) (hf : Continuous f)
    (hlt : ∀ x ∈ B u, f (G.output u x) < a) :
    ∀ᶠ v in 𝓝 u, v ∈ Q → ∀ x ∈ B v, f (G.output v x) < a := by
  rw [← eventually_nhdsWithin_iff, nhdsWithin_eq_map_subtype_coe hu,eventually_map]
  have hw : Continuous (fun q : Q × Mix A s => (q.1.val,q.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hc := (hf.comp (G.continuous_output s)).comp hw
  simp only [Function.comp_def] at hc
  let p : Q := ⟨u,hu⟩
  have hh : ∀ᶠ v in 𝓝 p, ∀ x ∈ (Set.univ : Set (Mix A s)), x ∈ B v.val →
      f (G.output v.val x) < a := by
    refine isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun (v : Q) x => x ∈ B v.val → f (G.output v.val x) < a) ?_
    intro x _
    by_cases hx : x ∈ B u
    · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (hlt x hx))] with q hq
      exact fun _ => hq
    · have he := h.closed (w := fun t : Q => t.val) continuous_subtype_val (fun t => t.property)
      filter_upwards [he.isOpen_compl.mem_nhds (show (p,x) ∈ _ from hx)] with q hq
      exact fun hy => (hq hy).elim
  exact hh.mono (fun _ hv x => hv x (Set.mem_univ _))

omit [∀ s i, Nonempty (A s i)] in
theorem cut (h : G.Piece s Q B) (hf : Continuous f) (hp : C ∈ parts (below f l r a))
    (hm : ∀ v ∈ Q, ∀ x ∈ B v, G.output v x ∈ below f l r a) :
    G.Piece s Q (fun v => B v ∩ G.output v ⁻¹' C) where
  sub v hv _ hx := h.sub _ hv hx.1
  closed := by
    intro P _ w hw hq
    have hc : Continuous (fun q : P × Mix A s => (w q.1,q.2)) :=
      (hw.comp continuous_fst).prodMk continuous_snd
    have ho := (G.continuous_output s).comp hc
    simp only [Function.comp_def] at ho
    have eq : {q : P × Mix A s | q.2 ∈ B (w q.1) ∩ G.output (w q.1) ⁻¹' C} =
        {q | q.2 ∈ B (w q.1)} ∩ (fun q : P × Mix A s => G.output (w q.1) q.2) ⁻¹' closure C := by
      ext q
      exact ⟨fun hx => ⟨hx.1,subset_closure hx.2⟩,
        fun hx => ⟨hx.1,part_mem_of_closure hp (hm _ (hq _) _ hx.1) hx.2⟩⟩
    rw [eq]
    exact (h.closed hw hq).inter (isClosed_closure.preimage ho)
  other := by
    intro P _ w hw hq
    have hc : Continuous (fun q : P × Mix A s => (w q.1,q.2)) :=
      (hw.comp continuous_fst).prodMk continuous_snd
    have ho := (G.continuous_output s).comp hc
    simp only [Function.comp_def] at ho
    have eq : {q : P × Mix A s | q.2 ∈ G.rest s (fun v => B v ∩ G.output v ⁻¹' C) (w q.1)} =
        {q : P × Mix A s | q.2 ∈ G.rest s B (w q.1)} ∪
          ({q | q.2 ∈ B (w q.1)} ∩ (fun q : P × Mix A s => G.output (w q.1) q.2) ⁻¹'
            closure (below f l r a \ C)) := by
      ext q
      constructor
      · intro hx
        by_cases hb : q.2 ∈ B (w q.1)
        · exact Or.inr ⟨hb,subset_closure ⟨hm _ (hq _) _ hb,fun hy => hx.2 ⟨hb,hy⟩⟩⟩
        exact Or.inl ⟨hx.1,hb⟩
      rintro (⟨hx,hn⟩ | ⟨hx,hz⟩)
      · exact ⟨hx,fun hy => hn hy.1⟩
      refine ⟨h.sub _ (hq _) hx,fun hy => ?_⟩
      obtain ⟨O,hO,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (part_nhds hf hp hy.2)
      obtain ⟨z,hzo,hzt,hzn⟩ := mem_closure_iff_nhds.mp hz O hO
      exact hzn (hs ⟨hzo,hzt.1⟩)
    rw [eq]
    exact (h.other hw hq).union ((h.closed hw hq).inter (isClosed_closure.preimage ho))

end Piece
end

end MathEconLib.GameTheory.Stochastic.Game
end
