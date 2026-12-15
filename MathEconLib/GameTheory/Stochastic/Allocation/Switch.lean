/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Allocation.Groups
public import MathEconLib.GameTheory.Stochastic.Branch.Basic
public import MathEconLib.GameTheory.Stochastic.Rectangles

/-!
# Allocation Switch

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Filter Topology Discounted Index Occupation Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]

/-! The binary allocation rule, with the same offset for all colorings and
all nearby changes of the remaining inputs. -/
section
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}
variable {M : ∀ i, Finset (A s i)} {J K : Finset (∀ i, Finset (A s i))}
variable {H R X : Finset S} {w e z₁ z₀ : I → ℝ} {B : Block D η c V H R a w u}
variable {x : Mix A s}

/-- Number of critical rectangles contributing to a side of the split. -/
def switchCount (G : Game A) (s : S) (e : I → ℝ)
    (J : Finset (∀ i, Finset (A s i))) (X : Finset S) : ℕ :=
  (J.filter fun M => (G.switchRow s e M).One X).card

namespace Block
theorem Family.binary (h : B.Family s e J)
    (p : Poles (V s) (D.lo η s) (G.high s) a w e C L) (hne : C ≠ L) :
    ∃ q : ℝ, ∀ᶠ v in 𝓝 u, D.Inputs η v → ∀ (X : Finset S) (z₁ z₀ : I → ℝ),
      z₁ ∈ C → z₀ ∈ L →
      (∀ i, (z₁ i < z₀ i ↔ e i < 0) ∧ (z₀ i < z₁ i ↔ 0 < e i)) →
      (∀ t ∈ R, v t = if t ∈ X then z₁ else z₀) →
      G.allocation s v C = q + G.switchCount s e J X ∧
      G.allocation s v L = G.allocation s u (closure C ∪ closure L) -
        (q + G.switchCount s e J X) := by
  obtain ⟨q,hq⟩ := h.allocated p.plus p.minus hne p.plus_closure
  refine ⟨q,?_⟩
  filter_upwards [hq] with v hv hi X z₁ z₀ hz₁ hz₀ hz hw
  let K := J.filter fun M => (G.switchRow s e M).One X
  apply hv hi K (Finset.filter_subset _ _)
  intro M hm x hx
  rw [(h.1 M hm).output hx hw hz]
  by_cases hh : (G.switchRow s e M).One X
  · simpa only [K,Finset.mem_filter,hm,hh,true_and,↓reduceIte] using hz₁
  simpa only [K,Finset.mem_filter,hm,hh,true_and,↓reduceIte] using hz₀

/-- Assign the two representatives on the block and leave all other inputs fixed. -/
def paint (R X : Finset S) (z₁ z₀ : I → ℝ) (u : S → I → ℝ) (t : S) : I → ℝ :=
  if t ∈ R then (if t ∈ X then z₁ else z₀) else u t

omit [∀ s i, Nonempty (A s i)] in
theorem paint_near (B : Block D η c V H R a w u) {Q : Set (S → I → ℝ)} (hq : Q ∈ 𝓝 u) :
    ∃ T ∈ 𝓝 w, ∀ z₁ ∈ T, ∀ z₀ ∈ T, ∀ X, Q ∈ 𝓝 (paint R X z₁ z₀ u) := by
  have he : ∀ᶠ p : (I → ℝ) × (I → ℝ) in 𝓝 (w,w), ∀ X, paint R X p.1 p.2 u ∈ interior Q := by
    refine eventually_all.mpr fun X => ?_
    have hc : Continuous (fun p : (I → ℝ) × (I → ℝ) => paint R X p.1 p.2 u) := by
      refine continuous_pi fun t => ?_
      unfold paint
      split
      · split
        · exact continuous_fst
        · exact continuous_snd
      exact continuous_const
    have eq : paint R X w w u = u := by
      funext t
      by_cases ht : t ∈ R
      · simp [paint,ht,B.fixed _ (B.sub ht)]
      simp [paint,ht]
    exact hc.continuousAt.eventually (isOpen_interior.eventually_mem
      (show paint R X w w u ∈ interior Q by rw [eq]; exact mem_interior_iff_mem_nhds.mpr hq))
  rw [nhds_prod_eq] at he
  obtain ⟨T,ht,W,hw,hh⟩ := Filter.mem_prod_iff.mp he
  exact ⟨T ∩ W,inter_mem ht hw,fun _ hz₁ _ hz₀ X =>
    mem_interior_iff_mem_nhds.mp (hh (show (_,_) ∈ T ×ˢ W from ⟨hz₁.1,hz₀.2⟩) X)⟩

variable {P N : S → Set (I → ℝ)}
variable {J₀ : ∀ t, Finset (∀ i, Finset (A t i))}

/-- Common choices for the entire block. The input after freezing belongs to
any prescribed neighborhood of the reference input. The allocation remains
valid for subsequent perturbations that preserve the frozen labels. -/
theorem binary (B : Block D η c V H R a w u)
    (h : ∀ s ∈ R, B.Family s e (J₀ s))
    (p : ∀ s ∈ R, Poles (V s) (D.lo η s) (G.high s) a w e (P s) (N s))
    (hne : ∀ s ∈ R, P s ≠ N s) {Q : Set (S → I → ℝ)} (hq : Q ∈ 𝓝 u) :
    ∃ (q : S → ℝ) (z₁ z₀ : I → ℝ),
      (∀ s ∈ R, z₁ ∈ P s ∧ z₀ ∈ N s ∧ ∀ i,
        (D.lo η s i < z₁ i ∧ z₁ i < G.high s i) ∧ (D.lo η s i < z₀ i ∧ z₀ i < G.high s i)) ∧
      (∀ i, (z₁ i < z₀ i ↔ e i < 0) ∧ (z₀ i < z₁ i ↔ 0 < e i)) ∧
      ∀ X, Q ∈ 𝓝 (paint R X z₁ z₀ u) ∧
        ∀ᶠ v in 𝓝 (paint R X z₁ z₀ u), D.Inputs η v →
          (∀ t ∈ R, v t = if t ∈ X then z₁ else z₀) → ∀ s ∈ R,
          G.allocation s v (P s) = q s + G.switchCount s e (J₀ s) X ∧
          G.allocation s v (N s) = G.allocation s u (closure (P s) ∪ closure (N s)) -
            (q s + G.switchCount s e (J₀ s) X) := by
  choose! q hq' using fun s hs => (h s hs).binary (p s hs) (hne s hs)
  have he := (eventually_all_finset R).mpr hq'
  obtain ⟨T,ht,ht'⟩ := B.paint_near (inter_mem hq he)
  obtain ⟨z₁,hz₁,z₀,hz₀,hm,hz⟩ := B.representatives p ht
  refine ⟨q,z₁,z₀,hm,hz,fun X => ?_⟩
  have hh := ht' _ hz₁ _ hz₀ X
  refine ⟨mem_of_superset hh Set.inter_subset_left,?_⟩
  filter_upwards [hh] with v hv hi hw s hs
  exact hv.2 s hs hi X z₁ z₀ (hm s hs).1 (hm s hs).2.1 hz hw

end Block
end

/-! At the start of an event, each unresolved upper component is either
the closure of one incoming component or contains the common critical label.
A block of pending states is either all births or all binary switches. -/
section
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}
variable {H R : Finset S} {w e : I → ℝ} {B : Block D η c V H R a w u}
variable {P N : S → Set (I → ℝ)} {q n : S → ℝ}

namespace Data

/-- The indicated region remains a single component. -/
def Single (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) (a : ℝ)
    (s : S) (L : Set (I → ℝ)) : Prop :=
  ∃ C ∈ parts (below (V s) (D.lo η s) (G.high s) a), L = closure C

/-- A component with two distinct branches below the critical level. -/
structure Fork (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) (a : ℝ)
    (s : S) (w : I → ℝ) (L : Set (I → ℝ)) : Prop where
  peak : w ∈ peaks (V s) (D.lo η s) (G.high s) a
  shape : L = {w} ∨ ∃ C T, C ∈ parts (below (V s) (D.lo η s) (G.high s) a) ∧
    T ∈ parts (below (V s) (D.lo η s) (G.high s) a) ∧ C ≠ T ∧
    L = closure C ∪ closure T ∧ w ∈ closure C ∧ w ∈ closure T

theorem Fork.mem (h : D.Fork η V a s w L) : w ∈ L := by
  rcases h.shape with he | ⟨C,T,_,_,_,he,hw,_⟩
  · rw [he]; exact rfl
  rw [he]; exact Or.inl hw

theorem Fork.approach (h : D.Fork η V a s w L)
    (hc : C ∈ parts (below (V s) (D.lo η s) (G.high s) a)) (hcl : closure C ⊆ L) :
    w ∈ closure C := by
  obtain ⟨x,hx⟩ := part_nonempty hc
  have hh := hcl (subset_closure hx)
  rcases h.shape with he | ⟨A,T,ha,ht,_,he,hwa,hwt⟩
  · have eq : x = w := Set.mem_singleton_iff.mp (he ▸ hh)
    exact eq ▸ subset_closure hx
  rw [he] at hh
  rcases hh with hh | hh
  · rwa [part_eq_of_meet hc ha hx (part_mem_of_closure ha (part_subset hc hx) hh)]
  rwa [part_eq_of_meet hc ht hx (part_mem_of_closure ht (part_subset hc hx) hh)]

theorem Fork.branches (h : D.Fork η V a s w L)
    (p : Poles (V s) (D.lo η s) (G.high s) a w e C T) (hl : L ≠ {w}) :
    C ≠ T ∧ L = closure C ∪ closure T := by
  obtain ⟨A,Y,ha,hy,ne,he,hwa,hwy⟩ := h.shape.resolve_left hl
  refine ⟨p.distinct ha hy hwa hwy ne,?_⟩
  rcases p.cover A ha hwa with rfl | rfl <;> rcases p.cover Y hy hwy with h' | h'
  · exact (ne h'.symm).elim
  · rwa [h'] at he
  · rw [he,h',Set.union_comm]
  exact (ne h'.symm).elim

theorem Upper.fork (h : D.Upper η V a U) (l : G.Landscape D η c V) (hs : ¬ G.Statewise s)
    (hn : ¬ D.Single η V a s (U s)) : ∃ w, D.Fork η V a s w (U s) := by
  cases l.generic.classify l.potential.smooth ((h s).2 hs) with
  | birth x hp he => exact ⟨x,hp,Or.inl he⟩
  | single C hc he => exact (hn ⟨C,hc,he⟩).elim
  | merger x d C T hp _ _ hc ht ne he hi =>
    have hx : x ∈ closure C ∩ closure T := hi.symm ▸ (Set.mem_singleton x)
    exact ⟨x,hp,Or.inr ⟨_,_,hc,ht,ne,he,hx⟩⟩

theorem Upper.pending (h : D.Upper η V a U) (l : G.Landscape D η c V) :
    ∃ (H : Finset S) (w : I → ℝ), (∀ s ∈ H, ¬ G.Statewise s ∧ D.Fork η V a s w (U s)) ∧
      ∀ s ∉ H, ¬ G.Statewise s → D.Single η V a s (U s) := by
  let H := Finset.univ.filter fun s => ¬ G.Statewise s ∧ ¬ D.Single η V a s (U s)
  have ex (s) (hs : s ∈ H) : ∃ w, D.Fork η V a s w (U s) :=
    h.fork l (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp hs).2.2
  have single (s) (hs : s ∉ H) (hu : ¬ G.Statewise s) : D.Single η V a s (U s) :=
    by_contra fun hn => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,hn⟩)
  by_cases hn : H.Nonempty
  · obtain ⟨s,hs⟩ := hn
    obtain ⟨w,hw⟩ := ex s hs
    refine ⟨H,w,fun t ht => ⟨(Finset.mem_filter.mp ht).2.1,?_⟩,single⟩
    obtain ⟨v,hv⟩ := ex t ht
    exact (l.generic.peak_eq hv.peak hw.peak) ▸ hv
  exact ⟨H,0,fun _ hs => (hn ⟨_,hs⟩).elim,single⟩
end Data

namespace Block

theorem forks (B : Block D η c V H R a w u) (h : D.Upper η V a U)
    (hf : ∀ t ∈ R, D.Fork η V a t w (U t)) :
    (∀ t ∈ R, U t = {w}) ∨ ∃ (e : I → ℝ) (P N : S → Set (I → ℝ)),
      ∀ t ∈ R, Down D η V t w e ∧
        Poles (V t) (D.lo η t) (G.high t) a w e (P t) (N t) ∧
        P t ≠ N t ∧ U t = closure (P t) ∪ closure (N t) := by
  by_cases hh : ∀ t ∈ R, U t = {w}
  · exact Or.inl hh
  push Not at hh
  obtain ⟨s,hs,hn⟩ := hh
  obtain ⟨C,T,hc,_,_,_,hw,_⟩ := (hf s hs).shape.resolve_left hn
  obtain ⟨e,he⟩ := B.down_of_incoming hs hc hw
  obtain ⟨P,N,hp⟩ := B.branches hs he
  refine Or.inr ⟨e,P,N,fun t ht => ⟨B.down_of_down hs ht he,hp t ht,
    (hf t ht).branches (hp t ht) ?_⟩⟩
  intro eq
  have hm := (hp t ht).plus
  have sub := closure_into_through (B.land.potential.smooth t).continuous hm
    ((h t).2 (B.unsolved _ (B.sub ht))) (hp t ht).plus_closure (hf t ht).mem
  obtain ⟨x,hx⟩ := part_nonempty hm
  have ex : x = w := Set.mem_singleton_iff.mp (eq ▸ sub (subset_closure hx))
  exact (show V t x < a from (part_subset hm hx).2).ne (by rw [ex,B.level t (B.sub ht)])

end Block
end

/-! A partially frozen tuple at one event. Later input changes preserve the
indices already made positive. Single-component states are recorded separately
because their indices can be evaluated at the completed tuple. -/
section
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}
variable {H R : Finset S} {w e : I → ℝ} {B : Block D η c V H R a w u}
variable {P N : S → Set (I → ℝ)} {q n : S → ℝ}

/-- Changes in the selected regions at a critical height. -/
structure Event (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ) (a : ℝ)
    (U : S → Set (I → ℝ)) (n : S → ℝ) : Prop where
  land : G.Landscape D η c V
  height : 0 < a
  upper : D.Upper η V a U
  pos : ∀ s, ¬ G.Statewise s → 0 < n s
  value : ∀ u, (∀ t, u t ∈ U t) → ∀ s, ¬ G.Statewise s → n s = G.allocation s u (U s)

/-- Previously selected non-single allocations must remain positive. -/
def StableAt (G : Game A) (D : G.Data) (η : ℝ) (U W : S → Set (I → ℝ))
    (H : Finset S) (u v : S → I → ℝ) : Prop :=
  D.Inputs η v → (∀ t ∉ H, v t = u t) → ∀ s ∉ H, ¬ G.Statewise s →
    U s ≠ closure (W s) → 0 < G.allocation s v (W s)

/-- Data shared by all simultaneous changes at one critical point. -/
structure Phase (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ) (a : ℝ)
    (U : S → Set (I → ℝ)) (n : S → ℝ) (w : I → ℝ) (H : Finset S)
    (u : S → I → ℝ) (W : S → Set (I → ℝ)) : Prop extends Pending D η c V H a w u where
  event : Event D η c V a U n
  pending : ∀ s ∈ H, D.Fork η V a s w (U s)
  solved : ∀ s, G.Statewise s → W s = {D.v s}
  frozen : ∀ s ∉ H, ¬ G.Statewise s →
    W s ∈ parts (below (V s) (D.lo η s) (G.high s) a) ∧ u s ∈ W s ∧ closure (W s) ⊆ U s
  stable : ∀ᶠ v in 𝓝 u, G.StableAt D η U W H u v

namespace Event

theorem start (E : Event D η c V a U n) :
    ∃ (w : I → ℝ) (H : Finset S) (u : S → I → ℝ) (W : S → Set (I → ℝ)),
      Phase D η c V a U n w H u W ∧ ∀ s ∉ H, U s = closure (W s) := by
  obtain ⟨H,w,hp,hf⟩ := E.upper.pending E.land
  have ex (s) : ∃ (x : I → ℝ) (C : Set (I → ℝ)), (s ∈ H → x = w) ∧
      (G.Statewise s → x = D.v s ∧ C = {D.v s}) ∧
      (s ∉ H → ¬ G.Statewise s → C ∈ parts (below (V s) (D.lo η s) (G.high s) a) ∧
        x ∈ C ∧ (∀ i, D.lo η s i < x i) ∧ U s = closure C) := by
    by_cases hs : s ∈ H
    · exact ⟨w,U s,fun _ => rfl,fun hn => ((hp _ hs).1 hn).elim,fun hn => (hn hs).elim⟩
    by_cases ht : G.Statewise s
    · exact ⟨D.v s,{D.v s},fun hn => (hs hn).elim,fun _ => ⟨rfl,rfl⟩,
        fun _ hn => (hn ht).elim⟩
    obtain ⟨C,hc,he⟩ := hf s hs ht
    obtain ⟨y,hy⟩ := part_nonempty hc
    have hc' := part_interior_approx (E.land.potential.smooth s).continuous
      (D.nondegenerate E.land.small.1.le s) hc (subset_closure hy)
    obtain ⟨x,_,hx,hi⟩ := mem_closure_iff_nhds.mp hc' _ univ_mem
    exact ⟨x,C,fun hn => (hs hn).elim,fun hn => (ht hn).elim,
      fun _ _ => ⟨hc,hx,fun i => (hi i).1,he⟩⟩
  choose u W fixed sol low using ex
  have hun (s) : u s ∈ U s := by
    by_cases hs : s ∈ H
    · rw [fixed s hs]
      exact (hp _ hs).2.mem
    by_cases ht : G.Statewise s
    · rw [(sol _ ht).1,(E.upper s).1 ht]
      exact rfl
    obtain ⟨_,hx,_,he⟩ := low _ hs ht
    rw [he]
    exact subset_closure hx
  have he (s) (hs : s ∉ H) : U s = closure (W s) := by
    by_cases ht : G.Statewise s
    · rw [(sol _ ht).2,(E.upper s).1 ht,closure_singleton]
    exact (low s hs ht).2.2.2
  have P : Pending D η c V H a w u := by
    refine ⟨E.land,E.height,fun _ hs => (hp _ hs).1,fun _ hs => (hp _ hs).2.peak.2.1,
      fun _ hs => (hp _ hs).2.peak.2.2,E.upper.inputs hun,fixed,?_,?_⟩
    · intro s hs
      unfold live
      split
      · exact E.height
      · obtain ⟨hc,hx,_⟩ := low s hs ‹_›
        exact (part_subset hc hx).2
    intro s hs i
    by_cases ht : G.Statewise s
    · rw [(sol s ht).1]
      exact (sub_lt_self _ E.land.small.1).trans_le (D.floor_le _ ht _)
    exact (low s hs ht).2.2.1 i
  exact ⟨w,H,u,W,⟨P,E,fun _ hs => (hp _ hs).2,fun _ ht => (sol _ ht).2,
    fun _ hs ht => ⟨(low _ hs ht).1,(low _ hs ht).2.1,(he _ hs).ge⟩,
    Eventually.of_forall fun _ _ _ _ hs _ hn => (hn (he _ hs)).elim⟩,he⟩

end Event

namespace Phase
variable (F : Phase D η c V a U n w H u W)
include F

theorem mem (s : S) : u s ∈ U s := by
  by_cases hs : s ∈ H
  · rw [F.fixed _ hs]; exact (F.pending _ hs).mem
  by_cases ht : G.Statewise s
  · rw [(F.inputs _).1 ht,(F.event.upper _).1 ht]; exact rfl
  exact (F.frozen _ hs ht).2.2 (subset_closure (F.frozen _ hs ht).2.1)

theorem worth (s : S) (hs : ¬ G.Statewise s) : n s = G.allocation s u (U s) :=
  F.event.value u F.mem s hs

theorem finish (h : H = ∅) :
    ∃ hw : D.Tuple η V a W, W ≤ U ∧ ∀ s, ¬ G.Statewise s → 0 < hw.N s := by
  have out (s : S) : s ∉ H := by simp [h]
  have hw : D.Tuple η V a W := fun s => ⟨F.solved s,fun ht => (F.frozen s (out s) ht).1⟩
  have hwu : W ≤ U := by
    intro s
    by_cases ht : G.Statewise s
    · rw [F.solved s ht,(F.event.upper _).1 ht]
    exact subset_closure.trans (F.frozen s (out s) ht).2.2
  have hu (s) : u s ∈ W s := by
    by_cases ht : G.Statewise s
    · rw [F.solved s ht,(F.inputs _).1 ht]; exact rfl
    exact (F.frozen s (out s) ht).2.1
  refine ⟨hw,hwu,fun s hs => ?_⟩
  by_cases he : U s = closure (W s)
  · rw [hw.single F.land F.height hs hwu he (n := n s) (fun u hv => F.event.value u hv s hs)]
    exact F.event.pos s hs
  rw [hw.N_eq F.land F.height hu hs]
  exact F.stable.self_of_nhds F.inputs (fun _ _ => rfl) _ (out _) hs he

end Phase
end

section
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}
variable {H R : Finset S} {w e : I → ℝ} {B : Block D η c V H R a w u}
variable {P N : S → Set (I → ℝ)} {q n : S → ℝ}
variable {F : Phase D η c V a U n w H u W} {z : S → I → ℝ} {M : S → Set (I → ℝ)}

namespace Phase

/-- Allowed continuation labels during this phase. -/
def window (_F : Phase D η c V a U n w H u W) : Set (S → I → ℝ) :=
  {v | G.StableAt D η U W H u v}

/-- Replace the chosen regions on the specified block of states. -/
def add (R : Finset S) (M W : S → Set (I → ℝ)) (s : S) := if s ∈ R then M s else W s

/-- Local change to the tuple on one block. -/
structure Step (F : Phase D η c V a U n w H u W) (R : Finset S)
    (z : S → I → ℝ) (M : S → Set (I → ℝ)) : Prop where
  ne : R.Nonempty
  sub : R ⊆ H
  unchanged : ∀ s ∉ R, z s = u s
  near : F.window ∈ 𝓝 z
  choices : ∀ s ∈ R, M s ∈ parts (below (V s) (D.lo η s) (G.high s) a) ∧
    closure (M s) ⊆ U s ∧ z s ∈ M s ∧ (∀ i, D.lo η s i < z s i)
  stable : ∀ᶠ v in 𝓝 z, D.Inputs η v → (∀ t ∈ R, v t = z t) →
    ∀ s ∈ R, 0 < G.allocation s v (M s)

theorem Step.smaller (r : F.Step R z M) : (H \ R).card < H.card := by
  obtain ⟨s,hs⟩ := r.ne
  exact Finset.card_lt_card ⟨Finset.sdiff_subset,
    fun h => (Finset.mem_sdiff.mp (h (r.sub hs))).2 hs⟩

theorem Step.advance (r : F.Step R z M) :
    Phase D η c V a U n w (H \ R) z (add R M W) := by
  have hm (s : S) : z s ∈ U s := by
    by_cases hs : s ∈ R
    · exact (r.choices _ hs).2.1 (subset_closure (r.choices _ hs).2.2.1)
    rw [r.unchanged _ hs]
    exact F.mem s
  have P : Pending D η c V (H \ R) a w z := by
    refine ⟨F.land,F.height,fun t ht => F.unsolved t (Finset.sdiff_subset ht),
      fun t ht => F.level t (Finset.sdiff_subset ht),
      fun t ht => F.stat t (Finset.sdiff_subset ht),F.event.upper.inputs hm,?_,?_,?_⟩
    · intro t ht
      obtain ⟨ht,htr⟩ := Finset.mem_sdiff.mp ht
      rw [r.unchanged t htr,F.fixed t ht]
    · intro t ht
      by_cases htr : t ∈ R
      · simp only [live,F.unsolved t (r.sub htr),↓reduceIte]
        exact (part_subset (r.choices t htr).1 (r.choices t htr).2.2.1).2
      rw [r.unchanged t htr]
      exact F.low t fun h => ht (Finset.mem_sdiff.mpr ⟨h,htr⟩)
    intro t ht i
    by_cases htr : t ∈ R
    · exact (r.choices t htr).2.2.2 i
    rw [r.unchanged t htr]
    exact F.inside t (fun h => ht (Finset.mem_sdiff.mpr ⟨h,htr⟩)) i
  refine ⟨P,F.event,fun t ht => F.pending t (Finset.sdiff_subset ht),?_,?_,?_⟩
  · intro s hs
    have hn : s ∉ R := fun hr => F.unsolved s (r.sub hr) hs
    simpa only [add,hn,↓reduceIte] using F.solved s hs
  · intro s hs ht
    by_cases hr : s ∈ R
    · obtain ⟨hp,hc,hz,_⟩ := r.choices s hr
      simp only [add,hr,↓reduceIte]
      exact ⟨hp,hz,hc⟩
    simp only [add,hr,↓reduceIte,r.unchanged s hr]
    exact F.frozen s (fun h => hs (Finset.mem_sdiff.mpr ⟨h,hr⟩)) ht
  filter_upwards [r.near,r.stable] with v hv hv' hi hz s hs ht he
  by_cases hr : s ∈ R
  · simp only [add,hr,↓reduceIte]
    exact hv' hi (fun _ h => hz _ (fun h' => (Finset.mem_sdiff.mp h').2 h)) _ hr
  simp only [add,hr,↓reduceIte] at he ⊢
  exact hv hi (fun t hn => (hz t (fun hh => hn (Finset.sdiff_subset hh))).trans
    (r.unchanged t (fun h => hn (r.sub h)))) s
      (fun h => hs (Finset.mem_sdiff.mpr ⟨h,hr⟩)) ht he

theorem transient (F : Phase D η c V a U n w H u W)
    (hs : s ∈ H) (hno : ∀ x ∈ eqSet (G.ordinary s u), ¬ G.Stays H x) :
    ∃ z M, F.Step {s} z M := by
  have val := (F.event.pos s (F.unsolved _ hs)).trans_eq (F.worth s (F.unsolved _ hs))
  obtain ⟨C,hc,hcu,hp⟩ := F.toPending.transient F.event.upper F.mem hs val hno
  have hw := (F.pending s hs).approach hc hcu
  have hcl := part_interior_approx (F.land.potential.smooth s).continuous
    (D.nondegenerate F.land.small.1.le s) hc hw
  let Z := {v | D.Inputs η v → 0 < G.allocation s v C}
  let f : (I → ℝ) → S → I → ℝ := fun y => Function.update u s y
  have hf : Continuous f := (continuous_update (A := fun _ : S => I → ℝ) s).comp
    ((continuous_const (y := u)).prodMk continuous_id)
  have he : f w = u := by rw [← F.fixed s hs]; exact Function.update_eq_self _ _
  have hn : f ⁻¹' interior (F.window ∩ Z) ∈ 𝓝 w := by
    apply hf.continuousAt.preimage_mem_nhds
    rw [he]
    exact isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (inter_mem F.stable hp))
  obtain ⟨y,hy,hyc,hyb⟩ := mem_closure_iff_nhds.mp hcl _ hn
  have nh : F.window ∩ Z ∈ 𝓝 (f y) := mem_interior_iff_mem_nhds.mp hy
  refine ⟨f y, fun _ => C, Finset.singleton_nonempty _, Finset.singleton_subset_iff.mpr hs,
    fun t ht => Function.update_of_ne
      (show t ≠ s from fun h => ht (Finset.mem_singleton.mpr h)) _ _,
    mem_of_superset nh Set.inter_subset_left,?_,?_⟩
  · intro t ht
    obtain rfl := Finset.mem_singleton.mp ht
    simp only [f,Function.update_self]
    exact ⟨hc,hcu,hyc,fun i => (hyb i).1⟩
  filter_upwards [nh] with v hv hi _ t ht
  obtain rfl := Finset.mem_singleton.mp ht
  exact hv.2 hi

end Phase
end

/-! A binary block can be frozen after any choice passing the switching
tests. In particular there is always a choice preserving positivity alone. -/
section
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}
variable {H R : Finset S} {w e : I → ℝ} {B : Block D η c V H R a w u}
variable {P N : S → Set (I → ℝ)} {q n : S → ℝ}

namespace Phase

variable {F : Phase D η c V a U n w H u W} {X Y : Finset S}

/-- Every pending state has a top equilibrium. -/
def AllTop (_F : Phase D η c V a U n w H u W) : Prop :=
  ∀ s ∈ H, ∃ x ∈ eqSet (G.ordinary s u), G.Stays H x

/-- Appearance of a component at a local minimum. -/
def Birth (F : Phase D η c V a U n w H u W) (R : Finset S) : Prop :=
  Block D η c V H R a w u ∧ (∀ t ∈ R, U t = {w}) ∧ F.AllTop

/-- Two possible branches and the index contributions for a switching block. -/
structure Switch (F : Phase D η c V a U n w H u W) (R : Finset S) where
  block : Block D η c V H R a w u
  top : F.AllTop
  /-- Direction distinguishing the two branches. -/
  e : I → ℝ
  /-- Positive branch at each state. -/
  pos : S → Set (I → ℝ)
  /-- Negative branch at each state. -/
  neg : S → Set (I → ℝ)
  down : ∀ s ∈ R, Down D η V s w e
  poles : ∀ s ∈ R, Poles (V s) (D.lo η s) (G.high s) a w e (pos s) (neg s)
  ne : ∀ s ∈ R, pos s ≠ neg s
  union_eq : ∀ s ∈ R, U s = closure (pos s) ∪ closure (neg s)
  /-- Critical rectangles participating in the split. -/
  J : ∀ t, Finset (∀ i, Finset (A t i))
  fam : ∀ s ∈ R, block.Family s e (J s)
  /-- Fixed index contribution away from the critical rectangles. -/
  q : S → ℝ
  /-- Representative payoff on the positive side. -/
  z₁ : I → ℝ
  /-- Representative payoff on the negative side. -/
  z₀ : I → ℝ
  inside : ∀ s ∈ R, z₁ ∈ pos s ∧ z₀ ∈ neg s ∧ ∀ i,
    (D.lo η s i < z₁ i ∧ z₁ i < G.high s i) ∧ (D.lo η s i < z₀ i ∧ z₀ i < G.high s i)
  order : ∀ i, (z₁ i < z₀ i ↔ e i < 0) ∧ (z₀ i < z₁ i ↔ 0 < e i)
  rule : ∀ X, F.window ∈ 𝓝 (Block.paint R X z₁ z₀ u) ∧
    ∀ᶠ v in 𝓝 (Block.paint R X z₁ z₀ u), D.Inputs η v →
      (∀ t ∈ R, v t = if t ∈ X then z₁ else z₀) → ∀ s ∈ R,
      G.allocation s v (pos s) = q s + G.switchCount s e (J s) X ∧
      G.allocation s v (neg s) = n s - (q s + G.switchCount s e (J s) X)

theorem split (F : Phase D η c V a U n w H u W)
    (ht : F.AllTop) (B : Block D η c V H R a w u) :
    F.Birth R ∨ Nonempty (F.Switch R) := by
  rcases B.forks F.event.upper (fun _ hs => F.pending _ (B.sub hs)) with hb | ⟨e,P,N,h⟩
  · exact Or.inl ⟨B,hb,ht⟩
  have hd (s) (hs : s ∈ R) := (h s hs).1
  have hp (s) (hs : s ∈ R) := (h s hs).2.1
  have hn (s) (hs : s ∈ R) := (h s hs).2.2.1
  have he (s) (hs : s ∈ R) := (h s hs).2.2.2
  choose! J hJ using fun s hs => B.rectangles hs (hd s hs)
  obtain ⟨q,z₁,z₀,hi,ho,hr⟩ := B.binary hJ hp hn (Q := F.window) F.stable
  refine Or.inr ⟨⟨B,ht,e,P,N,hd,hp,hn,he,J,hJ,q,z₁,z₀,hi,ho,fun X => ⟨(hr X).1,?_⟩⟩⟩
  filter_upwards [(hr X).2] with v hv hv' hw s hs
  rw [F.worth s (F.unsolved _ (B.sub hs)),he s hs]
  exact hv hv' hw s hs

namespace Switch
variable (L : F.Switch R)

/-- Positive branch index from the fixed contribution and the critical rows. -/
def rowValue (s : S) (X : Finset S) := L.q s + G.switchCount s L.e (L.J s) X

/-- Index assigned to the selected branch. -/
def value (s : S) (X : Finset S) :=
  if s ∈ X then L.rowValue s X else n s - L.rowValue s X

/-- Region selected according to membership in the positive block. -/
def side (X : Finset S) (s : S) := if s ∈ X then L.pos s else L.neg s

/-- Continuation payoffs obtained by assigning the branch representatives. -/
def labels (X : Finset S) := Block.paint R X L.z₁ L.z₀ u

theorem mono (s : S) (h : X ⊆ Y) : L.rowValue s X ≤ L.rowValue s Y := by
  unfold rowValue
  apply add_le_add_right
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro M hm
  obtain ⟨hm,hx⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr ⟨hm,(G.switchRow s L.e M).mono h hx⟩

theorem positive :
    ∃ X ⊆ R, ∀ s ∈ R, 0 < L.value s X := by
  let Good (X : Finset S) := X ⊆ R ∧ ∀ s ∈ X, 0 < L.rowValue s X
  obtain ⟨X,hx,hmax⟩ := Finset.exists_max_image (R.powerset.filter Good) Finset.card
    ⟨∅,by simp [Good]⟩
  obtain ⟨hxr,hg⟩ := (Finset.mem_filter.mp hx).2
  refine ⟨X,hxr,fun s hs => ?_⟩
  unfold value
  split
  · exact hg _ ‹_›
  next hn =>
    by_contra! h
    have hpos := F.event.pos _ (F.unsolved _ (L.block.sub hs))
    have hi := Finset.insert_subset_iff.mpr ⟨hs,hxr⟩
    have hgood : Good (insert s X) := by
      refine ⟨hi,fun t ht => lt_of_lt_of_le ?_ (L.mono t (Finset.subset_insert s X))⟩
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hpos.trans_le (sub_nonpos.mp h)
      exact hg t ht
    have hh := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hi,hgood⟩)
    rw [Finset.card_insert_of_notMem hn] at hh
    exact (Nat.not_succ_le_self _ hh)

theorem freeze (h : ∀ s ∈ R, 0 < L.value s X) :
    F.Step R (L.labels X) (L.side X) := by
  refine ⟨L.block.bottom.1,L.block.sub,fun t ht => by simp [labels,Block.paint,ht],
    (L.rule X).1,?_,?_⟩
  · intro s hs
    rw [L.union_eq s hs]
    by_cases hX : s ∈ X
    · simp only [side,labels,Block.paint,hs,hX,↓reduceIte]
      exact ⟨(L.poles _ hs).plus,Set.subset_union_left,(L.inside _ hs).1,
        fun i => ((L.inside _ hs).2.2 i).1.1⟩
    simp only [side,labels,Block.paint,hs,hX,↓reduceIte]
    exact ⟨(L.poles _ hs).minus,Set.subset_union_right,(L.inside _ hs).2.1,
      fun i => ((L.inside _ hs).2.2 i).2.1⟩
  filter_upwards [(L.rule X).2] with v hv hi hw s hs
  obtain ⟨hp,hn⟩ := hv hi (fun t ht => by rw [hw t ht]; simp [labels,Block.paint,ht]) s hs
  by_cases hx : s ∈ X <;> simpa only [side,value,rowValue,hx,↓reduceIte,hp,hn] using h s hs

end Switch
end Phase
end

end MathEconLib.GameTheory.Stochastic.Game
end
