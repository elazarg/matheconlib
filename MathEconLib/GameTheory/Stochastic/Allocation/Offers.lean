/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Branch.Regular

/-!
# Allocation Offers

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Filter Topology Discounted Index Occupation Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}

/-! Restricted top rows for a binary switch. State-dependent action sets
are tagged only for the finite switching lemma. The overlap graph uses
the intersection of retained actions, not all actions of the top row. -/
section
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}
variable {H R : Finset S} {w e : I → ℝ} {B : Block D η c V H R a w u}
variable {P N : S → Set (I → ℝ)} {q n : S → ℝ}
variable {F : Phase D η c V a U n w H u W} {X Y E K : Finset S}

namespace Phase.Switch
variable {L : F.Switch R}
open Switching Finset

/-- Rows available for each split together with the actions kept in each row. -/
structure Offers (L : F.Switch R) where
  /-- Admissible action rectangles for a split and a block. -/
  rows : ∀ s, Finset S → Finset S → Finset (∀ i, Finset (A s i))
  /-- Retained state and action pairs in a rectangle. -/
  keep : ∀ s, Finset S → Finset S → (∀ i, Finset (A s i)) → Finset (Σ t, Joint A t)
  valid : ∀ {s X K M}, X ⊆ R → K ⊆ R → s ∈ K → (Disjoint K X ∨ K ⊆ X) →
    M ∈ rows s X K → M ∈ L.J s ∧ (G.switchRow s L.e M).Witness X K (keep s X K M)

namespace Offers

variable (O : L.Offers)

/-- Edge witnessed by a row and an action retained by both offers. -/
def arc (X Y E K : Finset S) (s t : S) : Prop :=
  ∃ M ∈ O.rows s X E ∩ O.rows s Y K, ∃ d ∈ O.keep s X E M ∩ O.keep s Y K M,
    G.destination d = t

/-- Pairing exclusion need only be shown on a sink for the retained graph. -/
def Pairing : Prop :=
  ∀ {X Y E K : Finset S}, Y ⊆ R → X ⊆ Y → E ⊆ Y \ X → K ⊆ Y \ X →
    ∀ C ⊆ E ∩ K, FiniteGraph.Bottom (O.arc X Y E K) C →
      ∃ s ∈ C, ((O.rows s X E ∩ O.rows s Y K).card : ℝ) < n s

theorem overlap (pair : O.Pairing) (yr : Y ⊆ R) (xy : X ⊆ Y)
    (ey : E ⊆ Y \ X) (ky : K ⊆ Y \ X) (h : (E ∩ K).Nonempty) :
    ∃ s ∈ E ∩ K, ((O.rows s X E ∩ O.rows s Y K).card : ℝ) < n s := by
  obtain ⟨eyn,ex⟩ := subset_sdiff.mp ey
  obtain ⟨kyn,_⟩ := subset_sdiff.mp ky
  have closed : FiniteGraph.ClosedUnder (O.arc X Y E K) (E ∩ K) := by
    rintro s hs t ⟨M,hm,d,hd,rfl⟩
    obtain ⟨se,sk⟩ := mem_inter.mp hs
    obtain ⟨ml,mh⟩ := mem_inter.mp hm
    have low := (O.valid (xy.trans yr) (eyn.trans yr) se (.inl ex) ml).2
    have high := (O.valid yr (kyn.trans yr) sk (.inr kyn) mh).2
    exact ((G.switchRow _ _ _).retained ey ky low high).2.2 d hd
  obtain ⟨C,hc,hb⟩ := FiniteGraph.bottom_exists _ h closed
  obtain ⟨s,hs,hsmall⟩ := pair yr xy ey ky C hc hb
  exact ⟨s,hc hs,hsmall⟩

/-- A rectangle paired with its state. -/
abbrev Tag (A : S → I → Type) := Σ s, ∀ i, Finset (A s i)

/-- Attach the same state to every rectangle in the set. -/
def tag (s : S) (J : Finset (∀ i, Finset (A s i))) : Finset (Tag A) :=
  J.image (Sigma.mk s)

omit [DecidableEq I] [Fintype S] [∀ s i, Nonempty (A s i)] [∀ s i, Fintype (A s i)] in
theorem card_tag (s : S) (J : Finset (∀ i, Finset (A s i))) : (tag s J).card = J.card :=
  card_image_of_injective _ fun _ _ he => eq_of_heq (Sigma.mk.inj he).2

omit [DecidableEq I] [Fintype S] [∀ s i, Nonempty (A s i)] [∀ s i, Fintype (A s i)] in
theorem tag_inter (s : S) (J M : Finset (∀ i, Finset (A s i))) :
    tag s J ∩ tag s M = tag s (J ∩ M) := by
  exact (Finset.image_inter _ _ (fun _ _ he => eq_of_heq (Sigma.mk.inj he).2)).symm

/-- Tagged rows contributing to the high count. -/
def counts (L : F.Switch R) (s : S) (X : Finset S) : Finset (Tag A) :=
  if s ∈ R then tag s ((L.J s).filter fun M => (G.switchRow s L.e M).One X) else ∅

/-- Tagged rows supplied by the offer. -/
def supplied (s : S) (X E : Finset S) : Finset (Tag A) :=
  if X ⊆ R ∧ E ⊆ R then tag s (O.rows s X E) else ∅

/-- Finite switching problem induced by the offers and their pairing bound. -/
def data (pair : O.Pairing) : Switching.Data S (Tag A) where
  N s := if s ∈ R then n s else 1
  p s := if s ∈ R then L.q s else 0
  rows := counts L
  mono := by
    intro s X Y xy
    unfold counts
    split
    · apply image_mono
      intro M hm
      obtain ⟨hm,hh⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨hm,(G.switchRow s L.e M).mono xy hh⟩
    exact subset_rfl
  lo := O.supplied
  hi := O.supplied
  forceLo := by
    intro s X E se ex p hp
    unfold supplied at hp
    split at hp
    · next h =>
      have sr := h.2 se
      obtain ⟨M,hm,rfl⟩ := mem_image.mp hp
      obtain ⟨hj,hw⟩ := O.valid h.1 h.2 se (.inl ex) hm
      obtain ⟨yes,no⟩ := (G.switchRow s L.e M).force_zero ex hw
      simp only [counts,sr,↓reduceIte,tag,Finset.mem_sdiff,mem_image,mem_filter]
      refine ⟨⟨M,⟨hj,yes⟩,rfl⟩,?_⟩
      rintro ⟨M',⟨_,bad⟩,eq⟩
      obtain rfl := eq_of_heq (Sigma.mk.inj eq).2
      exact no bad
    exact (notMem_empty _ hp).elim
  forceHi := by
    intro s Y K sk ky p hp
    unfold supplied at hp
    split at hp
    · next h =>
      have sr := h.2 sk
      obtain ⟨M,hm,rfl⟩ := mem_image.mp hp
      obtain ⟨hj,hw⟩ := O.valid h.1 h.2 sk (.inr ky) hm
      obtain ⟨yes,no⟩ := (G.switchRow s L.e M).force_one ky hw
      simp only [counts,sr,↓reduceIte,tag,Finset.mem_sdiff,mem_image,mem_filter]
      refine ⟨⟨M,⟨hj,yes⟩,rfl⟩,?_⟩
      rintro ⟨M',⟨_,bad⟩,eq⟩
      obtain rfl := eq_of_heq (Sigma.mk.inj eq).2
      exact no bad
    exact (notMem_empty _ hp).elim
  overlap := by
    intro X Y E K xy ey ky h
    by_cases yr : Y ⊆ R
    · have er := (subset_sdiff.mp ey).1.trans yr
      have kr := (subset_sdiff.mp ky).1.trans yr
      obtain ⟨s,hs,hh⟩ := O.overlap pair yr xy ey ky h
      refine ⟨s,hs,?_⟩
      simp only [supplied,xy.trans yr,yr,er,kr,er (mem_inter.mp hs).1,
        and_self,↓reduceIte,tag_inter,card_tag]
      exact hh
    obtain ⟨s,hs⟩ := h
    refine ⟨s,hs,?_⟩
    have zero : O.supplied s Y K = ∅ := by simp [supplied,yr]
    rw [zero,inter_empty,card_empty,Nat.cast_zero]
    split
    · exact F.event.pos _ (F.unsolved _ (L.block.sub ‹_›))
    exact zero_lt_one

theorem select (pair : O.Pairing) :
    ∃ X ⊆ R, (∀ s ∈ R, 0 < L.value s X) ∧
      ∀ K ⊆ R, K.Nonempty → (Disjoint K X ∨ K ⊆ X) →
        ∃ s ∈ K, ((O.rows s X K).card : ℝ) < L.value s X := by
  obtain ⟨X,hlo,hhi,hpos⟩ := (O.data pair).binary
  have xr : X ⊆ R := by
    intro s hs
    by_contra hn
    have bad := hpos s
    simp [Switching.Data.selected,hs,Switching.Data.J,data,counts,hn] at bad
  have j (s) (hs : s ∈ R) : (O.data pair).J s X = L.rowValue s X := by
    simp [Switching.Data.J,data,counts,hs,card_tag,rowValue,switchCount]
  refine ⟨X,xr,fun s hs => ?_,fun K kr ne hk => ?_⟩
  · have hh := hpos s
    rw [Switching.Data.selected,j s hs] at hh
    simpa only [data,hs,↓reduceIte,value] using hh
  rcases hk with dis | kx
  · obtain ⟨s,hs,hh⟩ := hlo K dis ne
    rw [j s (kr hs)] at hh
    refine ⟨s,hs,?_⟩
    simpa only [data,kr hs,supplied,xr,kr,and_self,↓reduceIte,card_tag,
      value,disjoint_left.mp dis hs] using hh
  obtain ⟨s,hs,hh⟩ := hhi K kx ne
  rw [j s (kr hs)] at hh
  refine ⟨s,hs,?_⟩
  simpa only [data,supplied,xr,kr,and_self,↓reduceIte,card_tag,value,kx hs] using hh

end Offers
end Phase.Switch
end

/-! Finite descent at one simultaneous event. The induction allows an
additional predicate of the pending set and the frozen components.
With the trivial predicate it gives unconditional descent for the indices,
or identifies an actual birth block. -/
section
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}
variable {H R : Finset S} {w e : I → ℝ} {B : Block D η c V H R a w u}
variable {P N : S → Set (I → ℝ)} {q n : S → ℝ}

namespace Event
variable {Good : Finset S → (S → Set (I → ℝ)) → Prop}

/-- What is needed in addition to positivity for a stronger descent invariant. -/
structure Rules (_E : Event D η c V a U n) (Good : Finset S → (S → Set (I → ℝ)) → Prop) :
    Prop where
  start : ∀ {w H u W}, Phase D η c V a U n w H u W →
    (∀ s ∉ H, U s = closure (W s)) → Good H W
  transient : ∀ {w H u W s} (F : Phase D η c V a U n w H u W),
    Good H W → s ∈ H → (∀ x ∈ eqSet (G.ordinary s u), ¬ G.Stays H x) →
    ∀ {z M}, F.Step {s} z M → Good (H \ {s}) (Phase.add {s} M W)
  binary : ∀ {w H u W R} {F : Phase D η c V a U n w H u W},
    Good H W → ∀ L : F.Switch R, ∃ X ⊆ R, (∀ s ∈ R, 0 < L.value s X) ∧
      Good (H \ R) (Phase.add R (L.side X) W)

/-- Either reach a strict tuple or exhibit a pending bottom block of births. -/
def Outcome (_E : Event D η c V a U n) (Good : Finset S → (S → Set (I → ℝ)) → Prop) : Prop :=
  (∃ W, ∃ hw : D.Tuple η V a W, W ≤ U ∧ (∀ s, ¬ G.Statewise s → 0 < hw.N s) ∧ Good ∅ W) ∨
    ∃ w H u W R, ∃ F : Phase D η c V a U n w H u W, F.Birth R ∧ Good H W

theorem descend_with (E : Event D η c V a U n) (rules : E.Rules Good) : E.Outcome Good := by
  obtain ⟨w,H,u,W,F,hs⟩ := E.start
  have hg := rules.start F hs
  suffices ∀ k : ℕ, ∀ {H : Finset S} {u W}, H.card ≤ k → (F : Phase D η c V a U n w H u W) →
      Good H W → E.Outcome Good from this _ le_rfl F hg
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro H u W hk F hg
    by_cases hn : H.Nonempty
    · by_cases ht : F.AllTop
      · obtain ⟨R,B⟩ := F.toPending.block hn
        rcases F.split ht B with hb | hL
        · exact Or.inr ⟨w,H,u,W,R,F,hb,hg⟩
        obtain ⟨L⟩ := hL
        obtain ⟨X,_,hp,hh⟩ := rules.binary hg L
        have r := L.freeze hp
        exact ih _ (r.smaller.trans_le hk) le_rfl r.advance hh
      unfold Phase.AllTop at ht
      push Not at ht
      obtain ⟨s,hs,hno⟩ := ht
      obtain ⟨z,M,r⟩ := F.transient hs hno
      exact ih _ (r.smaller.trans_le hk) le_rfl r.advance (rules.transient F hg hs hno r)
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    obtain ⟨hw,sub,pos⟩ := F.finish he
    exact Or.inl ⟨W,hw,sub,pos,he ▸ hg⟩

theorem descend (E : Event D η c V a U n) :
    (∃ W, ∃ hw : D.Tuple η V a W, W ≤ U ∧ ∀ s, ¬ G.Statewise s → 0 < hw.N s) ∨
    ∃ w H u W R, ∃ F : Phase D η c V a U n w H u W, F.Birth R := by
  have hr : E.Rules (fun _ _ => True) := by
    constructor
    · intros; trivial
    · intros; trivial
    intro w H u W R F _ L
    obtain ⟨X,hx,hp⟩ := L.positive
    exact ⟨X,hx,hp,trivial⟩
  simpa only [Outcome,and_true] using E.descend_with hr

end Event
end

/-! No-crossing induction at a simultaneous critical level. An obstruction
is indexed by its support and by a completed strict tuple. -/
section
variable {U W : S → Set (I → ℝ)}
variable {H R : Finset S} {w e : I → ℝ} {B : Block D η c V H R a w u}
variable {P N : S → Set (I → ℝ)} {q n : S → ℝ}

variable {F : Phase D η c V a U n w H u W} {X K : Finset S}
variable {Y : S → Set (I → ℝ)}
variable {Ob : (S → Set (I → ℝ)) → Finset S → Prop}

namespace Event

/-- Protection of the selected regions against an obstruction. -/
def Protected (_E : Event D η c V a U n)
    (Ob : (S → Set (I → ℝ)) → Finset S → Prop) (H : Finset S) (W : S → Set (I → ℝ)) : Prop :=
  ∀ Y, ∀ h : Completion D η V a U H W Y, (∀ s, ¬ G.Statewise s → 0 < h.tuple.N s) →
    ∀ K, Ob Y K → K ⊆ H

end Event

namespace Phase.Switch
variable (L : F.Switch R)

theorem one_color
    (h : Completion D η V a U (H \ R) (Phase.add R (L.side X) W) Y)
    (kr : K ⊆ R) (same : ∀ s ∈ K, ∀ t ∈ K, Y s = Y t) : Disjoint K X ∨ K ⊆ X := by
  by_cases hn : Disjoint K X
  · exact Or.inl hn
  obtain ⟨s,hs,hx⟩ := Finset.not_disjoint_iff.mp hn
  right
  intro t ht
  by_contra hn
  have he := same s hs t ht
  rw [h.chose (kr hs),h.chose (kr ht)] at he
  simp only [side,hx,hn,↓reduceIte] at he
  have hp := (L.inside s (kr hs)).1
  have ht' : L.z₁ ∈ L.neg t := he ▸ hp
  exact L.ne t (kr ht) (part_eq_of_meet (L.poles _ (kr ht)).plus (L.poles _ (kr ht)).minus
    (L.inside t (kr ht)).1 ht')

include L in
theorem captured (kh : K ⊆ H) (h : G.Communicates D.m w (3 * η) K)
    (hs : s ∈ K) (hr : s ∈ R) : K ⊆ R := by
  intro t ht
  have hp := h s hs t ht
  clear ht
  induction hp with
  | refl => exact hr
  | @tail x y _ hh ih =>
    obtain ⟨hx,z,hz,hy⟩ := hh
    exact L.block.bottom.2.2.1 _ ih _ ⟨kh hx,z,⟨fun _ h => kh (hz.1 _ h),hz.2⟩,hy⟩

/-- Each arriving obstruction supplies enough different top rectangles at
each of its states. The supplies are uniform over all completions. -/
def Supplies (O : L.Offers) (Ob : (S → Set (I → ℝ)) → Finset S → Prop) : Prop :=
  ∀ X ⊆ R, ∀ Y, ∀ h : Completion D η V a U (H \ R) (Phase.add R (L.side X) W) Y,
    (∀ s, ¬ G.Statewise s → 0 < h.tuple.N s) → ∀ K ⊆ R, Ob Y K →
      ∀ s ∈ K, h.tuple.N s ≤ ((O.rows s X K).card : ℝ)

end Phase.Switch

namespace Event
variable {E : Event D η c V a U n}

/-- Requirements on obstructions arriving from below. The support may
depend on the completed tuple. All witness counts refer to actual lower
indices, not estimates at the event. -/
structure Arrivals (E : Event D η c V a U n)
    (Ob : (S → Set (I → ℝ)) → Finset S → Prop) : Prop where
  start : ∀ {w H u W} (_F : Phase D η c V a U n w H u W),
    (∀ s ∉ H, U s = closure (W s)) → E.Protected Ob H W
  nonempty : ∀ {Y K}, Ob Y K → K.Nonempty
  common : ∀ {Y K}, Ob Y K → ∀ s ∈ K, ∀ t ∈ K, Y s = Y t
  lift : ∀ {w H u W} (_F : Phase D η c V a U n w H u W),
    E.Protected Ob H W → ∀ Y, ∀ h : Completion D η V a U H W Y,
      (∀ s, ¬ G.Statewise s → 0 < h.tuple.N s) → ∀ K ⊆ H, Ob Y K →
        (∀ s ∈ K, ∃ x ∈ eqSet (G.ordinary s u), G.Stays H x) ∧ G.Communicates D.m w (3 * η) K
  rows : ∀ {w H u W R} {F : Phase D η c V a U n w H u W}, E.Protected Ob H W →
    ∀ L : F.Switch R, ∃ O : L.Offers, L.Supplies O Ob ∧ O.Pairing

theorem Arrivals.rules (r : E.Arrivals Ob) : E.Rules (E.Protected Ob) := by
  refine ⟨r.start,?_,?_⟩
  · intro w H u W s F hg hs hno z M step Y h hp K ob
    have old := h.earlier step.sub
    have kh := hg _ old hp K ob
    have ht := (r.lift F hg Y old hp K kh ob).1
    refine fun t htk => Finset.mem_sdiff.mpr ⟨kh htk,fun he => ?_⟩
    obtain rfl := Finset.mem_singleton.mp he
    obtain ⟨x,hx,stay⟩ := ht _ htk
    exact hno x hx stay
  intro w H u W R F hg L
  obtain ⟨O,ho,pair⟩ := r.rows hg L
  obtain ⟨X,xr,hx,tests⟩ := O.select pair
  refine ⟨X,xr,hx,?_⟩
  intro Y h hp K ob
  have old := h.earlier L.block.sub
  have kh := hg _ old hp K ob
  have comm := (r.lift F hg Y old hp K kh ob).2
  refine fun s hs => Finset.mem_sdiff.mpr ⟨kh hs,fun hr => ?_⟩
  have kr := L.captured kh comm hs hr
  have color := L.one_color h kr (r.common ob)
  obtain ⟨t,ht,small⟩ := tests K kr (r.nonempty ob) color
  have large := ho X xr Y h hp K kr ob t ht
  rw [Completion.index L h (kr ht)] at large
  exact small.not_ge large

theorem descend_arrivals (r : E.Arrivals Ob) :
    (∃ W, ∃ hw : D.Tuple η V a W, W ≤ U ∧ (∀ s, ¬ G.Statewise s → 0 < hw.N s) ∧
      ∀ K, ¬ Ob W K) ∨ ∃ w H u W R, ∃ F : Phase D η c V a U n w H u W,
        F.Birth R ∧ E.Protected Ob H W := by
  rcases E.descend_with r.rules with ⟨W,hw,sub,hp,hg⟩ | hb
  · refine Or.inl ⟨W,hw,sub,hp,fun K h => ?_⟩
    have ht : Completion D η V a U ∅ W W := ⟨hw,sub,fun _ _ => rfl⟩
    obtain ⟨s,hs⟩ := r.nonempty h
    exact Finset.notMem_empty _ (hg _ ht hp _ h hs)
  exact Or.inr hb

end Event
end

/-! Finite global descent. Choose the lowest successful division point among
the finitely many critical levels and the initial regular level. An unresolved
state supplies a strictly lower positive critical point by minimizing on its
selected component. The event theorem contradicts minimality there. -/
section
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}
variable {H R : Finset S} {w e : I → ℝ} {B : Block D η c V H R a w u}
variable {P N : S → Set (I → ℝ)} {q n : S → ℝ}

/-- Predicate on a height, a tuple of regions and a set of states. -/
abbrev Obstacle (I S : Type) := ℝ → (S → Set (I → ℝ)) → Finset S → Prop
variable {Reg Arr : Obstacle I S}

/-- An obstruction can be approached from nearby higher levels. -/
def Event.Approach (_E : Event D η c V a U n) (Reg : Obstacle I S) : Prop :=
  ∀ᶠ t in 𝓝[>] a, ∃ W, ∃ hw : D.Tuple η V t W, U ≤ W ∧
    t ∉ heights V (D.lo η) G.high ∧ (∀ s, ¬ G.Statewise s → n s = hw.N s) ∧
      ∀ K, ¬ Reg t W K

/-- At a critical upper endpoint use the obstruction arriving from below,
before any new floor contact is processed. -/
def Data.Boundary (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ)
    (Reg Arr : Obstacle I S) (b : ℝ) :=
  if b ∈ heights V (D.lo η) G.high then Arr b else Reg b

/-- Hypotheses for passing the selection down through successive levels. -/
structure Descent (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ) (Reg Arr : Obstacle I S) :
    Prop where
  land : G.Landscape D η c V
  high : ∀ {b W}, 0 < b → b ∉ heights V (D.lo η) G.high →
    (∀ s, ∀ x ∈ D.box η s, V s x < b) → ∀ hw : D.Tuple η V b W,
      (∀ s, ¬ G.Statewise s → hw.N s = 1) → ∀ K, ¬ Reg b W K
  regular : ∀ {a b U W}, 0 < a → a < b → (∀ t ∈ Set.Ico a b, t ∉ heights V (D.lo η) G.high) →
    D.Tuple η V a U → D.Tuple η V b W → U ≤ W →
    (∀ K, ¬ D.Boundary η V Reg Arr b W K) → ∀ K, ¬ Reg a U K
  arrivals : ∀ {a U n} (E : Event D η c V a U n), a ∈ heights V (D.lo η) G.high →
    E.Approach Reg → E.Arrivals (Arr a)
  birth : ∀ {a U n} (E : Event D η c V a U n), a ∈ heights V (D.lo η) G.high →
    E.Approach Reg → ∀ {w H u W R} (F : Phase D η c V a U n w H u W),
      F.Birth R → E.Protected (Arr a) H W → False

namespace Descent
variable (d : Descent D η c V Reg Arr)

/-- Existence of a compatible selection at the specified level. -/
def Success (_d : Descent D η c V Reg Arr) (b : ℝ) : Prop :=
  0 < b ∧ ∃ W, ∃ hw : D.Tuple η V b W, (∀ s, ¬ G.Statewise s → 0 < hw.N s) ∧
    ∀ K, ¬ D.Boundary η V Reg Arr b W K

theorem initial : ∃ b, d.Success b := by
  obtain ⟨r,hr⟩ := d.land.generic.finite_heights.bddAbove
  have large : ∀ᶠ b in atTop, ∀ s, ∀ x ∈ D.box η s, V s x < b := by
    refine eventually_all.mpr fun s => ?_
    obtain ⟨t,ht⟩ := ((D.box_compact η s).image (d.land.potential.smooth s).continuous).bddAbove
    exact (eventually_gt_atTop t).mono fun _ hb x hx => (ht (Set.mem_image_of_mem _ hx)).trans_lt hb
  obtain ⟨b,hb,hbr,hbox⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and ((eventually_gt_atTop r).and large)).exists
  have hn : b ∉ heights V (D.lo η) G.high := fun h => hbr.not_ge (hr h)
  obtain ⟨W,hw,hi⟩ := Data.initial d.land hbox
  refine ⟨b,hb,W,hw,fun s hs => zero_lt_one.trans_eq (hi s hs).symm,?_⟩
  rw [Data.Boundary,ite_eq_right hn]
  exact d.high hb hn hbox hw hi

theorem event (hb : d.Success b) (ha : 0 < a) (hab : a < b)
    (gap : ∀ t ∈ Set.Ioo a b, t ∉ heights V (D.lo η) G.high) :
    ∃ U n, ∃ E : Event D η c V a U n, E.Approach Reg := by
  obtain ⟨_,W,hw,hpos,hn⟩ := hb
  obtain ⟨U,hu,sub,hval⟩ := hw.upper d.land ha hab gap
  let E : Event D η c V a U hw.N := ⟨d.land,ha,hu,hpos,hval⟩
  refine ⟨U,hw.N,E,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hab)] with t h₁ h₂
  have at' : a < t := h₁
  have tb : t < b := h₂
  have ht := ha.trans at'
  have gap' : ∀ y ∈ Set.Ico t b, y ∉ heights V (D.lo η) G.high :=
    fun y hy => gap y ⟨at'.trans_le hy.1,hy.2⟩
  obtain ⟨Y,hy,hyw,ind⟩ := hw.regular d.land ht tb gap'
  refine ⟨Y,hy,?_,gap _ ⟨at',tb⟩,ind,d.regular ht tb gap' hy hw hyw hn⟩
  intro s
  by_cases hs : G.Statewise s
  · rw [(hu s).1 hs,(hy s).1 hs]
  obtain ⟨L,⟨hl,hl'⟩,_⟩ := d.land.generic.through_continuation d.land.potential.smooth
    at' (fun y hz => gap y ⟨hz.1,hz.2.trans tb⟩) ((hy s).2 hs)
  have he := d.land.generic.through_continuation d.land.potential.smooth hab gap ((hw s).2 hs)
  rw [he.unique ⟨(hu s).2 hs,sub s⟩ ⟨hl,hl'.trans (hyw s)⟩]
  exact hl'

theorem lower (hb : d.Success b) (ha : 0 < a) (hab : a < b)
    (hc : a ∈ heights V (D.lo η) G.high)
    (gap : ∀ t ∈ Set.Ioo a b, t ∉ heights V (D.lo η) G.high) :
    d.Success a := by
  obtain ⟨U,n,E,h⟩ := d.event hb ha hab gap
  rcases Event.descend_arrivals (d.arrivals E hc h) with ⟨Y,hy,_,hp,hn⟩ | ⟨w,H,u,W,R,F,hb,hg⟩
  · refine ⟨ha,Y,hy,hp,?_⟩
    rw [Data.Boundary,ite_eq_left hc]
    exact hn
  exact (d.birth E hc h F hb hg).elim

include d in
theorem solved (s : S) : G.Statewise s := by
  by_contra hs
  obtain ⟨z,hz⟩ := d.initial
  let B := d.land.generic.finite_heights.toFinset
  have hb (t) : t ∈ B ↔ t ∈ heights V (D.lo η) G.high := Set.Finite.mem_toFinset _
  let M := (insert z B).filter d.Success
  have hm : M.Nonempty := ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,hz⟩⟩
  let b := M.min' hm
  have good : d.Success b := (Finset.mem_filter.mp (M.min'_mem hm)).2
  obtain ⟨W,hw,_⟩ := good.2
  obtain ⟨x,hx,hc,_⟩ := part_minimum_height d.land.potential.smooth ((hw s).2 hs)
  let A := B.filter fun a => 0 < a ∧ a < b
  have ne : A.Nonempty := ⟨V s x,Finset.mem_filter.mpr
    ⟨(hb _).mpr hc,d.land.potential.pos s hs x,(part_subset ((hw s).2 hs) hx).2⟩⟩
  let a := A.max' ne
  obtain ⟨hac,ha,hab⟩ := Finset.mem_filter.mp (A.max'_mem ne)
  have gap (t) (ht : t ∈ Set.Ioo a b) (hc : t ∈ heights V (D.lo η) G.high) : False :=
    ht.1.not_ge (Finset.le_max' A t (Finset.mem_filter.mpr
      ⟨(hb t).mpr hc,ha.trans ht.1,ht.2⟩))
  have ok := d.lower good ha hab ((hb _).mp hac) gap
  exact hab.not_ge (Finset.min'_le M a (Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem hac,ok⟩))

end Descent
end

/-! Sufficient local hypotheses for the descent theorem in the usual
language of regular continuation and the top boxes. -/
section
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}
variable {H R : Finset S} {w e : I → ℝ} {B : Block D η c V H R a w u}
variable {P N : S → Set (I → ℝ)} {q n : S → ℝ}

variable {Reg Arr : Obstacle I S}

omit [∀ s i, Nonempty (A s i)] in
theorem Data.Tuple.boxes (h : D.Tuple η V b W)
    (hb : ∀ s, ∀ x ∈ D.box η s, V s x < b) (s : S) (hs : ¬ G.Statewise s) :
    W s = D.box η s := by
  have eq : below (V s) (D.lo η s) (G.high s) b = D.box η s := by
    rw [below,← D.box_eq]
    exact Set.inter_eq_self_of_subset_left (fun x hx => hb s x hx)
  obtain ⟨x,hx,hc⟩ := (h s).2 hs
  rw [eq,D.box_eq] at hx hc
  rw [← hc,D.box_eq,(convex_Icc _ _).isPreconnected.connectedComponentIn hx]

theorem Descent.of_ascent (l : G.Landscape D η c V)
    (top : ∀ {b W}, 0 < b → b ∉ heights V (D.lo η) G.high →
      ∀ hw : D.Tuple η V b W, (∀ s, ¬ G.Statewise s → W s = D.box η s) →
      (∀ s, ¬ G.Statewise s → hw.N s = 1) → ∀ K, ¬ Reg b W K)
    (asc : ∀ {a b U W}, Regular D η c V a b U W → ∀ K, Reg a U K →
      ∃ L, D.Boundary η V Reg Arr b W L)
    (inc : ∀ {a U n} (E : Event D η c V a U n), a ∈ heights V (D.lo η) G.high →
      E.Approach Reg → E.Arrivals (Arr a))
    (birth : ∀ {a U n} (E : Event D η c V a U n), a ∈ heights V (D.lo η) G.high →
      E.Approach Reg → ∀ {w H u W R} (F : Phase D η c V a U n w H u W),
        F.Birth R → E.Protected (Arr a) H W → False) :
    Descent D η c V Reg Arr := by
  refine ⟨l,fun hb hn hall hw => top hb hn hw (hw.boxes hall),?_,inc,birth⟩
  intro a b U W ha hab hg hu hw hsub hn K ho
  obtain ⟨L,hl⟩ := asc ⟨l,ha,hab,hg,hu,hw,hsub⟩ K ho
  exact hn L hl

theorem Event.Approach.exclude {E : Event D η c V a U n}
    (h : E.Approach Reg)
    (ext : ∃ᶠ t in 𝓝[>] a, ∀ W, ∀ hw : D.Tuple η V t W, U ≤ W →
      t ∉ heights V (D.lo η) G.high → (∀ s, ¬ G.Statewise s → n s = hw.N s) →
        ∃ K, Reg t W K) : False := by
  obtain ⟨t,ht,W,hw,sub,hn,hi,ho⟩ := (ext.and_eventually h).exists
  obtain ⟨K,hK⟩ := ht W hw sub hn hi
  exact ho K hK
end

end MathEconLib.GameTheory.Stochastic.Game
end
