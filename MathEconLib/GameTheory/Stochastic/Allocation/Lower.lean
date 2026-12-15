/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Allocation.Offers
public import MathEconLib.GameTheory.Stochastic.Index.Saddle

/-!
# Allocation Lower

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
variable {U W : S → Set (I → ℝ)}
variable {H R : Finset S} {w e : I → ℝ} {B : Block D η c V H R a w u}
variable {P N : S → Set (I → ℝ)} {q n : S → ℝ}
variable {F : Phase D η c V a U n w H u W} {X Y E K : Finset S}
variable {M M' : ∀ i, Finset (A s i)} {C : Finset S} {k : I}
variable {α β : I → ℝ} {D' : ∀ i, Finset (A s i)}

/-! A restricted row and the witness retained with it at a switch. -/
section
namespace Phase.Switch
open Guardian
variable {L : F.Switch R}

/-- An action rectangle restricted to the indicated states. -/
structure Restricted (_L : F.Switch R) (s : S) (M : ∀ i, Finset (A s i)) (C : Finset S)
    (D' : ∀ i, Finset (A s i)) : Prop where
  sub : ∀ i, D' i ⊆ M i
  corners : ∀ y : Joint A s, (∀ i, y i ∈ D' i) ↔
    (∀ i, y i ∈ M i) ∧ G.destination ⟨s, y⟩ ∈ C

/-- Lower bound witnessed by a restricted row. -/
def Lower (L : F.Switch R) (s : S) (X K : Finset S) (M : ∀ i, Finset (A s i))
    (A' : Finset (Σ t, Joint A t)) : Prop :=
  ∃ C ⊆ K, s ∈ C ∧ ∃ Y D' α,
    Completion D η V a U (H \ R) (Phase.add R (L.side X) W) Y ∧
    L.Restricted s M C D' ∧ A' = (G.switchRow s L.e D').acts ∧
    (∀ t ∈ C, Y t = Y s) ∧ Morse.Minima (Y s) α ∧
    (∃ x, Allowed G D.m (ceiling α η) s D' x) ∧
      ∀ x, Allowed G D.m (ceiling α η) s D' x → Strict D η Y α C s D' x

end Phase.Switch
end

/-! A varying controller separates the two branches at every target.
An omitted corner requires a strict witness below the controller floor,
so all targets of the better color are retained. -/
section
namespace Phase.Switch
open Guardian
variable {L : F.Switch R}

variable (L : F.Switch R) {y : Joint A s}

theorem excludes (hs : s ∈ R) (hm : M ∈ L.J s) (hk : 1 < (M k).card)
    (ha : ∀ i, y i ∈ M i) :
    ∀ z ∈ below (V (G.destination ⟨s,y⟩)) (D.lo η (G.destination ⟨s,y⟩))
      (G.high (G.destination ⟨s,y⟩)) a, z k ≠ w k := by
  obtain ⟨d,hd,d',hd',ne⟩ := Finset.one_lt_card.mp hk
  have he : ∃ b ∈ M k, b ≠ y k := by
    by_cases h : d = y k
    · exact ⟨_,hd',h ▸ ne.symm⟩
    exact ⟨_,hd,h⟩
  obtain ⟨b,hb,hb'⟩ := he
  have r := (L.fam s hs).1 _ hm
  obtain ⟨ht,ht'⟩ := r.deterministic ha
  exact L.block.excludes hs r.play ha hb hb' ht ht'

theorem ordered (hs : s ∈ R) (hm : M ∈ L.J s) (hk : 1 < (M k).card)
    (ha : ∀ i, y i ∈ M i) (hp : L.pos (G.destination ⟨s, y⟩) = L.pos s)
    (hn : L.neg (G.destination ⟨s, y⟩) = L.neg s)
    (hα : Minima (L.pos s) α) (hβ : Minima (L.neg s) β) :
    D.lo η s k < w k ∧ (0 < L.e k → α k = w k ∧ β k < w k) ∧
      (L.e k < 0 → β k = w k ∧ α k < w k) := by
  have r := (L.fam s hs).1 _ hm
  have p := L.poles _ (r.deterministic ha).1
  rw [hp,hn] at p
  have hfree : k ∈ free (D.lo η s) (G.high s) w :=
    by_contra fun h => (r.varies k hk) ((L.down s hs).tangent _ h)
  refine ⟨(mem_free.mp hfree).1,fun h => ?_,fun h => ?_⟩
  · obtain ⟨ha',hb',_⟩ := p.separate_minima h (L.excludes hs hm hk ha) hα hβ
    exact ⟨ha',hb'⟩
  obtain ⟨hb',ha',_⟩ := p.flip.separate_minima
    (show 0 < (-L.e) k from neg_pos.mpr h) (L.excludes hs hm hk ha) hβ hα
  exact ⟨hb',ha'⟩

theorem better (hs : s ∈ R) (hm : M ∈ L.J s) (hk : 1 < (M k).card) :
    (G.switchRow s L.e M).highOne = true ↔ 0 < L.e k := by
  rw [G.switch_high]
  refine ⟨?_,fun h => ⟨k,hk,h⟩⟩
  rintro ⟨i,hi,he⟩
  obtain rfl := ((L.fam s hs).1 _ hm).unique i k hi hk
  exact he

theorem higher (hs : s ∈ R) (hm : M ∈ L.J s) (hk : 1 < (M k).card)
    (ha : ∀ i, y i ∈ M i)
    (hb : G.destination ⟨s, y⟩ ∈ X ↔ (G.switchRow s L.e M).highOne = true) :
    ∀ z ∈ L.side X (G.destination ⟨s,y⟩), w k < z k := by
  have r := (L.fam s hs).1 _ hm
  have p := L.poles _ (r.deterministic ha).1
  rw [L.better hs hm hk] at hb
  unfold side
  split
  · exact (p.separate (hb.mp ‹_›) (L.excludes hs hm hk ha)).1
  next h =>
    have ne := lt_of_le_of_ne (le_of_not_gt (mt hb.mpr h)) (r.varies k hk)
    exact (p.flip.separate (show 0 < (-L.e) k from neg_pos.mpr ne) (L.excludes hs hm hk ha)).1

variable {L : F.Switch R}
variable {A' : Finset (Σ t, Joint A t)}

theorem Lower.witness (h : L.Lower s X K M A') (kr : K ⊆ R) (hm : M ∈ L.J s) :
    (G.switchRow s L.e M).Witness X K A' := by
  obtain ⟨C,ck,sc,Y,D',α,hy,hD,rfl,_,hα,⟨x,hx⟩,test⟩ := h
  have hs := kr (ck sc)
  have r := (L.fam s hs).1 _ hm
  obtain ⟨b,hb⟩ := (joint x).some_mass
  have hmb : ∀ i, b i ∈ D' i := fun i => hx.1 i _ (supported_coord hb i)
  have hmx : x ∈ rectangle M := fun i d hd => hD.sub i (hx.1 i d hd)
  have hw : w ∈ closure (Y s) := by
    rw [hy.chose hs]
    unfold side
    split
    · exact (L.poles _ hs).plus_closure
    exact (L.poles _ hs).minus_closure
  refine ⟨⟨⟨s,b⟩,(G.switch_acts _ _ _).mpr ⟨b,hmb,rfl⟩⟩,?_,?_,?_⟩
  · intro p hp
    obtain ⟨y,hmy,rfl⟩ := (G.switch_acts _ _ _).mp hp
    exact (G.switch_acts _ _ _).mpr ⟨y,(hD.corners y |>.mp hmy).1,rfl⟩
  · intro p hp
    obtain ⟨y,hmy,rfl⟩ := (G.switch_acts _ _ _).mp hp
    exact ck (hD.corners y |>.mp hmy).2
  intro p hp hh
  obtain ⟨y,hmy,rfl⟩ := (G.switch_acts _ _ _).mp hp
  refine (G.switch_acts _ _ _).mpr ⟨y,?_,rfl⟩
  by_contra hn
  have hout : G.destination ⟨s,y⟩ ∉ C := fun h => hn ((hD.corners y).mpr ⟨hmy,h⟩)
  push Not at hn
  obtain ⟨k,hk⟩ := hn
  have hv := Finset.one_lt_card.mpr
    ⟨y k,hmy k,b k,hD.sub k (hmb k),fun he => hk (he.symm ▸ hmb k)⟩
  obtain ⟨u,hu,low⟩ := test x hx k (y k) hk
  let v (t : S) (_ : I) := if t ∈ C then 0 else u t k - α k
  have he : excess G C α u x k (y k) = v (G.destination ⟨s,y⟩) k := by
    rw [excess,transition_mean]
    exact r.corner_score hmx hv hmy v
  rw [he] at low
  simp only [v,hout,↓reduceIte] at low
  have ht := (r.deterministic hmy).1
  have hmem := ((hu _ hout).2 (F.unsolved _ (L.block.sub ht))).1
  rw [hy.chose ht] at hmem
  exact (L.higher hs hm hv hmy hh _ hmem).not_ge ((sub_neg.mp low).le.trans (hα.lower _ hw k))

end Phase.Switch
end

/-! Pool all eligible restricted-row witnesses over completions and all
member subsets. Each top row occurs at most once in the pool. -/
section
namespace Phase.Switch
open Guardian
variable {L : F.Switch R}

variable (L : F.Switch R)

/-- Rows admitting lower witnesses. -/
def poolRows (s : S) (X K : Finset S) :=
  (L.J s).filter fun M => ∃ A', L.Lower s X K M A'

/-- Actions retained by the lower witnesses. -/
def poolKeep (s : S) (X K : Finset S) (M : ∀ i, Finset (A s i)) :=
  if h : ∃ A', L.Lower s X K M A' then h.choose else ∅

theorem pool_mem (h : M ∈ L.poolRows s X K) : L.Lower s X K M (L.poolKeep s X K M) := by
  obtain ⟨_,he⟩ := Finset.mem_filter.mp h
  rw [poolKeep,dite_eq_left he]
  exact he.choose_spec

/-- Offers obtained from the pool of restricted rows. -/
def pool : L.Offers where
  rows := L.poolRows
  keep := L.poolKeep
  valid := by
    intro s X K M _ kr _ _ hm
    have hh := (Finset.mem_filter.mp hm).1
    exact ⟨hh,(L.pool_mem hm).witness kr hh⟩

theorem supplies {Ob : (S → Set (I → ℝ)) → Finset S → Prop}
    (h : ∀ X ⊆ R, ∀ Y, ∀ hy : Completion D η V a U (H \ R) (Phase.add R (L.side X) W) Y,
      (∀ s, ¬ G.Statewise s → 0 < hy.tuple.N s) → ∀ C ⊆ R, Ob Y C →
        ∀ s ∈ C, ∃ J ⊆ L.J s, hy.tuple.N s ≤ (J.card : ℝ) ∧
          ∀ M ∈ J, ∃ D' α, L.Restricted s M C D' ∧
            (∀ t ∈ C, Y t = Y s) ∧ Morse.Minima (Y s) α ∧
            (∃ x, Allowed G D.m (ceiling α η) s D' x) ∧
              ∀ x, Allowed G D.m (ceiling α η) s D' x → Strict D η Y α C s D' x) :
    L.Supplies L.pool Ob := by
  intro X hx Y hy hp C hc ho s hs
  obtain ⟨J,hj,hn,hr⟩ := h X hx Y hy hp C hc ho s hs
  refine hn.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro M hm
  obtain ⟨D',α,hd,he⟩ := hr _ hm
  exact Finset.mem_filter.mpr ⟨hj hm,(G.switchRow s L.e D').acts,
    C,Finset.Subset.refl _,hs,Y,D',α,hy,hd,rfl,he⟩

end Phase.Switch
end

/-! Exact restriction of a top rectangle to targets in the witnessing
member set. Its outside deviations have strictly positive exit risk,
as needed for the local saddle computation. -/
section
namespace Phase.Switch
open Guardian
variable {L : F.Switch R}

variable (L : F.Switch R)

/-- The rectangle has an action reaching the designated set. -/
def hits (_L : F.Switch R) (s : S) (M : ∀ i, Finset (A s i)) (C : Finset S) : Prop :=
  ∃ y : Joint A s, (∀ i, y i ∈ M i) ∧ G.destination ⟨s,y⟩ ∈ C

/-- Restrict the rectangle to actions reaching the designated set. -/
def restrict (_L : F.Switch R) (s : S) (M : ∀ i, Finset (A s i)) (C : Finset S)
    (i : I) := (M i).filter fun d =>
  ∃ y : Joint A s, (∀ i, y i ∈ M i) ∧ G.destination ⟨s,y⟩ ∈ C ∧ y i = d

theorem restricted (hs : s ∈ R) (hm : M ∈ L.J s) (hit : L.hits s M C) :
    L.Restricted s M C (L.restrict s M C) := by
  refine ⟨fun _ => Finset.filter_subset _ _,fun y => ?_⟩
  constructor
  · intro hy
    have mem (i) := (Finset.mem_filter.mp (hy i)).1
    refine ⟨mem,?_⟩
    by_cases h : ∃ k, 1 < (M k).card
    · obtain ⟨k,hk⟩ := h
      obtain ⟨z,hz,ht,hk'⟩ := (Finset.mem_filter.mp (hy k)).2
      have eq : z = y := by
        funext i
        by_cases hi : i = k
        · subst i; exact hk'
        exact by_contra fun hn => hi (((L.fam _ hs).1 _ hm).unique i k
          (Finset.one_lt_card.mpr ⟨_,hz i,_,mem i,hn⟩) hk)
      exact eq ▸ ht
    obtain ⟨z,hz,ht⟩ := hit
    have eq : z = y := funext fun i => by_contra fun hn =>
      h ⟨i,Finset.one_lt_card.mpr ⟨_,hz i,_,mem i,hn⟩⟩
    exact eq ▸ ht
  rintro ⟨hy,ht⟩ i
  exact Finset.mem_filter.mpr ⟨hy i,y,hy,ht,rfl⟩

theorem restrict_stays (hs : s ∈ R) (hm : M ∈ L.J s) {x : Mix A s}
    (hx : x ∈ rectangle M) (h : G.Stays C x) :
    L.hits s M C ∧ x ∈ rectangle (L.restrict s M C) := by
  have aux (y : Joint A s) (hy : 0 < (joint x).mass y) :
      (∀ i, y i ∈ M i) ∧ G.destination ⟨s,y⟩ ∈ C := by
    have mem := fun i => hx _ _ (supported_coord hy i)
    exact ⟨mem,h _ (reachable hy (zero_lt_one.trans_eq
      (((L.fam _ hs).1 _ hm).deterministic mem).2.symm))⟩
  obtain ⟨y,hy⟩ := (joint x).some_mass
  refine ⟨⟨y,aux y hy⟩,fun i d hd => ?_⟩
  let z := Function.update y i d
  have hz : 0 < (joint x).mass z := by
    rw [joint_mass]
    apply Finset.prod_pos
    intro j _
    by_cases hj : j = i
    · subst j; simpa [z] using hd
    simpa [z,hj] using supported_coord hy j
  exact Finset.mem_filter.mpr ⟨hx i d hd,z,(aux z hz).1,(aux z hz).2,Function.update_self _ _ _⟩

variable {L}
theorem Restricted.wall (h : L.Restricted s M C D') (hs : s ∈ R)
    (hm : M ∈ L.J s) (ch : C ⊆ H) : Saddle.Wall G C s D' := by
  have r := (L.fam _ hs).1 _ hm
  refine ⟨fun i j hi hj => r.unique i j (hi.trans_le (Finset.card_le_card (h.sub i)))
    (hj.trans_le (Finset.card_le_card (h.sub j))),?_,?_⟩
  · intro y hy t ht
    obtain ⟨hmy,hc⟩ := (h.corners y).mp hy
    exact (Law.mass_one_unique _ (r.deterministic hmy).2 ht).symm ▸ hc
  intro y hy i d hd
  have hmy := (h.corners y).mp hy |>.1
  by_cases hm' : d ∈ M i
  · have hh : ∀ j, Function.update y i d j ∈ M j := by
      intro j
      by_cases hj : j = i
      · subst j; simpa using hm'
      simpa [hj] using hmy j
    refine ⟨_,fun ht => hd ?_,zero_lt_one.trans_eq (r.deterministic hh).2.symm⟩
    simpa using ((h.corners _).mpr ⟨hh,ht⟩ i)
  have no := mt (r.safe _ (pure_mem hmy) i d).mpr hm'
  unfold Stays at no
  push Not at no
  obtain ⟨t,ht,hn⟩ := no
  refine ⟨t,fun hc => hn (ch hc),?_⟩
  let v : Mix A s := Function.update (fun j => pointMass (y j)) i (pointMass d)
  let z := Function.update y i d
  have he : (joint v).mass z = 1 := by
    rw [joint_mass]
    refine Finset.prod_eq_one fun j _ => ?_
    by_cases hj : j = i
    · subst j; simp [v,z,pointMass]
    simp [v,z,hj,pointMass]
  have eq : (transition G v).mass t = (G.move s z).mass t := by
    refine ((joint v).congr_support (g := fun _ => (G.move s z).mass t) ?_).trans (Law.const _ _)
    intro a ha
    rw [Law.mass_one_unique _ he ha]
  exact ht.trans_eq eq

theorem Restricted.unique (h : L.Restricted s M C D')
    (ne : ∀ i, (D' i).Nonempty) : D' = L.restrict s M C := by
  funext i
  ext d
  constructor
  · intro hd
    choose y hy using ne
    have hz : ∀ j, Function.update y i d j ∈ D' j := by
      intro j
      by_cases hj : j = i
      · subst j; simpa using hd
      simpa [hj] using hy j
    obtain ⟨hm,ht⟩ := (h.corners _).mp hz
    exact Finset.mem_filter.mpr ⟨h.sub _ hd,_,hm,ht,Function.update_self _ _ _⟩
  intro hd
  obtain ⟨z,hz,ht,rfl⟩ := (Finset.mem_filter.mp hd).2
  exact (h.corners z).mpr ⟨hz,ht⟩ i

end Phase.Switch
end

end MathEconLib.GameTheory.Stochastic.Game
end
