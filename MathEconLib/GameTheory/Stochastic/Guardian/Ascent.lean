/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Guardian.Retain

/-!
# Top Guardian Ascent

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Guardian
open Finset Filter Topology Discounted Game.Occupation Game.Top Index Morse

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s t : S}

/-! Regular ascent with the same rows and the same exterior labels.
At the endpoint all products protecting newly tight controllers pass
the strict tests, before cutting the rows or restricting the states. -/
section
variable {G : Game A} {C : Finset S} {M : ∀ i, Finset (A s i)} {x : Mix A s}
variable {D : G.Data} {V : S → (I → ℝ) → ℝ} {η c a b r : ℝ} {α β : I → ℝ}
variable {U W : S → Set (I → ℝ)} {J : Menu A} {F : Choice A}

namespace Certificate
variable (P : Certificate D η U α C J) (R : Regular D η c V a b U W)
include P R

theorem initial : R.Common C a α := by
  intro s hs
  rw [R.left]
  exact ⟨P.minima s hs, P.common s hs⟩

theorem box_at (hr : a ≤ r) (h : R.Common C r β) (s) (hs : s ∈ C) :
    β ∈ D.box η s := by
  rw [Data.box_eq]
  exact (h s hs).1.bounds ((part_subset ((R.tuple hr s).2 (P.active s hs))).trans
    Set.inter_subset_left)

theorem shift (hr : a ≤ r) (h : R.Common C r β) (hs : s ∈ C)
    (hx : Allowed G D.m (ceiling β η) s M x) :
    Allowed G D.m (ceiling α η) s M x := by
  refine hx.move fun k hk => ?_
  have hsub := R.mono le_rfl hr s
  rw [R.left] at hsub
  have cmp := (h s hs).1.le (P.minima s hs) hsub k
  have lo := (P.box_at R hr h _ hs k).1
  unfold ceiling at *
  linarith only [lo,cmp,hk]

theorem back (hr : r ∈ Set.Ico a b) (h : R.Common C r β) (hs : s ∈ C)
    (hx : Allowed G D.m (ceiling α η) s M x) :
    Allowed G D.m (ceiling β η) s M x := by
  refine hx.move fun k hk => ?_
  have eq := (R.floor_eq (P.active s hs) hr (P.initial R s hs).1 (h s hs).1 k).mpr
  unfold ceiling at *
  unfold Data.lo at eq
  linarith only [eq (by linarith only [hk])]

theorem weak_layer (hr : a ≤ r) (h : R.Common C r β)
    (fixed : ClosedTests D η U α C J F β) : Layer G D.m (ceiling β η) C J := by
  have box (s) (hs : s ∈ C) (i : I) : D.m s i ≤ ceiling β η i :=
    sub_le_iff_le_add.mp (P.box_at R hr h _ hs i).1
  refine ⟨P.ne,P.rows,P.separate,?_⟩
  intro s hs M hM
  obtain ⟨x,hx⟩ := P.prepared s hs M hM
  have weak : Weak D η U β C s M x := by
    intro i d hd
    obtain ⟨hu,hh⟩ := fixed s hs M hM i d hd
    exact ⟨_,hu,hh x hx⟩
  exact ⟨box,P.unique s hs M hM,fun _ ha _ ht => P.stay hs hM ha ht,
    x,hx.1,P.outside R.land.small.1 box hs hM hx.1 weak⟩

theorem weak_region (hr : a ≤ r) (h : R.Common C r β)
    (fixed : ClosedTests D η U α C J F β) : Region D η c V C β :=
  (P.weak_layer R hr h fixed).region R.land P.active (P.box_at R hr h) P.connect

variable [∀ s i, Nonempty (A s i)]
theorem restore (hr : r ∈ Set.Ioc a b) (h : R.Common C r β)
    (start : Fixed D η U α C J F α) (fixed : ClosedTests D η U α C J F β) :
    Fixed D η U β C J F β := by
  have reg := P.weak_region R hr.1.le h fixed
  have sub := R.mono le_rfl hr.1.le
  rw [R.left] at sub
  intro s hs M hM i d hd
  obtain ⟨hu,hh⟩ := fixed s hs M hM i d hd
  refine ⟨hu,?_⟩
  intro x hx
  have old := P.shift R hr.1.le h hs hx
  rcases ((P.box hs i).1).eq_or_lt with he | he
  · have eq : β i = α i := ((h s hs).1.le (P.minima s hs) (sub s) i).antisymm
      (he.symm.trans_le (P.box_at R hr.1.le h _ hs i).1)
    simpa only [excess,eq] using (start s hs M hM i d hd).2 x old
  have weak : Weak D η U β C s M x := by
    intro j z hz
    obtain ⟨hv,hh'⟩ := fixed s hs M hM j z hz
    exact ⟨_,hv,hh' x old⟩
  have out := P.outside R.land.small.1
    (fun t ht j => sub_le_iff_le_add.mp (P.box_at R hr.1.le h t ht j).1) hs hM hx.1 weak
  have first := (R.segment le_rfl hr.2 hr.1).strict_top (P.active s hs)
    (P.initial R s hs).1 (h s hs).1 he
  exact (hh x old).lt_of_ne (P.first_contact reg (R.tuple hr.1.le) hs hM
    (h s hs).1 hx out hd first (hu.grow sub))

/-- No states or rows are lost on an open regular interval. The
endpoint is reached in the strict sublevel before branches merge. -/
theorem ascent : ∃ β, Arrival D η W β C J := by
  obtain ⟨s,hs⟩ := P.ne
  obtain ⟨F,start⟩ := P.fixed
  let Q (_ : ℝ) (β : I → ℝ) := Fixed D η U α C J F β
  let T (_ : ℝ) (β : I → ℝ) := Arrival D η W β C J
  suffices hh : ∃ β, R.Common C b β ∧ T b β by
    obtain ⟨β,_,h⟩ := hh
    exact ⟨β,h⟩
  refine (R.ascent (Q := Q) (T := T) P.ne P.active (P.initial R) P.shared start ?_ ?_).2
  · intro r hr β h q
    change Fixed D η U α C J F β at q
    refine ⟨P.weak_region R hr.1 h q.closed,?_⟩
    have tend := R.tendsto_minima_right (P.active s hs) hr (h s hs).1
    filter_upwards [self_mem_nhdsWithin,tend.eventually q.near] with t ht ht' γ hγ
    rw [R.coord_eq (P.active s hs) (hr.1.trans (le_of_lt ht)) (hγ s hs).1] at ht'
    exact ht'
  intro r hr β h prior
  have closed : ClosedTests D η U α C J F β := by
    refine closed_limit (R.tendsto_minima_left (P.active s hs) hr.1 (h s hs).1) ?_
    filter_upwards [Ioo_mem_nhdsLT hr.1] with t ht
    obtain ⟨γ,hγ,pre⟩ := prior t ⟨ht.1.le,ht.2⟩
    rw [R.coord_eq (P.active s hs) ht.1.le (hγ s hs).1]
    exact pre
  have fixed := P.restore R hr h start closed
  constructor
  · intro hb t ht M hM i d hd
    exact ⟨(fixed t ht M hM i d hd).1,fun x hx =>
      (fixed t ht M hM i d hd).2 x (P.back R ⟨hr.1.le,hb⟩ h ht hx)⟩
  intro eq
  subst r
  have L := P.weak_layer R hr.1.le h closed
  have level : ∀ t ∈ C, Minima (W t) β ∧ ∀ v ∈ C, W t = W v := by
    simpa only [R.right] using (show ∀ t ∈ C, Minima (R.levels b t) β ∧
      ∀ v ∈ C, R.levels b t = R.levels b v from h)
  refine ⟨P.toNetwork,fun t ht => (level t ht).2,?_,fun t ht => (level t ht).1,
    fun t ht M hM => (L.contact t ht M hM).has_allowed (D.floors.converges D.caps),?_⟩
  · intro t ht
    rw [Data.box_eq]
    exact (part_subset ((R.upper t).2 (P.active t ht))).trans Set.inter_subset_left
  intro t ht M hM x hx i d hd
  obtain ⟨hu,hh⟩ := fixed t ht M hM i d hd
  exact ⟨_,hu.grow R.sub,hh x hx⟩

end Certificate
end

/-! Continuation through a level at which the member closures remain
single components. Exterior components may acquire extra branches.
The number of rows is preserved at every surviving state. -/
section
variable {G : Game A} {C B : Finset S} {M : ∀ i, Finset (A s i)} {x : Mix A s}
variable {D : G.Data} {V : S → (I → ℝ) → ℝ} {η c a b : ℝ} {α β : I → ℝ}
variable {U W : S → Set (I → ℝ)} {J : Menu A} {H : Finset I}

theorem Arrival.region (P : Arrival D η U α C J) (land : Landscape D η c V) :
    Region D η c V C α := by
  refine (P.layer land.small.1).region land P.active ?_ P.connect
  intro t ht
  have sub := P.inside t ht
  rw [Data.box_eq] at sub ⊢
  exact (P.minima t ht).bounds sub

theorem Pruned.floors (pr : Pruned G D.m (ceiling α η) C J B H) (hs : s ∈ B)
    (i : I) (he : α i = D.lo η s i) (t : S) (ht : t ∈ B) :
    α i = D.lo η t i := by
  have hh : i ∈ tight D.m (ceiling α η) s :=
    mem_filter.mpr ⟨mem_univ _,floor_iff.mpr he⟩
  rw [pr.common _ hs,← pr.common _ ht] at hh
  exact floor_iff.mp (mem_filter.mp hh).2

variable [∀ s i, Nonempty (A s i)]
namespace Arrival
variable (P : Arrival D η U α C J) (land : Landscape D η c V) (tu : LowerSets D η V a U α C)
include P land tu

theorem advance (pr : Pruned G D.m (ceiling α η) C J B H)
    (single : ∀ s ∈ B, closure (U s) ∈ parts (through (V s) (D.lo η s) (G.high s) a)) :
    ∀ᶠ b in 𝓝[>] a, ∀ W, D.Tuple η V b W → U ≤ W →
      ∃ β, Certificate D η W β B (trim G D.m (ceiling α η) J) := by
  classical
  obtain ⟨r,hr⟩ := pr.ne
  let L := closure (U r)
  have hl (s) (hs : s ∈ B) : L ∈ parts (through (V s) (D.lo η s) (G.high s) a) := by
    unfold L
    rw [P.common _ (pr.sub hr) _ (pr.sub hs)]
    exact single s hs
  have hm : Minima L α := (P.minima _ (pr.sub hr)).closure_eq
  have hfl : ∀ᶠ b in 𝓝[>] a, ∀ s ∈ B, ∀ X ∈ parts (below (V s) (D.lo η s) (G.high s) b),
      (L ∩ X).Nonempty → ∀ β, Minima X β → ∀ i, β i = D.lo η s i ↔ α i = D.lo η s i :=
    eventually_all.mpr fun s => eventually_all.mpr fun hs => land.upper_floors (hl _ hs) hm
  let Q : Set (I → ℝ) := {β | ∀ s ∈ C, ∀ M ∈ J s, ∀ i d, d ∉ M i →
    ∃ u, Exterior D η U B u ∧ ∀ x, Allowed G D.m (ceiling α η) s M x →
      excess G B β u x i d < 0}
  have close : Q ∈ 𝓝 α := P.old_near tu pr.sub
  have same := (P.region land).upper_shared pr.sub hl hm (fun _ hs => pr.floors hs)
  filter_upwards [self_mem_nhdsWithin,hfl,same,land.upper_near (hl r hr) hm close]
    with b hb fl eq near W tw sub
  have part (s) (hs : s ∈ B) := (tw s).2 (P.active s (pr.sub hs))
  have meet (s) (hs : s ∈ B) : (L ∩ W s).Nonempty := by
    obtain ⟨z,hz⟩ := tu.ne s (pr.sub hs)
    exact ⟨z,subset_closure ((P.common _ (pr.sub hs) _ (pr.sub hr)) ▸ hz),sub s hz⟩
  have same' (s) (hs : s ∈ B) (t) (ht : t ∈ B) : W s = W t :=
    eq s hs t ht _ (part s hs) _ (part t ht) (meet s hs) (meet t ht)
  obtain ⟨β,hβ⟩ := part_minima (part r hr)
  have minima (s) (hs : s ∈ B) : Minima (W s) β := (same' r hr s hs) ▸ hβ
  have floors (s) (hs : s ∈ B) := fl s hs _ (part s hs) (meet s hs) β (minima s hs)
  have old : β ∈ Q := near _ (part r hr) (meet r hr) _ hβ
  have layer := P.layer land.small.1
  have conv := D.floors.converges D.caps
  refine ⟨β,pr.network P.toNetwork layer conv,same',?_,minima,?_,?_,?_⟩
  · intro s hs
    rw [Data.box_eq]
    exact (part_subset (part s hs)).trans Set.inter_subset_left
  · intro s hs i hi t ht
    exact (floors t ht i).mpr (pr.floors hs i ((floors s hs i).mp hi) t ht)
  · intro s hs M hM
    obtain ⟨N,hN,rfl⟩ := mem_image.mp hM
    obtain ⟨x,hx⟩ := (layer.contact s (pr.sub hs) N hN).kept_test conv
    exact ⟨x,hx.move (fun i h => floor_iff.mpr ((floors s hs i).mp (floor_iff.mp h)))⟩
  intro s hs M hM x hx i d hd
  obtain ⟨N,hN,rfl⟩ := mem_image.mp hM
  have hx' := hx.move (γ := ceiling α η)
    (fun j h => floor_iff.mpr ((floors s hs j).mpr (floor_iff.mp h)))
  have ht := (layer.contact s (pr.sub hs) N hN).old_test conv hx'
  by_cases hin : d ∈ N i
  · exact P.omitted land tu tw hb sub pr hs hN (fun j => (floors s hs j).mpr) ht.1 hin hd
  obtain ⟨u,hu,low⟩ := old s (pr.sub hs) N hN i d hin
  exact ⟨u,hu.grow sub,low x ht⟩

theorem continue_above (single : ∀ s ∈ C,
    closure (U s) ∈ parts (through (V s) (D.lo η s) (G.high s) a)) :
    ∃ (B : Finset S) (K : Menu A), B.Nonempty ∧ B ⊆ C ∧
      (∀ s ∈ B, (K s).card = (J s).card) ∧
      ∀ᶠ b in 𝓝[>] a, ∀ W, D.Tuple η V b W → U ≤ W → ∃ β, Certificate D η W β B K := by
  obtain ⟨B,H,pr⟩ := (P.layer land.small.1).prune (D.floors.converges D.caps)
  exact ⟨B,_,pr.ne,pr.sub,pr.count,P.advance land tu pr (fun s hs => single s (pr.sub hs))⟩

omit tu in
theorem persist (ts : D.Tuple η V a U)
    (single : ∀ s ∈ C, closure (U s) ∈ parts (through (V s) (D.lo η s) (G.high s) a)) :
    ∃ (B : Finset S) (K : Menu A), B.Nonempty ∧ B ⊆ C ∧
      (∀ s ∈ B, (K s).card = (J s).card) ∧
      ∀ᶠ b in 𝓝[>] a, ∀ W, D.Tuple η V b W → U ≤ W → ∃ β, Certificate D η W β B K :=
  P.continue_above land (P.lower land ts) single

end Arrival
end

end MathEconLib.GameTheory.Stochastic.Game.Guardian
end

/-! A repeated offer in a binary switch cannot support the required
upper index at every vertex of a sink unless a guardian certificate
persists immediately above the event. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Guardian
open Filter Topology
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {G : Game A}

/-- A guardian certificate with enough rows persists just above this level. -/
def Persists (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) (a : ℝ)
    (U : S → Set (I → ℝ)) (n : S → ℝ) :=
  ∃ (B : Finset S) (J : Menu A), B.Nonempty ∧ (∀ s ∈ B, n s ≤ (J s).card) ∧
    ∀ᶠ b in 𝓝[>] a, ∀ W, D.Tuple η V b W → U ≤ W → ∃ β, Certificate D η W β B J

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

/-! The intersections in a sink form a guardian network at the closed
upper tuple. An action omitted inside a top rectangle exits the sink by
the transferred test. A change outside the top rectangle exits the entire
switching block by the saddle classification. -/
section
namespace Pair
variable (P : O.Pair X Y E K C)
include P

theorem exits (hs : s ∈ C) (hM : M ∈ O.both X Y E K s)
    (Q : Piece D η U C s M (O.row X Y E K s M) α)
    (hz : ∀ i, z i ∈ O.row X Y E K s M i)
    (i : I) (d : A s i) (hd : d ∉ O.row X Y E K s M i) :
    ∃ t ∉ C, 0 < (G.move s (Function.update z i d)).mass t := by
  classical
  have T := P.top hs hM
  have inM (j) := Q.sub j (hz j)
  by_cases hin : d ∈ M i
  · have sz : 1 < (M i).card := one_lt_card.mpr
      ⟨d,hin,z i,inM i,fun e => hd (e.symm ▸ hz i)⟩
    have hy := own_corner inM hin
    obtain ⟨x,hx⟩ := Q.prepared
    obtain ⟨u,_,low⟩ := Q.tests x hx i d hd
    refine ⟨_,?_,zero_lt_one.trans_eq (T.deterministic hy).2.symm⟩
    intro ht
    let v (t : S) (_ : I) := if t ∈ C then 0 else u t i - α i
    have eq : excess G C α u x i d = v (G.destination ⟨s,Function.update z i d⟩) i := by
      rw [excess,transition_mean]
      have h := T.corner_score (P.inclusion hs hM hx.1) sz hy v
      rw [Function.update_self] at h
      exact h
    rw [eq] at low
    simp [v,ht] at low
  let y : Mix A s := fun j => pointMass (z j)
  have no : ¬ G.Stays H (Function.update y i (pointMass d)) :=
    fun h => hin ((T.safe y (pure_mem inM) i d).mpr h)
  unfold Stays at no
  push Not at no
  obtain ⟨t,hp,ht⟩ := no
  have eq : (transition G (Function.update y i (pointMass d))).mass t =
      (G.move s (Function.update z i d)).mass t := by
    refine (Law.congr_support _ (g := fun _ => (G.move s (Function.update z i d)).mass t)
      ?_).trans (Law.const _ _)
    intro a ha
    have he : a = Function.update z i d := by
      funext j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        exact (play_pos ha).1
      rw [Function.update_of_ne hj]
      have h := (play_pos ha).2 j hj
      by_contra hn
      simp [y,pointMass,hn] at h
    rw [he]
  exact ⟨t,fun h => ht (L.block.sub (P.cr h)),hp.trans_eq eq⟩

theorem network (rows : ∀ s ∈ C, (O.both X Y E K s).Nonempty)
    (hp : ∀ s ∈ C, Minima (L.pos s) α) (hn : ∀ s ∈ C, Minima (L.neg s) β) :
    Guardian.Network G C (O.menu X Y E K) := by
  classical
  refine ⟨P.bottom.1,P.active,fun s hs => (rows s hs).image _,fun _ hs => P.separate hs,
    ?_,?_,?_,fun _ hs _ ht => P.connect hs ht⟩
  · intro s hs N hN i j hi hj
    obtain ⟨M,hM,rfl⟩ := mem_image.mp hN
    have sub := (P.projection hs hM).2.1
    exact (P.top hs hM).unique i j (hi.trans_le (card_le_card (sub _)))
      (hj.trans_le (card_le_card (sub _)))
  · intro s hs N hN y hy
    obtain ⟨M,hM,rfl⟩ := mem_image.mp hN
    exact ⟨_,P.chosen hs hM hy⟩
  intro s hs N hN y hy i d hd
  obtain ⟨M,hM,rfl⟩ := mem_image.mp hN
  exact P.exits hs hM (P.glued hs hM (hp _ hs) (hn _ hs)) hy i d hd

theorem common (hs : s ∈ C) (ht : t ∈ C) : U s = U t := by
  rw [L.union_eq s (P.cr hs),L.union_eq t (P.cr ht),(P.same hs ht).1,(P.same hs ht).2]

theorem arrival (rows : ∀ s ∈ C, (O.both X Y E K s).Nonempty)
    (hp : ∀ s ∈ C, Minima (L.pos s) α) (hn : ∀ s ∈ C, Minima (L.neg s) β) :
    Arrival D η U (fun i => min (α i) (β i)) C (O.menu X Y E K) := by
  classical
  refine ⟨P.network rows hp hn,fun _ hs _ ht => P.common hs ht,?_,?_,?_,?_⟩
  · intro s hs
    rw [Data.box_eq]
    exact (part_subset ((F.event.upper s).2 (P.active s hs))).trans Set.inter_subset_left
  · intro s hs
    rw [L.union_eq s (P.cr hs)]
    exact (hp _ hs).closure_eq.union (hn _ hs).closure_eq
  · intro s hs N hN
    obtain ⟨M,hM,rfl⟩ := mem_image.mp hN
    exact (P.glued hs hM (hp _ hs) (hn _ hs)).prepared
  intro s hs N hN
  obtain ⟨M,hM,rfl⟩ := mem_image.mp hN
  exact (P.glued hs hM (hp _ hs) (hn _ hs)).tests

end Pair
end

section
namespace Pair
variable (P : O.Pair X Y E K C)
include P

theorem limits (hs : s ∈ C) : closure (U s) ∈ parts (through (V s) (D.lo η s) (G.high s) a) := by
  have eq : closure (U s) = U s := by
    rw [L.union_eq s (P.cr hs),closure_union,closure_closure,closure_closure]
  rw [eq]
  exact (F.event.upper s).2 (P.active s hs)

theorem lower_sets (hp : ∀ s ∈ C, Minima (L.pos s) α)
    (hn : ∀ s ∈ C, Minima (L.neg s) β) :
    LowerSets D η V a U (fun i => min (α i) (β i)) C := by
  refine ⟨fun s hs => part_nonempty ((F.event.upper s).2 (P.active s hs)),
    fun _ hs => part_subset (P.limits hs),?_⟩
  intro i s hs e he
  rw [L.union_eq _ (P.cr hs)]
  rcases min_choice (α i) (β i) with h | h
  · obtain ⟨z,hz,hz',hz''⟩ := F.land.approx_label (L.poles _ (P.cr hs)).plus
      (hp s hs) (lt_add_of_pos_right (α i) he)
    exact ⟨z,.inl (subset_closure hz),by rw [h]; exact hz',hz''⟩
  obtain ⟨z,hz,hz',hz''⟩ := F.land.approx_label (L.poles _ (P.cr hs)).minus
    (hn s hs) (lt_add_of_pos_right (β i) he)
  exact ⟨z,.inr (subset_closure hz),by rw [h]; exact hz',hz''⟩

theorem persists (count : ∀ s ∈ C, n s ≤ ((O.both X Y E K s).card : ℝ)) :
    Guardian.Persists D η V a U n := by
  have rows (s : S) (hs : s ∈ C) : (O.both X Y E K s).Nonempty := by
    have hh := (F.event.pos s (P.active s hs)).trans_le (count s hs)
    exact card_pos.mp (by exact_mod_cast hh)
  obtain ⟨s,hs⟩ := P.bottom.1
  obtain ⟨α,hα⟩ := part_minima (L.poles s (P.cr hs)).plus
  obtain ⟨β,hβ⟩ := part_minima (L.poles s (P.cr hs)).minus
  have hp (t) (ht : t ∈ C) : Minima (L.pos t) α := (P.same hs ht).2.symm ▸ hα
  have hn (t) (ht : t ∈ C) : Minima (L.neg t) β := (P.same hs ht).1.symm ▸ hβ
  have arr := P.arrival rows hp hn
  obtain ⟨B,J,ne,sub,num,h⟩ := arr.continue_above F.land
    (P.lower_sets hp hn) (fun _ hs => P.limits hs)
  refine ⟨B,J,ne,?_,h⟩
  intro t ht
  rw [num t ht,P.count (sub ht)]
  exact count _ (sub ht)

end Pair

theorem Certified.pairing (h : O.Certified) (hn : ¬ Guardian.Persists D η V a U n) :
    O.Pairing := by
  intro X Y E K yr xy ey ky C sub bottom
  by_contra! hle
  have P : O.Pair X Y E K C := ⟨h,yr,xy,ey,ky,sub,bottom⟩
  exact hn (P.persists hle)
end

end MathEconLib.GameTheory.Stochastic.Game.Phase.Switch.Offers
end
