/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Allocation.Basic
public import MathEconLib.GameTheory.Stochastic.Branch.Basic
public import MathEconLib.GameTheory.Stochastic.Guardian.Controller

/-!
# Top Guardian Common

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Guardian

/-! Communication is tested at all retained corners, even if a given
protecting distribution assigns some of them zero probability. -/
section
open Finset Filter Topology Discounted Game.Occupation Game.Top Index

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s t : S}
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}
variable {M : ∀ i, Finset (A s i)} {x : Mix A s} {a : Joint A s}
variable {D : G.Data} {V : S → (I → ℝ) → ℝ} {η b : ℝ} {α : I → ℝ}

/-- Upper threshold for the coordinate at the current slack. -/
def ceiling (α : I → ℝ) (η : ℝ) (i : I) := α i + η

theorem Contact.stays (R : Contact G m c C s M) (hx : x ∈ rectangle M) :
    G.Stays C x := by
  intro t ht
  by_contra hn
  change 0 < (joint x).mean _ at ht
  exact ht.not_ge (((joint x).mono_support (g := fun _ => 0) fun z hz =>
    le_of_not_gt fun h => hn (R.stay z (fun i => hx _ _ (action_of_pos hz i)) t h)).trans
      ((joint x).const _).le)

theorem Contact.scores (R : Contact G m c C s M) (hx : x ∈ rectangle M)
    (ht : Outside G m c s M x) (i : I) (d : A s i) : G.ordinary s m x i d ≤ c i := by
  by_cases hd : d ∈ M i
  · have hs : Function.update x i (pointMass d) ∈ rectangle M := by
      intro j b hb
      by_cases hj : j = i
      · subst j
        rw [Function.update_self] at hb
        by_cases he : b = d
        · exact he.symm ▸ hd
        simp [pointMass,he] at hb
      rw [Function.update_of_ne hj] at hb
      exact hx j _ hb
    have le := (transition G (Function.update x i (pointMass d))).mono_support
      (fun t hp => R.box t (R.stays hs t hp) i)
    rw [transition_mean,Law.const] at le
    exact le
  have hh := ht i d hd
  unfold reference at hh
  rw [Law.sub,Law.const] at hh
  exact (sub_neg.mp hh).le

theorem Contact.edge (R : Contact G m c C s M) {ρ : ℝ} (he : 0 < ρ) (hs : s ∈ C)
    (ha : ∀ i, a i ∈ M i) (ht : 0 < (G.move s a).mass t) :
    G.Edge m c ρ C s t := by
  obtain ⟨x,hx,out⟩ := R.tested
  have ev : ∀ᶠ n in atTop, ∀ i d, G.ordinary s m (tremble x a univ n) i d ≤ c i + ρ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun d => ?_
    have h := (continuous_play_mean i (fun z : Joint A s =>
      (G.move s z).mean (fun u => m u i)) d).continuousAt.tendsto.comp
      (tremble_limit x a univ)
    have hi := R.scores hx out i d
    exact h.eventually (ge_mem_nhds (show G.ordinary s m x i d < c i + ρ from
      hi.trans_lt (lt_add_of_pos_right _ he)))
  obtain ⟨n,hn⟩ := ev.exists
  refine ⟨hs,tremble x a univ n,⟨R.stays ?_,hn⟩,reachable ?_ ht⟩
  · intro j d hd
    rcases tremble_support _ _ _ _ j d hd with hp | ⟨_,rfl⟩
    · exact hx _ _ hp
    exact ha j
  · rw [joint_mass]
    exact prod_pos fun j _ => by simpa [tremble] using blend_pos (x j) (a j) n

variable {J : Menu A}
/-- Giving each corner a little probability realizes every arc at any positive slack. -/
theorem Layer.communicates (L : Layer G m c C J)
    (graph : ∀ s ∈ C, ∀ t ∈ C, Relation.ReflTransGen (Arc G J) s t)
    (ρ : ℝ) (hρ : 0 < ρ) : G.Communicates m c ρ C := by
  intro s hs t ht
  suffices hh : ∀ v, Relation.ReflTransGen (Arc G J) s v →
      v ∈ C ∧ Relation.ReflTransGen (G.Edge m c ρ C) s v from (hh t (graph s hs t ht)).2
  intro v hv
  induction hv with
  | refl => exact ⟨hs,.refl⟩
  | tail _ h ih =>
    obtain ⟨M,hM,a,ha,ht⟩ := h
    have R := L.contact _ ih.1 M hM
    exact ⟨R.stay a ha _ ht,ih.2.tail (R.edge hρ ih.1 ha ht)⟩

theorem Layer.region (L : Layer G D.m (ceiling α η) C J)
    (land : Landscape D η b V) (act : ∀ t ∈ C, ¬ G.Statewise t)
    (box : ∀ t ∈ C, α ∈ D.box η t)
    (graph : ∀ s ∈ C, ∀ t ∈ C, Relation.ReflTransGen (Arc G J) s t) :
    Region D η b V C α := by
  refine ⟨land,act,box,?_⟩
  exact (L.communicates graph η land.small.1).raise fun i => by
    unfold ceiling
    linarith only [land.small.1]

end

/-! The strengthened guardian certificate. Witnesses may depend both on
the outside action and on the protecting distribution. Tests are stated
in unnormalized form so that they can be passed through a limit. -/
section
open Finset Filter Topology Discounted Game.Occupation Game.Top Index Morse

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s t : S}
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}
variable {M : ∀ i, Finset (A s i)} {x : Mix A s} {a : Joint A s}
variable {D : G.Data} {V : S → (I → ℝ) → ℝ} {η b : ℝ} {α : I → ℝ}
variable {U : S → Set (I → ℝ)} {J : Menu A} {u : S → I → ℝ}

/-- Continuation labels respecting the regions outside the set. -/
def Exterior (D : G.Data) (η : ℝ) (U : S → Set (I → ℝ))
    (C : Finset S) (u : S → I → ℝ) :=
  ∀ t ∉ C, (G.Statewise t → u t = D.v t) ∧
    (¬ G.Statewise t → u t ∈ U t ∧ u t ∈ interior (D.box η t))

open Classical in
/-- Expected gain relative to the reference level on exit. -/
def excess (G : Game A) (C : Finset S) (α : I → ℝ)
    (u : S → I → ℝ) (x : Mix A s) (i : I) (d : A s i) :=
  (transition G (Function.update x i (pointMass d))).mean fun t =>
    if t ∈ C then 0 else u t i - α i

/-- Mixed choices in the rectangle satisfying the tight controller test. -/
def Allowed (G : Game A) (m : S → I → ℝ) (c : I → ℝ) (s : S)
    (M : ∀ i, Finset (A s i)) (x : Mix A s) :=
  x ∈ rectangle M ∧ ∀ k, 1 < (M k).card → m s k = c k →
    ∀ i, i ≠ k → ∀ d, 0 ≤ (play i x d).mean (reference G m c s k)

/-- Every excluded action has an exterior label giving a strict loss. -/
def Strict (D : G.Data) (η : ℝ) (U : S → Set (I → ℝ)) (α : I → ℝ)
    (C : Finset S) (s : S) (M : ∀ i, Finset (A s i)) (x : Mix A s) :=
  ∀ i d, d ∉ M i → ∃ u, Exterior D η U C u ∧ excess G C α u x i d < 0

/-- System of linked action rectangles on the given states. -/
structure Network (G : Game A) (C : Finset S) (J : Menu A) : Prop where
  ne : C.Nonempty
  active : ∀ s ∈ C, ¬ G.Statewise s
  rows : ∀ s ∈ C, (J s).Nonempty
  separate : ∀ s ∈ C, Separate J s
  unique : ∀ s ∈ C, ∀ M ∈ J s, ∀ i j, 1 < (M i).card → 1 < (M j).card → i = j
  targets : ∀ s ∈ C, ∀ M ∈ J s, ∀ a : Joint A s, (∀ i, a i ∈ M i) →
    ∃ t ∈ C, (G.move s a).mass t = 1
  exits : ∀ s ∈ C, ∀ M ∈ J s, ∀ a : Joint A s, (∀ i, a i ∈ M i) →
    ∀ i d, d ∉ M i → ∃ t ∉ C, 0 < (G.move s (Function.update a i d)).mass t
  connect : ∀ s ∈ C, ∀ t ∈ C, Relation.ReflTransGen (Arc G J) s t

/-- Network with lower face and deviation guarantees. -/
structure Certificate (D : G.Data) (η : ℝ) (U : S → Set (I → ℝ)) (α : I → ℝ)
    (C : Finset S) (J : Menu A) : Prop extends Network G C J where
  common : ∀ s ∈ C, ∀ t ∈ C, U s = U t
  inside : ∀ s ∈ C, U s ⊆ D.box η s
  minima : ∀ s ∈ C, Minima (U s) α
  shared : ∀ s ∈ C, ∀ i, α i = D.lo η s i → ∀ t ∈ C, α i = D.lo η t i
  prepared : ∀ s ∈ C, ∀ M ∈ J s, ∃ x, Allowed G D.m (ceiling α η) s M x
  tests : ∀ s ∈ C, ∀ M ∈ J s, ∀ x, Allowed G D.m (ceiling α η) s M x →
    Strict D η U α C s M x

theorem Network.stay (N : Network G C J) (hs : s ∈ C) (hM : M ∈ J s)
    (ha : ∀ i, a i ∈ M i) (ht : 0 < (G.move s a).mass t) : t ∈ C := by
  obtain ⟨z,hz,he⟩ := N.targets s hs M hM a ha
  exact (Law.mass_one_unique _ he ht).symm ▸ hz

theorem Exterior.lower (he : 0 < η) (h : Exterior D η U C u) (ht : t ∉ C) (i : I) :
    D.m t i - η < u t i := by
  by_cases hs : G.Statewise t
  · rw [(h t ht).1 hs]
    exact (sub_lt_self _ he).trans_le (D.floor_le _ hs _)
  exact (Data.mem_interior_box.mp ((h t ht).2 hs).2 i).1

theorem Strict.outside (he : 0 < η) (box : ∀ t ∈ C, ∀ i, D.m t i ≤ ceiling α η i)
    (h : Strict D η U α C s M x) : Outside G D.m (ceiling α η) s M x := by
  intro i d hd
  obtain ⟨u,hu,low⟩ := h i d hd
  unfold reference play
  rw [Law.sub,Law.const,← transition_mean,← Law.const
    (transition G (Function.update x i (pointMass d))) (ceiling α η i),← Law.sub]
  refine lt_of_le_of_lt (Law.mono _ ?_) low
  intro t
  by_cases ht : t ∈ C
  · rw [ite_eq_left ht]
    exact sub_nonpos.mpr (box t ht i)
  rw [ite_eq_right ht]
  unfold ceiling
  linarith only [hu.lower he ht i]

namespace Certificate
variable (P : Certificate D η U α C J)
include P

theorem box (hs : s ∈ C) : α ∈ D.box η s := by
  rw [Data.box_eq]
  have sub := P.inside s hs
  rw [Data.box_eq] at sub
  exact (P.minima s hs).bounds sub

theorem bound (s) (hs : s ∈ C) (i : I) : D.m s i ≤ ceiling α η i :=
  sub_le_iff_le_add.mp (P.box hs i).1

theorem layer (he : 0 < η) : Layer G D.m (ceiling α η) C J := by
  refine ⟨P.ne,P.rows,P.separate,?_⟩
  intro s hs M hM
  obtain ⟨x,hx⟩ := P.prepared s hs M hM
  exact ⟨P.bound,P.unique s hs M hM,fun _ ha _ ht => P.stay hs hM ha ht,
    x,hx.1,(P.tests s hs M hM x hx).outside he P.bound⟩

theorem region (land : Landscape D η b V) : Region D η b V C α :=
  (P.layer land.small.1).region land P.active (fun _ hs => P.box hs) P.connect

end Certificate
end

/-! A weak witness at interior exterior labels still gives a strict
minmax test. At any allowed product, every other tight player is
protected against a unilateral change. -/
section
open Finset Filter Topology Discounted Game.Occupation Game.Top Index Morse

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s t : S}
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}
variable {M : ∀ i, Finset (A s i)} {x : Mix A s} {a : Joint A s}
variable {D : G.Data} {V : S → (I → ℝ) → ℝ} {η b : ℝ} {α : I → ℝ}
variable {U : S → Set (I → ℝ)} {J : Menu A} {u : S → I → ℝ}

/-- Weak version of the exterior deviation test. -/
def Weak (D : G.Data) (η : ℝ) (U : S → Set (I → ℝ)) (α : I → ℝ)
    (C : Finset S) (s : S) (M : ∀ i, Finset (A s i)) (x : Mix A s) :=
  ∀ i d, d ∉ M i → ∃ u, Exterior D η U C u ∧ excess G C α u x i d ≤ 0

namespace Network
variable (N : Network G C J)
include N

theorem escape (hs : s ∈ C) (hM : M ∈ J s) (hx : x ∈ rectangle M)
    (i : I) (d : A s i) (hd : d ∉ M i) :
    ¬ G.Stays C (Function.update x i (pointMass d)) := by
  obtain ⟨a,ha⟩ := (joint x).some_mass
  obtain ⟨t,ht,ht'⟩ := N.exits s hs M hM a (fun j => hx _ _ (action_of_pos ha j)) i d hd
  intro h
  refine ht (h _ (reachable ?_ ht'))
  rw [joint_mass]
  apply prod_pos
  intro j _
  by_cases hj : j = i
  · subst j
    simp [pointMass]
  rw [Function.update_of_ne hj,Function.update_of_ne hj]
  exact action_of_pos ha j

theorem minimal (hs : s ∈ C) (hM : M ∈ J s) (hx : x ∈ rectangle M)
    (stay : G.Stays C x) (i : I) (d : A s i) (hd : d ∉ M i) :
    ∃ (z : Joint A s) (q : ℝ) (ρ : Law S), z i = d ∧ G.MinimalExit C x z {i} q ρ := by
  obtain ⟨a,_⟩ := (joint x).some_mass
  let z := Function.update a i d
  have he : ¬ G.Stays C (force x z {i}) := by
    rw [force_one,show z i = d from Function.update_self _ _ _]
    exact N.escape hs hM hx i d hd
  obtain ⟨K,hK,q,ρ,h⟩ := stay.minimal he
  have eq : K = {i} := eq_of_subset_of_card_le hK
    (by rw [card_singleton]; exact card_pos.mpr h.active)
  exact ⟨z,q,ρ,Function.update_self _ _ _,eq ▸ h⟩

theorem outside (he : 0 < η) (box : ∀ t ∈ C, ∀ i, D.m t i ≤ ceiling α η i)
    (hs : s ∈ C) (hM : M ∈ J s) (hx : x ∈ rectangle M)
    (h : Weak D η U α C s M x) : Outside G D.m (ceiling α η) s M x := by
  classical
  intro i d hd
  obtain ⟨u,hu,low⟩ := h i d hd
  let p := transition G (Function.update x i (pointMass d))
  let F (t : S) := (if t ∈ C then 0 else u t i - α i) - (D.m t i - ceiling α η i)
  have nonneg (t : S) : 0 ≤ F t := by
    by_cases ht : t ∈ C
    · simpa [F,ht] using box t ht i
    simp only [F,ht,↓reduceIte,ceiling]
    linarith only [hu.lower he ht i]
  have pos : 0 < p.mean F := by
    by_contra! hle
    apply N.escape hs hM hx i d hd
    intro t ht
    by_contra hn
    have eq := p.at_ceiling (f := fun t => -F t) (a := 0)
      (by simpa only [Law.mean,mul_neg,sum_neg_distrib,neg_nonneg] using hle)
      (fun z _ => neg_nonpos.mpr (nonneg z)) t ht
    simp only [F,hn,↓reduceIte,ceiling] at eq
    linarith only [eq,hu.lower he hn i]
  unfold F at pos
  rw [Law.sub,Law.sub,Law.const] at pos
  unfold reference play
  rw [Law.sub,Law.const,← transition_mean]
  change p.mean _ - ceiling α η i < 0
  change p.mean (fun t => if t ∈ C then 0 else u t i - α i) ≤ 0 at low
  linarith only [pos,low]

end Network

theorem Allowed.protect [∀ s i, Nonempty (A s i)] (hm : Converges G m)
    (R : Contact G m c C s M) (hx : Allowed G m c s M x) (ho : Outside G m c s M x)
    {j : I} (ht : m s j = c j) (i : I) (hi : i ≠ j) (d : A s i) :
    0 ≤ (play i x d).mean (reference G m c s j) := by
  classical
  by_cases hv : 1 < (M j).card
  · exact hx.2 _ hv ht i hi d
  obtain ⟨b,hb⟩ := (x j).some_mass
  have single {a} (ha : a ∈ M j) : a = b :=
    by_contra fun hn => hv (one_lt_card.mpr ⟨_,ha,_,hx.1 j _ hb,hn⟩)
  have fix : x j = pointMass b := by
    apply mass_injective
    funext a
    have eq : (x j).mean (fun d => if d = a then 1 else 0) = (if b = a then 1 else 0) := by
      refine ((x j).congr_support (g := fun _ => if b = a then 1 else 0) ?_).trans
        ((x j).const _)
      intro d hd
      rw [single (hx.1 _ _ hd)]
    simpa [Law.mean,pointMass,eq_comm] using eq
  have low : (joint x).mean (reference G m c s j) ≤ 0 := by
    unfold reference
    rw [Law.sub,Law.const,← transition_mean]
    exact sub_nonpos.mpr (((transition G x).mono_support fun t ht =>
      R.box t (R.stays hx.1 t ht) j).trans (Law.const _ _).le)
  exact one_change b x _ (guaranteed hm ht) fix
    (fun z hz => ho _ _ (fun h => hz (single h))) low i hi d
end

/-! An indifferent exterior change would produce a feasible direction
with negative derivative and zero owner component. The exclusion holds
at stationary points and at first contacts, including simultaneous ones. -/
section
open Finset Filter Topology Discounted Game.Occupation Game.Top Index Morse

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s t : S}
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}
variable {M : ∀ i, Finset (A s i)} {x : Mix A s} {a : Joint A s}
variable {D : G.Data} {V : S → (I → ℝ) → ℝ} {η b r : ℝ} {α w : I → ℝ}
variable {U : S → Set (I → ℝ)} {J : Menu A} {u : S → I → ℝ}
variable {i : I} {d : A s i} {q : ℝ} {ρ : Law S}

theorem excess_mean (h : G.Exit C (Function.update x i (pointMass d)) q ρ)
    (w : I → ℝ) (u : S → I → ℝ) :
    excess G C w u x i d = q * ρ.mean (offset w u i) := by
  rw [← h.mean]
  unfold excess
  rw [transition_mean]
  rfl

theorem protected_face (ex : G.Exit C (Function.update x i (pointMass d)) q ρ)
    (hq : 0 < q) (he : 0 < η) (hu : D.Inputs η u)
    (hbox : ∀ t ∈ C, ∀ j, D.m t j ≤ ceiling α η j)
    (j : I) (hw : w j = α j)
    (prot : 0 ≤ (play i x d).mean (reference G D.m (ceiling α η) s j)) :
    0 ≤ ρ.mean (offset w u j) := by
  unfold reference play at prot
  rw [Law.sub,Law.const,← transition_mean] at prot
  let p := transition G (Function.update x i (pointMass d))
  apply nonneg_of_mul_nonneg_right _ hq
  rw [← ex.mean,forecast,← transition_mean]
  have low : 0 ≤ p.mean (fun t => D.m t j - ceiling α η j) := by
    rw [Law.sub,Law.const]
    exact prot
  refine low.trans (p.mono ?_)
  intro t
  by_cases ht : t ∈ C
  · rw [ite_eq_left ht]
    exact sub_nonpos.mpr (hbox t ht j)
  rw [ite_eq_right ht,offset,hw,ceiling]
  linarith only [((hu.box he.le t) j).1]

variable [∀ s i, Nonempty (A s i)]
namespace Network
variable (N : Network G C J)
include N

theorem excludes_at (R : Region D η b V C α) (hs : s ∈ C) (hM : M ∈ J s)
    (hx : Allowed G D.m (ceiling α η) s M x) (ho : Outside G D.m (ceiling α η) s M x)
    (hd : d ∉ M i) (hl : α ≤ w) (hh : w ≤ G.high s) (hu : D.Inputs η u)
    (low : ∀ t ∉ C, G.live V t (u t) < V s w)
    (sign : ∀ z, Morse.Feasible (D.lo η s) (G.high s) w z →
      z i = 0 → 0 ≤ fderiv ℝ (V s) w z) :
    excess G C w u x i d ≠ 0 := by
  intro eq
  have box (t) (ht : t ∈ C) (j : I) : D.m t j ≤ ceiling α η j :=
    sub_le_iff_le_add.mp (R.box t ht j).1
  have T : Contact G D.m (ceiling α η) C s M :=
    ⟨box,N.unique s hs M hM,fun _ ha _ ht => N.stay hs hM ha ht,x,hx.1,ho⟩
  have stay := T.stays hx.1
  obtain ⟨a,q,ρ,he,ex⟩ := N.minimal hs hM hx.1 stay i d hd
  have exit := ex.exit
  rw [force_one,he] at exit
  rw [excess_mean exit] at eq
  have neutral := (mul_eq_zero.mp eq).resolve_left ex.positive.ne'
  have neutral' (j : I) (hj : ({i} : Finset I) = {j}) : ρ.mean (offset w u j) = 0 :=
    (singleton_inj.mp hj) ▸ neutral
  have land := R.land
  have he' := land.small.1
  have safe : G.Admits D.m w (3 * η) C x := by
    refine ⟨stay,fun j z => (T.scores hx.1 ho j z).trans ?_⟩
    unfold ceiling
    linarith only [hl j,he']
  have W := R.at_label hl hh
  have neg := ex.negative land.potential N.active W.box he' land.small.2.le hu
    W.comm hs safe neutral' low
  let z := fun j => ρ.mean (offset w u j)
  have feas : Morse.Feasible (D.lo η s) (G.high s) w z := by
    intro j
    constructor
    · intro hw
      by_cases hj : j = i
      · subst j
        exact neutral.ge
      have ha := (hl j).antisymm (hw.trans_le (R.box s hs j).1)
      have ht : D.m s j = ceiling α η j := by
        rw [ceiling,ha,hw,Data.lo,sub_add_cancel]
      have hp := hx.protect (D.floors.converges D.caps) T ho ht i (Ne.symm hj) d
      exact protected_face exit ex.positive he' hu box _ ha.symm hp
    intro hw
    refine (ρ.mono (g := fun _ => 0) ?_).trans_eq (ρ.const _)
    intro t
    rw [offset,hw]
    exact sub_nonpos.mpr (((hu.box he'.le t) j).2)
  have hp := sign z feas neutral
  exact neg.not_ge hp

/-- At the coordinate minimum, equality cannot hold if no point of the
strict component has yet attained that coordinate. -/
theorem first_contact (R : Region D η b V C α) (tu : D.Tuple η V r U)
    (hs : s ∈ C) (hM : M ∈ J s) (hm : Minima (U s) α)
    (hx : Allowed G D.m (ceiling α η) s M x) (ho : Outside G D.m (ceiling α η) s M x)
    (hd : d ∉ M i) (hi : ∀ z ∈ U s, α i < z i) (hu : Exterior D η U C u) :
    excess G C α u x i d ≠ 0 := by
  classical
  obtain ⟨w,hw,hwi⟩ := hm.attain i
  have P := R.land.potential
  have hv := P.smooth s
  have part := (tu s).2 (N.active s hs)
  have contact (z) (hz : z ∈ U s) : w i < z i := hwi.trans_lt (hi _ hz)
  have hh := contact_height hv.continuous part hw contact
  have upper := (part_closure_subset hv.continuous part hw).1.2
  have W := R.at_label (hm.lower w hw) upper
  let v (t : S) := if t ∈ C then w else u t
  have hv' : D.Inputs η v := by
    intro t
    by_cases ht : t ∈ C
    · simp only [v,ht,↓reduceIte]
      exact ⟨fun h => (N.active _ ht h).elim,fun _ => W.box t ht⟩
    simp only [v,ht,↓reduceIte]
    exact ⟨(hu _ ht).1,fun h => interior_subset ((hu t ht).2 h).2⟩
  have low (t : S) (ht : t ∉ C) : G.live V t (v t) < V s w := by
    by_cases solved : G.Statewise t
    · rw [live,ite_eq_left solved]
      exact P.pos s (N.active s hs) w
    rw [live,ite_eq_right solved,hh,show v t = u t from ite_eq_right ht]
    exact (part_subset ((tu _).2 solved) ((hu _ ht).2 solved).1).2
  have ne := N.excludes_at R hs hM hx ho hd (hm.lower w hw) upper hv' low
    (fun _ hf hz => contact_deriv hv part hw contact hf hz.le)
  have eq : excess G C w v x i d = excess G C α u x i d := by
    unfold excess
    refine Law.congr_support _ fun t _ => ?_
    by_cases ht : t ∈ C <;> simp [v,ht,hwi]
  exact eq ▸ ne

end Network
end

end MathEconLib.GameTheory.Stochastic.Game.Guardian
end
