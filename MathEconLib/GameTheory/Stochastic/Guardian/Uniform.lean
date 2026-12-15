/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Allocation.Lower
public import MathEconLib.ForMathlib.Topology.UniformWitness

/-!
# Top Guardian Uniform

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Guardian
open Finset Filter Topology Discounted Game.Occupation Game.Top Index Morse

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s t : S}

/-! Compactness and coordinatewise minimization give one strict exterior
witness per outside action. The witnesses survive small changes in the
coordinate minima, with the original set of products kept fixed. -/
section
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}
variable {M : ∀ i, Finset (A s i)} {x : Mix A s}
variable {D : G.Data} {V : S → (I → ℝ) → ℝ} {η b : ℝ} {α β : I → ℝ}
variable {U : S → Set (I → ℝ)} {J : Menu A} {u : S → I → ℝ}

theorem allowed_compact : IsCompact {x | Allowed G m c s M x} := by
  apply IsClosed.isCompact
  unfold Allowed
  simp only [Set.ofPred_and,Set.ofPred_forall]
  refine (rectangle_closed M).inter (isClosed_iInter fun k =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun i =>
    isClosed_iInter fun _ => isClosed_iInter fun d => ?_)
  exact isClosed_le continuous_const (continuous_play_mean _ _ _)

theorem excess_cont (G : Game A) (C : Finset S) (u : S → I → ℝ) (i : I) (d : A s i) :
    Continuous (fun p : (I → ℝ) × Mix A s => excess G C p.1 u p.2 i d) := by
  classical
  unfold excess Law.mean
  refine continuous_finsetSum _ fun t _ => Continuous.mul ?_ ?_
  · exact (continuous_play_mean i (fun a : Joint A s => (G.move s a).mass t) d).comp continuous_snd
  change Continuous (fun p : (I → ℝ) × Mix A s => if t ∈ C then (0 : ℝ) else u t i - p.1 i)
  by_cases ht : t ∈ C
  · simp only [ht,↓reduceIte]
    exact continuous_const
  simp only [ht,↓reduceIte]
  exact continuous_const.sub ((continuous_apply i).comp continuous_fst)

theorem uniform {K : Set (Mix A s)} (hc : IsCompact K) (hn : K.Nonempty)
    {i : I} (d : A s i)
    (test : ∀ x ∈ K, ∃ u, Exterior D η U C u ∧ excess G C α u x i d < 0) :
    ∃ u, Exterior D η U C u ∧ ∃ b : ℝ, 0 < b ∧ ∀ x ∈ K, excess G C α u x i d ≤ -b := by
  classical
  let P (x : Mix A s) (t : S) :=
    if t ∈ C then 0 else (transition G (Function.update x i (pointMass d))).mass t
  let B (t : S) := {r : ℝ | ∃ v : I → ℝ, v i = r ∧
    (t ∉ C → (G.Statewise t → v = D.v t) ∧
      (¬ G.Statewise t → v ∈ U t ∧ v ∈ interior (D.box η t)))}
  have eq (x : Mix A s) (u : S → I → ℝ) :
      excess G C α u x i d = ∑ t, P x t * (u t i - α i) := by
    refine sum_congr rfl fun t _ => ?_
    by_cases ht : t ∈ C <;> simp [P,ht]
  have cont (t : S) : ContinuousOn (fun x => P x t) K := by
    by_cases ht : t ∈ C
    · simp [P,ht,continuousOn_const]
    simp only [P,ht,↓reduceIte]
    exact (continuous_play_mean i (fun a : Joint A s => (G.move s a).mass t) d).continuousOn
  have pos (x) (_ : x ∈ K) (t) : 0 ≤ P x t := by
    unfold P
    split
    · exact le_rfl
    exact Law.pos _ _
  have case' (x) (hx : x ∈ K) : ∃ v : S → ℝ, (∀ t, v t ∈ B t) ∧
      ∑ t, P x t * (v t - α i) < 0 := by
    obtain ⟨u,hu,low⟩ := test x hx
    rw [eq] at low
    exact ⟨fun t => u t i,fun t => ⟨u t,rfl,hu t⟩,low⟩
  obtain ⟨v,hv,b,hb,h⟩ := Witness.uniform hc hn pos cont case'
  choose u hu hu' using hv
  refine ⟨u,hu',b,hb,?_⟩
  intro x hx
  simpa only [eq,hu] using h x hx

/-- Exterior labels indexed by a state, rectangle and excluded action. -/
abbrev Choice (A : S → I → Type) :=
  ∀ s, (∀ i, Finset (A s i)) → ∀ i, A s i → S → I → ℝ

/-- Fixed exterior witnesses for all excluded actions. -/
def Fixed (D : G.Data) (η : ℝ) (U : S → Set (I → ℝ)) (α : I → ℝ)
    (C : Finset S) (J : Menu A) (F : Choice A) (β : I → ℝ) :=
  ∀ s ∈ C, ∀ M ∈ J s, ∀ i d, d ∉ M i → Exterior D η U C (F s M i d) ∧
    ∀ x, Allowed G D.m (ceiling α η) s M x → excess G C β (F s M i d) x i d < 0

theorem Certificate.fixed (P : Certificate D η U α C J) :
    ∃ F, Fixed D η U α C J F α := by
  have h (s) (M) (i) (d : A s i) : ∃ u, s ∈ C → M ∈ J s → d ∉ M i →
      Exterior D η U C u ∧ ∀ x, Allowed G D.m (ceiling α η) s M x →
        excess G C α u x i d < 0 := by
    by_cases ok : s ∈ C ∧ M ∈ J s ∧ d ∉ M i
    · obtain ⟨hs,hM,hd⟩ := ok
      obtain ⟨u,hu,b,hb,h⟩ := uniform (K := {x | Allowed G D.m (ceiling α η) s M x})
        allowed_compact (P.prepared s hs M hM) d (fun x hx => P.tests s hs M hM x hx i d hd)
      exact ⟨u,fun _ _ _ => ⟨hu,fun x hx => (h x hx).trans_lt (neg_lt_zero.mpr hb)⟩⟩
    exact ⟨0,fun h k l => (ok ⟨h,k,l⟩).elim⟩
  choose F hF using h
  exact ⟨F,fun s hs M hM i d hd => hF s M i d hs hM hd⟩

theorem Fixed.near {F : Choice A} (h : Fixed D η U α C J F β) :
    ∀ᶠ γ in 𝓝 β, Fixed D η U α C J F γ := by
  unfold Fixed
  refine eventually_all.mpr fun s => eventually_all.mpr fun hs =>
    eventually_all.mpr fun M => eventually_all.mpr fun hM =>
    eventually_all.mpr fun i => eventually_all.mpr fun d => eventually_all.mpr fun hd => ?_
  obtain ⟨hu,hh⟩ := h s hs M hM i d hd
  let P (γ : I → ℝ) (x : Mix A s) := excess G C γ (F s M i d) x i d < 0
  have ev : ∀ᶠ γ in 𝓝 β, ∀ x ∈ {x | Allowed G D.m (ceiling α η) s M x}, P γ x := by
    refine allowed_compact.eventually_forall_of_forall_eventually (P := P) ?_
    intro x hx
    have hcont := (excess_cont G C (F s M i d) i d).tendsto (β,x)
    exact hcont.eventually (gt_mem_nhds (hh x hx))
  exact ev.mono fun _ hz => ⟨hu,hz⟩
end

/-! At the terminal strict level a new floor can be touched in the
closure of some member components. The witness tests hold there before
any pruning, even when those new floors are not yet shared. -/
section
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}
variable {M : ∀ i, Finset (A s i)} {x : Mix A s}
variable {D : G.Data} {V : S → (I → ℝ) → ℝ} {η b r : ℝ} {α β : I → ℝ}
variable {U W : S → Set (I → ℝ)} {J : Menu A} {u : S → I → ℝ} {F : Choice A}

/-- Certificate at the limit of an ascending family of levels. -/
structure Arrival (D : G.Data) (η : ℝ) (U : S → Set (I → ℝ)) (α : I → ℝ)
    (C : Finset S) (J : Menu A) : Prop extends Network G C J where
  common : ∀ s ∈ C, ∀ t ∈ C, U s = U t
  inside : ∀ s ∈ C, U s ⊆ D.box η s
  minima : ∀ s ∈ C, Minima (U s) α
  prepared : ∀ s ∈ C, ∀ M ∈ J s, ∃ x, Allowed G D.m (ceiling α η) s M x
  tests : ∀ s ∈ C, ∀ M ∈ J s, ∀ x, Allowed G D.m (ceiling α η) s M x →
    Strict D η U α C s M x

theorem Certificate.arrival (P : Certificate D η U α C J) :
    Arrival D η U α C J :=
  ⟨P.toNetwork,P.common,P.inside,P.minima,P.prepared,P.tests⟩

theorem Arrival.certificate (P : Arrival D η U α C J)
    (h : ∀ s ∈ C, ∀ i, α i = D.lo η s i → ∀ t ∈ C, α i = D.lo η t i) :
    Certificate D η U α C J :=
  ⟨P.toNetwork,P.common,P.inside,P.minima,h,P.prepared,P.tests⟩

theorem Arrival.layer (P : Arrival D η U α C J) (he : 0 < η) :
    Layer G D.m (ceiling α η) C J := by
  have box (s) (hs : s ∈ C) (i : I) : D.m s i ≤ ceiling α η i := by
    have h := P.inside s hs
    rw [Data.box_eq] at h
    exact sub_le_iff_le_add.mp (((P.minima s hs).bounds h).1 i)
  refine ⟨P.ne,P.rows,P.separate,?_⟩
  intro s hs M hM
  obtain ⟨x,hx⟩ := P.prepared s hs M hM
  exact ⟨box,P.unique s hs M hM,fun _ ha _ ht => P.stay hs hM ha ht,
    x,hx.1,(P.tests s hs M hM x hx).outside he box⟩

theorem Allowed.move {γ : I → ℝ} (h : Allowed G m c s M x)
    (hf : ∀ k, m s k = γ k → m s k = c k) : Allowed G m γ s M x := by
  refine ⟨h.1,?_⟩
  intro k hv hk i hi d
  have eq := hk.symm.trans (hf k hk)
  unfold reference
  rw [eq]
  exact h.2 k hv (hf k hk) i hi d

theorem Contact.has_allowed [∀ s i, Nonempty (A s i)] (hm : Converges G m)
    (R : Contact G m c C s M) :
    ∃ x, Allowed G m c s M x := by
  by_cases h : ∃ k, 1 < (M k).card ∧ m s k = c k
  · obtain ⟨k,hk,hc⟩ := h
    obtain ⟨a,ha⟩ := Classical.axiomOfChoice R.ne
    have ctrl : Controls M k := fun j hj hv => hj (R.unique _ _ hv hk)
    obtain ⟨x,hx,hp⟩ := R.protect hm ctrl ha hc
    have hx' := cut_sub hx
    refine ⟨x,hx',?_⟩
    intro l hl _ i hi d
    have eq := R.unique l k hl hk
    subst l
    simpa only [neg_zero,ctrl.baseline_eq ha hx'] using hp i hi d
  obtain ⟨x,hx,_⟩ := R.tested
  exact ⟨x,hx,fun k hv ht => (h ⟨k,hv,ht⟩).elim⟩

theorem Exterior.grow (hu : Exterior D η U C u) (sub : U ≤ W) : Exterior D η W C u := by
  intro t ht
  exact ⟨(hu _ ht).1,fun hs => ⟨sub _ ((hu _ ht).2 hs).1,((hu _ ht).2 hs).2⟩⟩

/-- Deviation tests at the closed endpoint. -/
def ClosedTests (D : G.Data) (η : ℝ) (U : S → Set (I → ℝ)) (α : I → ℝ)
    (C : Finset S) (J : Menu A) (F : Choice A) (β : I → ℝ) :=
  ∀ s ∈ C, ∀ M ∈ J s, ∀ i d, d ∉ M i → Exterior D η U C (F s M i d) ∧
    ∀ x, Allowed G D.m (ceiling α η) s M x → excess G C β (F s M i d) x i d ≤ 0

theorem Fixed.closed (h : Fixed D η U α C J F β) : ClosedTests D η U α C J F β := by
  intro s hs M hM i d hd
  obtain ⟨hu,hh⟩ := h s hs M hM i d hd
  exact ⟨hu,fun x hx => (hh x hx).le⟩

theorem closed_limit {T : Type} {l : Filter T} [l.NeBot] {f : T → I → ℝ}
    (h : Tendsto f l (𝓝 β)) (ev : ∀ᶠ n in l, Fixed D η U α C J F (f n)) :
    ClosedTests D η U α C J F β := by
  intro s hs M hM i d hd
  obtain ⟨n,hn⟩ := ev.exists
  refine ⟨(hn _ hs _ hM i d hd).1,?_⟩
  intro x hx
  have tt := h.prodMk_nhds (tendsto_const_nhds (x := x))
  have hh := ((excess_cont G C (F s M i d) i d).tendsto (β,x)).comp tt
  exact le_of_tendsto hh (ev.mono fun _ h' => ((h' s hs M hM i d hd).2 x hx).le)
end

/-! Transfer one strict test between two member sets that need not
be nested. They agree on the relevant incoming component. Terms lost
from the old sum are nonnegative, and terms gained cost arbitrarily little. -/
section
variable {G : Game A} {C B : Finset S} {M : ∀ i, Finset (A s i)} {x : Mix A s}
variable {D : G.Data} {V : S → (I → ℝ) → ℝ} {η c a b : ℝ} {α β : I → ℝ}
variable {U W : S → Set (I → ℝ)} {i : I} {d : A s i}

theorem Strict.transfer (h : Strict D η W α B s M x)
    (land : Landscape D η c V) (tw : D.Tuple η V a W) (sub : W ≤ U)
    (active : ∀ t ∈ B, ¬ G.Statewise t) (active' : ∀ t ∈ C, ¬ G.Statewise t)
    (same : ∀ t ∈ B, W t = W s) (same' : ∀ t ∈ C, W t = W s)
    (hm : Minima (W s) α) (he : β i = α i) (hd : d ∉ M i) :
    ∃ v, Exterior D η U C v ∧ excess G C β v x i d < 0 := by
  classical
  obtain ⟨u,hu,low⟩ := h i d hd
  let r := -excess G B α u x i d / 2
  have hr : 0 < r := half_pos (neg_pos.mpr low)
  have ex (t : S) (ht : t ∈ B) :
      ∃ z ∈ W t, z i < α i + r ∧ z ∈ interior (D.box η t) :=
    land.approx_label ((tw t).2 (active t ht)) ((same t ht).symm ▸ hm)
      (lt_add_of_pos_right _ hr)
  choose! w hw hle hf using ex
  let v (t : S) := if t ∈ B then w t else u t
  refine ⟨v,?_,?_⟩
  · intro t h
    by_cases ht : t ∈ B
    · simp only [v,ht,↓reduceIte]
      exact ⟨fun h => (active _ ht h).elim,fun _ => ⟨sub t (hw t ht),hf t ht⟩⟩
    simp only [v,ht,↓reduceIte]
    exact hu.grow sub t ht
  have cmp : excess G C β v x i d ≤ excess G B α u x i d + r := by
    unfold excess
    rw [← Law.const (transition G (Function.update x i (pointMass d))) r,← Law.add]
    refine Law.mono _ fun t => ?_
    by_cases ht : t ∈ B
    · by_cases ht' : t ∈ C
      · simp [ht,ht',hr.le]
      simp only [ht,ht',↓reduceIte,v,zero_add,he]
      linarith only [hle t ht]
    by_cases ht' : t ∈ C
    · have mem := ((hu t ht).2 (active' t ht')).1
      rw [same' _ ht'] at mem
      simp only [ht,ht',↓reduceIte]
      linarith only [hm.lower _ (subset_closure mem) i,hr]
    simp [v,ht,ht',he,hr.le]
  exact cmp.trans_lt (by unfold r; linarith only [low])
end

end MathEconLib.GameTheory.Stochastic.Game.Guardian
end

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Phase.Switch.Offers
open Filter Topology Discounted Index Occupation Morse Finset Guardian
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s t : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u : S → I → ℝ}
variable {U W : S → Set (I → ℝ)} {H R : Finset S} {w : I → ℝ} {n : S → ℝ}
variable {F : Phase D η c V a U n w H u W} {X Y E K C : Finset S}
variable {L : F.Switch R} {O : L.Offers} {M N : ∀ i, Finset (A s i)}
variable {α β : I → ℝ} {z : Joint A s}

/-! A sink of the paired graph is monochrome on each side separately.
For each repeated offer, the low restriction is precisely the intersection
of the retained corner sets. -/
section
/-- Every offered row satisfies the required guardian tests. -/
def Certified (O : L.Offers) : Prop :=
  ∀ {s X K M}, X ⊆ R → K ⊆ R → s ∈ K → (Disjoint K X ∨ K ⊆ X) →
    M ∈ O.rows s X K → L.Lower s X K M (O.keep s X K M)

/-- Rows shared by the two offers. -/
def both (O : L.Offers) (X Y E K : Finset S) (s : S) :=
  O.rows s X E ∩ O.rows s Y K

/-- Actions kept by both offers. -/
def retained (O : L.Offers) (X Y E K : Finset S) (s : S) (M : ∀ i, Finset (A s i)) :=
  O.keep s X E M ∩ O.keep s Y K M

/-- Rectangle obtained from jointly retained actions. -/
def row (O : L.Offers) (X Y E K : Finset S) (s : S) (M : ∀ i, Finset (A s i))
    (i : I) := (univ.filter fun z : Joint A s =>
      Sigma.mk s z ∈ O.retained X Y E K s M).image (fun z => z i)

/-- Menu of rectangles retained by both offers. -/
def menu (O : L.Offers) (X Y E K : Finset S) : Guardian.Menu A :=
  fun s => (O.both X Y E K s).image (O.row X Y E K s)

/-- Two offers with sufficient overlap on a closed communicating class. -/
structure Pair (O : L.Offers) (X Y E K C : Finset S) : Prop where
  certified : O.Certified
  yr : Y ⊆ R
  xy : X ⊆ Y
  ey : E ⊆ Y \ X
  ky : K ⊆ Y \ X
  sub : C ⊆ E ∩ K
  bottom : FiniteGraph.Bottom (O.arc X Y E K) C

namespace Pair
variable (P : O.Pair X Y E K C)
include P

theorem er : E ⊆ R := (subset_sdiff.mp P.ey).1.trans P.yr
theorem kr : K ⊆ R := (subset_sdiff.mp P.ky).1.trans P.yr
theorem cr : C ⊆ R := fun _ h => P.er (mem_inter.mp (P.sub h)).1
theorem active (s : S) (hs : s ∈ C) : ¬ G.Statewise s :=
  F.unsolved _ (L.block.sub (P.cr hs))

theorem left (hs : s ∈ C) (hM : M ∈ O.both X Y E K s) :
    L.Lower s X E M (O.keep s X E M) :=
  P.certified (P.xy.trans P.yr) P.er (mem_inter.mp (P.sub hs)).1
    (.inl (subset_sdiff.mp P.ey).2) (mem_inter.mp hM).1

theorem right (hs : s ∈ C) (hM : M ∈ O.both X Y E K s) :
    L.Lower s Y K M (O.keep s Y K M) :=
  P.certified P.yr P.kr (mem_inter.mp (P.sub hs)).2
    (.inr (subset_sdiff.mp P.ky).1) (mem_inter.mp hM).2

theorem member (hs : s ∈ C) (hM : M ∈ O.both X Y E K s) : M ∈ L.J s :=
  (O.valid (P.xy.trans P.yr) P.er (mem_inter.mp (P.sub hs)).1
    (.inl (subset_sdiff.mp P.ey).2) (mem_inter.mp hM).1).1

theorem top (hs : s ∈ C) (hM : M ∈ O.both X Y E K s) :
    L.block.Rect s L.e M := (L.fam s (P.cr hs)).1 _ (P.member hs hM)

theorem low (hs : s ∈ C) (hM : M ∈ O.both X Y E K s) :
    (O.retained X Y E K s M).Nonempty ∧
      O.retained X Y E K s M = if (G.switchRow s L.e M).highOne then
        O.keep s X E M else O.keep s Y K M := by
  obtain ⟨hl,hr⟩ := mem_inter.mp hM
  have l := (O.valid (P.xy.trans P.yr) P.er (mem_inter.mp (P.sub hs)).1
    (.inl (subset_sdiff.mp P.ey).2) hl).2
  have r := (O.valid P.yr P.kr (mem_inter.mp (P.sub hs)).2
    (.inr (subset_sdiff.mp P.ky).1) hr).2
  obtain ⟨h,e,_⟩ := (G.switchRow s L.e M).retained P.ey P.ky l r
  exact ⟨h,e⟩

theorem along (hs : s ∈ C) (ht : O.arc X Y E K s t) :
    L.neg t = L.neg s ∧ L.pos t = L.pos s := by
  have ht' := P.bottom.2.1 s hs t ht
  obtain ⟨M,hM,d,hd,rfl⟩ := ht
  obtain ⟨B,hB,_,W₀,M₀,_,h₀,r₀,e₀,same₀,_⟩ := P.left hs hM
  obtain ⟨T,hT,_,W₁,M₁,_,h₁,r₁,e₁,same₁,_⟩ := P.right hs hM
  have hl := (mem_inter.mp hd).1
  have hr := (mem_inter.mp hd).2
  rw [e₀] at hl
  rw [e₁] at hr
  obtain ⟨z,hz,rfl⟩ := (G.switch_acts _ _ _).mp hl
  obtain ⟨v,hv,he⟩ := (G.switch_acts _ _ _).mp hr
  have eq : v = z := eq_of_heq (Sigma.mk.inj he).2
  subst v
  have hb := (r₀.corners _ |>.mp hz).2
  have hc := (r₁.corners _ |>.mp hv).2
  have l := same₀ _ hb
  have r := same₁ _ hc
  rw [h₀.chose (P.cr ht'),h₀.chose (P.cr hs)] at l
  rw [h₁.chose (P.cr ht'),h₁.chose (P.cr hs)] at r
  have e (u : S) (hu : u ∈ C) := mem_sdiff.mp (P.ey (mem_inter.mp (P.sub hu)).1)
  exact ⟨by simpa only [side,(e _ hs).2,(e _ ht').2,↓reduceIte] using l,
    by simpa only [side,(e _ hs).1,(e _ ht').1,↓reduceIte] using r⟩

theorem same (hs : s ∈ C) (ht : t ∈ C) :
    L.neg t = L.neg s ∧ L.pos t = L.pos s := by
  suffices hh : ∀ v, Relation.ReflTransGen (O.arc X Y E K) s v →
      v ∈ C ∧ L.neg v = L.neg s ∧ L.pos v = L.pos s from
    (hh t (P.bottom.2.2 s hs t ht)).2
  intro v hv
  induction hv with
  | refl => exact ⟨hs,rfl,rfl⟩
  | @tail j k _ h ih =>
    have eq := P.along ih.1 h
    exact ⟨P.bottom.2.1 j ih.1 k h,eq.1.trans ih.2.1,eq.2.trans ih.2.2⟩

end Pair
end

/-! Project a nonempty intersection of retained action sets back to
a rectangle. Separation at the top ensures no multiplicity is lost. -/
section
theorem project_eq (h : O.retained X Y E K s M = (G.switchRow s L.e N).acts)
    (hn : ∃ z : Joint A s, ∀ i, z i ∈ N i) : O.row X Y E K s M = N := by
  obtain ⟨z,hz⟩ := hn
  funext i
  ext d
  constructor
  · intro hd
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
    have mem := (mem_filter.mp hy).2
    rw [h] at mem
    obtain ⟨v,hv,he⟩ := (G.switch_acts _ _ _).mp mem
    have eq : v = y := eq_of_heq (Sigma.mk.inj he).2
    subst v
    exact hv _
  intro hd
  refine mem_image.mpr ⟨Function.update z i d,mem_filter.mpr ⟨mem_univ _,?_⟩,
    Function.update_self _ _ _⟩
  rw [h]
  exact (G.switch_acts _ _ _).mpr ⟨_,own_corner hz hd,rfl⟩

namespace Pair
variable (P : O.Pair X Y E K C)
include P

theorem projection (hs : s ∈ C) (hM : M ∈ O.both X Y E K s) :
    O.retained X Y E K s M = (G.switchRow s L.e (O.row X Y E K s M)).acts ∧
    (∀ i, O.row X Y E K s M i ⊆ M i) ∧
    ∃ z : Joint A s, ∀ i, z i ∈ O.row X Y E K s M i := by
  have eq := (P.low hs hM).2
  have aux {B N} (h : L.Restricted s M B N)
      (e : O.retained X Y E K s M = (G.switchRow s L.e N).acts) :
      O.retained X Y E K s M = (G.switchRow s L.e N).acts ∧ (∀ i, N i ⊆ M i) ∧
        ∃ z : Joint A s, ∀ i, z i ∈ N i := by
    obtain ⟨p,hp⟩ := (P.low hs hM).1
    rw [e] at hp
    obtain ⟨z,hz,_⟩ := (G.switch_acts _ _ _).mp hp
    exact And.intro e (And.intro h.sub (show ∃ z : Joint A s, ∀ i, z i ∈ N i from ⟨z,hz⟩))
  split at eq
  · obtain ⟨_,_,_,_,_,_,_,r,e,_⟩ := P.left hs hM
    have h := aux r (eq.trans e)
    rwa [project_eq h.1 h.2.2]
  obtain ⟨_,_,_,_,_,_,_,r,e,_⟩ := P.right hs hM
  have h := aux r (eq.trans e)
  rwa [project_eq h.1 h.2.2]

theorem inclusion (hs : s ∈ C) (hM : M ∈ O.both X Y E K s) :
    rectangle (O.row X Y E K s M) ⊆ rectangle M :=
  fun _ hx i d hd => (P.projection hs hM).2.1 i (hx i d hd)

theorem count (hs : s ∈ C) : (O.menu X Y E K s).card = (O.both X Y E K s).card := by
  refine card_image_of_injOn ?_
  intro M hM N hN he
  obtain ⟨z,hz⟩ := (P.projection hs hM).2.2
  have h := pure_mem hz
  have h' := h
  rw [he] at h'
  by_contra hn
  have dis := (L.fam _ (P.cr hs)).2.1 _ (P.member hs hM) _ (P.member hs hN) hn
  exact Set.disjoint_left.mp dis (P.inclusion hs hM h) (P.inclusion hs hN h')

theorem separate (hs : s ∈ C) : Separate (O.menu X Y E K) s := by
  intro M hM N hN hn
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hM
  obtain ⟨Z,hZ,rfl⟩ := mem_image.mp hN
  have dis := (L.fam _ (P.cr hs)).2.1 _ (P.member hs hT) _ (P.member hs hZ)
    (fun eq => hn (eq ▸ rfl))
  exact dis.mono (P.inclusion hs hT) (P.inclusion hs hZ)

theorem chosen (hs : s ∈ C) (hM : M ∈ O.both X Y E K s)
    (hz : ∀ i, z i ∈ O.row X Y E K s M i) :
    G.destination ⟨s,z⟩ ∈ C ∧ (G.move s z).mass (G.destination ⟨s,z⟩) = 1 := by
  have h := P.projection hs hM
  refine ⟨P.bottom.2.1 _ hs _ ⟨M,hM,⟨s,z⟩,?_,rfl⟩,
    ((P.top hs hM).deterministic (fun i => h.2.1 i (hz i))).2⟩
  change Sigma.mk s z ∈ O.retained X Y E K s M
  rw [h.1]
  exact (G.switch_acts _ _ _).mpr ⟨_,hz,rfl⟩

theorem connect (hs : s ∈ C) (ht : t ∈ C) :
    Relation.ReflTransGen (Arc G (O.menu X Y E K)) s t := by
  suffices hh : ∀ v, Relation.ReflTransGen (O.arc X Y E K) s v →
      v ∈ C ∧ Relation.ReflTransGen (Arc G (O.menu X Y E K)) s v from
    (hh t (P.bottom.2.2 _ hs _ ht)).2
  intro v hv
  induction hv with
  | refl => exact ⟨hs,.refl⟩
  | @tail j k _ h ih =>
    refine ⟨P.bottom.2.1 _ ih.1 _ h,ih.2.tail ?_⟩
    obtain ⟨M,hM,p,hp,rfl⟩ := h
    change p ∈ O.retained X Y E K j M at hp
    rw [(P.projection ih.1 hM).1] at hp
    obtain ⟨z,hz,rfl⟩ := (G.switch_acts _ _ _).mp hp
    exact ⟨_,mem_image_of_mem _ hM,z,hz,zero_lt_one.trans_eq (P.chosen ih.1 hM hz).2.symm⟩

end Pair
end

end MathEconLib.GameTheory.Stochastic.Game.Phase.Switch.Offers
end
