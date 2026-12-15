/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Guardian.Ascent

/-!
# Top Guardian Occupation

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Guardian

/-! Average the residual inequality for a time long compared with the
discount horizon. Taking a limit yields an invariant occupation that
dominates the common punishment vector. -/
section
open Finset Filter Topology Discounted Game.Occupation Game.Top

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}

theorem aggregate {γ : ℝ} {X : Table A} {π : Law S} (sup : ∀ s, 0 < π.mass s → s ∈ C)
    (pr : ∀ s ∈ C, Prepared G m C γ s (X s)) (i : I) :
    (1+γ) * π.mean (value G i γ) ≤ γ * π.mean (Top.reward G X i) +
      π.mean (next G X (value G i γ)) := by
  rw [← Law.smul, ← Law.smul, ← Law.add]
  refine π.mono_support fun s hs => ?_
  have h := (pr s (sup s hs)).2 i
  unfold residual payoff at h
  rw [Law.sub,Law.const,Law.add,Law.smul,← transition_mean] at h
  exact sub_nonneg.mp h

theorem approximate (hm : Converges G m) (hc : ∀ t ∈ C, m t = c)
    (rows : ∀ t ∈ C, Nonempty (Row G m c C t)) (hn : C.Nonempty)
    (e : ℝ) (he : 0 < e) : ∃ X π, Approx G m c C X π e := by
  obtain ⟨r,hr⟩ := hn
  have clo : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ i t, |value G i γ t - m t i| ≤ e/2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun t => ?_
    simpa only [Real.dist_eq] using (tendsto_pi_nhds.mp (hm i) t).eventually
      (Metric.closedBall_mem_nhds _ (by positivity : 0 < e / 2))
  have pos : ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < γ := self_mem_nhdsWithin
  obtain ⟨γ,hγ,close,X,hX⟩ := (pos.and (clo.and (prepare hm hc rows))).exists
  have sm (k b : ℝ) (hb : 0 < b) : ∀ᶠ n in atTop, k * scale n ≤ b :=
    (scale_limit.const_mul k).eventually (ge_mem_nhds (by simpa using hb : k * 0 < b))
  obtain ⟨n,hbal,hval⟩ := ((sm 2 e he).and (sm (2*G.B) (γ*e/2) (by positivity))).exists
  let π := visits G C r X n
  have hp := visits_support G C r X hr n
  have hz (t : S) (ht : t ∈ C) := hazard_zero (hX t ht).1.2
  have zero : π.mean (fun t => hazard G C (X t)) = 0 :=
    (π.congr_support fun t ht => hz t (hp t ht)).trans (π.const _)
  have bd (f : S → ℝ) (R : ℝ) (hf : ∀ t, |f t| ≤ R) :
      |π.mean (next G X f) - π.mean f| ≤ 2 * R * scale n := by
    have hh := visits_bound G C r X n f R hf
    rw [zero,add_zero] at hh
    exact hh
  refine ⟨X,π,hp,fun t ht => (hz t ht).le.trans he.le,?_,?_,?_⟩
  · intro s hs i d
    exact ((hX s hs).1.1 i d).trans (add_le_add_right he.le _)
  · intro f R hR hf
    exact (bd f R hf).trans (by linarith only [mul_le_mul_of_nonneg_left hbal hR])
  · intro i
    have lo : c i - e/2 ≤ π.mean (value G i γ) := by
      refine (π.const _).symm.le.trans (π.mono_support ?_)
      intro s hs
      have hh := (abs_le.mp (close i s)).1
      rw [hc _ (hp s hs)] at hh
      linarith only [hh]
    have hi := (abs_le.mp ((bd _ _ (value_bound G i hγ)).trans hval)).2
    apply le_of_mul_le_mul_left _ hγ
    linarith only [hi,mul_le_mul_of_nonneg_left lo hγ.le,aggregate hp hX i]

theorem occupation (hm : Converges G m) (hc : ∀ t ∈ C, m t = c)
    (rows : ∀ t ∈ C, Nonempty (Row G m c C t)) (hn : C.Nonempty)
    (connect : ∀ s ∈ C, ∀ t ∈ C, Relation.ReflTransGen (Edge G m c C) s t) :
    ∃ b : I → ℝ, (∀ i, c i ≤ b i) ∧ Nonempty (SafeOccupation G m b C Unit) := by
  obtain ⟨X,π,h⟩ := limit (approximate hm hc rows hn)
  refine exact_occupation X π hc ?_ h
  intro s hs t ht
  exact Relation.ReflTransGen.mono (fun _ _ h => Edge.safe hm hc h) _ _ (connect s hs t ht)

theorem statewise (hf : G.Floor m) (cap : G.Cap m) (hc : ∀ t ∈ C, m t = c)
    (rows : ∀ t ∈ C, Nonempty (Row G m c C t))
    (connect : ∀ s ∈ C, ∀ t ∈ C, Relation.ReflTransGen (Edge G m c C) s t)
    (s : S) (hs : s ∈ C) : G.Statewise s := by
  obtain ⟨_,_,⟨O⟩⟩ := occupation (hf.converges cap) hc rows ⟨s,hs⟩ connect
  exact O.statewise cap s hs
end

/-! No guardian certificate can reach a level at which all member
components fill their boxes. It suffices that every floor is tight. -/
section
open Finset Filter Topology Discounted Game.Occupation Game.Top Index Morse

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s t : S}
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}
variable {M : ∀ i, Finset (A s i)} {x : Mix A s} {a : Joint A s}
variable {D : G.Data} {η : ℝ} {α : I → ℝ}
variable {U : S → Set (I → ℝ)} {J : Menu A}

omit [Fintype I] [Fintype S] in
theorem inside_baseline (ha : ∀ i, a i ∈ M i) {k : I} (hi : Internal k (M k) x) :
    baseline a k x ∈ rectangle M := by
  intro j d hd
  by_cases hj : j = k
  · subst j
    rw [baseline_own] at hd
    exact hi _ hd
  rw [baseline_other _ _ _ _ hj] at hd
  by_cases he : d = a j
  · exact he.symm ▸ ha j
  simp [pointMass,he] at hd

namespace Certificate
variable (P : Certificate D η U α C J)
include P

/-- Guardian row constructed from a retained rectangle. -/
def row (he : 0 < η) (hs : s ∈ C) (hM : M ∈ J s) (ha : ∀ i, a i ∈ M i)
    {k : I} (hk : Controls M k) : Row G D.m (ceiling α η) C s where
  k := k
  a := a
  D := M k
  stay := fun _ hd _ ht => P.stay hs hM (own_corner ha hd) ht
  excluded := ((P.layer he).contact s hs M hM).excluded hk ha
  strict := by
    intro x hi hp j hj d hd
    have test : Allowed G D.m (ceiling α η) s M (baseline a k x) := by
      refine ⟨inside_baseline ha hi,?_⟩
      intro i hv _ l hl z
      have eq : i = k := by_contra fun hn => hk i hn hv
      subst i
      simpa only [neg_zero] using hp _ hl z
    exact (P.tests s hs M hM _ test).outside he P.bound j d
      (fun h => hd (hk.single _ hj h (ha j)))

variable [Nonempty I]
theorem rows_at (he : 0 < η) (hs : s ∈ C) :
    Nonempty (Row G D.m (ceiling α η) C s) := by
  obtain ⟨M,hM⟩ := P.rows s hs
  have R := (P.layer he).contact s hs M hM
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice R.ne
  obtain ⟨k,hk⟩ := R.controller (Classical.arbitrary I)
  exact ⟨P.row he hs hM ha hk⟩

theorem edge (he : 0 < η) (hs : s ∈ C) (h : Arc G J s t) :
    Edge G D.m (ceiling α η) C s t := by
  obtain ⟨M,hM,a,ha,ht⟩ := h
  obtain ⟨k,hk⟩ := ((P.layer he).contact s hs M hM).controller (Classical.arbitrary I)
  refine ⟨hs,P.row he hs hM ha hk,a k,ha k,?_⟩
  change 0 < (G.move s (Function.update a k (a k))).mass t
  rwa [Function.update_eq_self]

variable [∀ s i, Nonempty (A s i)]
theorem exclusion (he : 0 < η) (floors : ∀ s ∈ C, ∀ i, α i = D.lo η s i) : False := by
  have hc : ∀ s ∈ C, D.m s = ceiling α η := by
    intro s hs
    funext i
    rw [ceiling,floors s hs,Data.lo,sub_add_cancel]
  have connect (s : S) (hs : s ∈ C) (t : S) (ht : t ∈ C) :
      Relation.ReflTransGen (Edge G D.m (ceiling α η) C) s t := by
    suffices h : ∀ u, Relation.ReflTransGen (Arc G J) s u →
        u ∈ C ∧ Relation.ReflTransGen (Edge G D.m (ceiling α η) C) s u from
      (h t (P.connect s hs t ht)).2
    intro u hu
    induction hu with
    | refl => exact ⟨hs,.refl⟩
    | tail _ h ih =>
      have hh := P.edge he ih.1 h
      obtain ⟨_,R,d,hd,ht⟩ := hh
      exact ⟨R.stay d hd _ ht,ih.2.tail (P.edge he ih.1 h)⟩
  obtain ⟨s,hs⟩ := P.ne
  exact P.active s hs (statewise D.floors D.caps hc (fun _ hx => P.rows_at he hx) connect s hs)

theorem top (he : 0 < η) (whole : ∀ s ∈ C, U s = D.box η s) : False := by
  refine P.exclusion he ?_
  intro s hs i
  have h : D.lo η s ∈ U s := by
    rw [whole s hs,Data.box_eq]
    exact ⟨le_rfl,fun j => (D.nondegenerate he.le s j).le⟩
  exact ((P.minima s hs).lower _ (subset_closure h) i).antisymm (P.box hs i).1

end Certificate
end

/-! Regular and incoming guardian obstructions. At the incoming
boundary a floor reached in the open component must be shared, while
a floor first touched in its closure need not yet be shared. -/
section
open Filter Topology Discounted Index Occupation Morse Finset

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s t : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u : S → I → ℝ}
variable {U W Y : S → Set (I → ℝ)} {H R K : Finset S} {w : I → ℝ} {n : S → ℝ}
variable {F : Phase D η c V a U n w H u W} {X : Finset S}
variable {L : F.Switch R} {M N : ∀ i, Finset (A s i)}
variable {α β : I → ℝ} {J : Menu A}

/-- Regular obstruction witnessed by a guardian certificate. -/
def Reg (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) : Obstacle I S :=
  fun a Y K => ∃ h : D.Tuple η V a Y, ∃ α J, Certificate D η Y α K J ∧
    ∀ s ∈ K, h.N s ≤ ((J s).card : ℝ)

/-- Obstruction at the arrival level with aligned floor contacts. -/
def Bad (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) : Obstacle I S :=
  fun a Y K => ∃ h : D.Tuple η V a Y, ∃ α J, Arrival D η Y α K J ∧
    (∀ s ∈ K, ∀ i, (∃ z ∈ Y s, z i = D.lo η s i) → ∀ t ∈ K, α i = D.lo η t i) ∧
    ∀ s ∈ K, h.N s ≤ ((J s).card : ℝ)

theorem Bad.nonempty (h : Bad D η V a Y K) : K.Nonempty := by
  obtain ⟨_,_,_,P,_⟩ := h
  exact P.ne

theorem Bad.common (h : Bad D η V a Y K) : ∀ s ∈ K, ∀ t ∈ K, Y s = Y t := by
  obtain ⟨_,_,_,P,_⟩ := h
  exact P.common

theorem high [Nonempty I] (land : Landscape D η c V)
    (_hb : 0 < b) (_hn : b ∉ heights V (D.lo η) G.high) (hw : D.Tuple η V b W)
    (box : ∀ s, ¬ G.Statewise s → W s = D.box η s)
    (_hi : ∀ s, ¬ G.Statewise s → hw.N s = 1) (K : Finset S) : ¬ Reg D η V b W K := by
  rintro ⟨_,_,_,P,_⟩
  exact P.top land.small.1 (fun s hs => box s (P.active s hs))

theorem ascent (R : Regular D η c V a b U W) (K : Finset S)
    (h : Reg D η V a U K) :
    ∃ B, D.Boundary η V (Reg D η V) (Bad D η V) b W B := by
  obtain ⟨_,α,J,P,count⟩ := h
  obtain ⟨β,Q⟩ := P.ascent R
  have num (s : S) (hs : s ∈ K) : R.upper.N s ≤ ((J s).card : ℝ) := by
    rw [← R.indices (P.active s hs)]
    exact count s hs
  refine ⟨K,?_⟩
  by_cases event : b ∈ heights V (D.lo η) G.high
  · rw [Data.Boundary,ite_eq_left event]
    refine ⟨R.upper,β,J,Q,?_,num⟩
    intro s hs i hi t ht
    have act := P.active s hs
    obtain ⟨z,hz,hzi⟩ := (R.land.generic.floor_iff R.land.potential.smooth R.lt
      R.gap ((R.lower s).2 act) ((R.upper s).2 act) (R.sub s) i).mpr hi
    have he : α i = D.lo η s i :=
      ((P.minima s hs).lower z (subset_closure hz) i).trans_eq hzi |>.antisymm (P.box hs i).1
    have lower := (Q.minima t ht).le (P.minima t ht) (R.sub t) i
    have mem := Q.inside t ht
    rw [Data.box_eq] at mem
    exact (lower.trans_eq (P.shared s hs i he t ht)).antisymm
      (((Q.minima t ht).bounds mem).1 i)
  rw [Data.Boundary,ite_eq_right event]
  have gap (r) (hr : r ∈ Set.Icc a b) : r ∉ heights V (D.lo η) G.high := by
    rcases hr.2.eq_or_lt with he | h
    · exact he.symm ▸ event
    exact R.gap _ ⟨hr.1,h⟩
  have hf (s) (hs : s ∈ K) := R.land.generic.minima_floor_iff R.land.potential.smooth
    R.lt gap ((R.lower s).2 (P.active s hs)) ((R.upper s).2 (P.active s hs))
      (R.sub s) (P.minima s hs) (Q.minima s hs)
  refine ⟨R.upper,β,J,Q.certificate ?_,num⟩
  intro s hs i hi t ht
  exact (hf t ht i).mp (P.shared s hs i ((hf s hs i).mpr hi) t ht)

theorem no_persistence (E : Event D η c V a U n) (h : E.Approach (Reg D η V)) :
    ¬ Persists D η V a U n := by
  rintro ⟨B,J,_,num,ev⟩
  obtain ⟨t,up,W,hw,sub,_,ind,good⟩ := (ev.and h).exists
  obtain ⟨α,P⟩ := up W hw sub
  exact good B ⟨hw,α,J,P,fun s hs => (ind s (P.active s hs)).symm.le.trans (num s hs)⟩
end

/-! A type-two arrival at the initial phase must be entirely pending.
If all its members were on single branches, their row counts would
dominate the upper indices and the arrival would persist above the event. -/
section
open Filter Topology Discounted Index Occupation Morse Finset

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s t : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u : S → I → ℝ}
variable {U W Y : S → Set (I → ℝ)} {H R K : Finset S} {w : I → ℝ} {n : S → ℝ}
variable {F : Phase D η c V a U n w H u W} {X : Finset S}
variable {L : F.Switch R} {M N : ∀ i, Finset (A s i)}
variable {α β : I → ℝ} {J : Menu A}

theorem start (E : Event D η c V a U n) (avoid : ¬ Persists D η V a U n)
    (F : Phase D η c V a U n w H u W) (one : ∀ s ∉ H, U s = closure (W s)) :
    E.Protected (Bad D η V a) H W := by
  intro Y h _ K ob
  obtain ⟨_,α,J,P,floors,count⟩ := ob
  rcases h.pending_dichotomy F one (P.region E.land) P.minima P.common floors with sub | dis
  · exact sub
  have eq (s : S) (hs : s ∈ K) : U s = closure (Y s) := by
    have hn := disjoint_left.mp dis hs
    rw [one s hn,h.fixed s hn]
  have through' (s : S) (hs : s ∈ K) :
      closure (Y s) ∈ parts (through (V s) (D.lo η s) (G.high s) a) := by
    rw [← eq _ hs]
    exact (E.upper _).2 (P.active s hs)
  have old (s : S) (hs : s ∈ K) : n s = h.tuple.N s := by
    have active := P.active s hs
    have hm := h.tuple.outputs E.land E.height h.tuple.pick_mem s
    rw [E.value _ (fun t => h.subset t (h.tuple.pick_mem t)) _ active,
      eq _ hs,Data.Tuple.N,allocation,hm.selected_closure ((h.tuple s).2 active)]
    rfl
  obtain ⟨B,M,ne,sub,num,up⟩ := P.persist E.land h.tuple through'
  exfalso
  apply avoid
  refine ⟨B,M,ne,?_,up.mono fun _ he _ ht hu => he _ ht (h.subset.trans hu)⟩
  intro t ht
  rw [num t ht,old _ (sub ht)]
  exact count t (sub ht)
end

/-! A tested product gives all the inputs to the pending lift. In a
binary block its whole row is the restriction of one top rectangle
to the corners with targets in the witnessing member set. -/
section
open Filter Topology Discounted Index Occupation Morse Finset

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s t : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u : S → I → ℝ}
variable {U W Y : S → Set (I → ℝ)} {H R K : Finset S} {w : I → ℝ} {n : S → ℝ}
variable {F : Phase D η c V a U n w H u W} {X : Finset S}
variable {L : F.Switch R} {M N : ∀ i, Finset (A s i)}
variable {α β : I → ℝ} {J : Menu A}
variable {x : Mix A s}

omit [∀ s i, Nonempty (A s i)] in
theorem Contact.internal_stays (R : Contact G D.m (ceiling α η) K s M)
    (hx : x ∈ rectangle M) {i : I} {d : A s i} (hd : d ∈ M i) :
    G.Stays K (Function.update x i (pointMass d)) := by
  apply R.stays
  intro j b hb
  by_cases hj : j = i
  · subst j
    rw [Function.update_self] at hb
    by_cases he : b = d
    · exact he.symm ▸ hd
    simp [pointMass,he] at hb
  rw [Function.update_of_ne hj] at hb
  exact hx _ _ hb

namespace Arrival
variable (P : Arrival D η Y α K J)
include P

theorem lift_inputs (F : Phase D η c V a U n w H u W)
    (h : Completion D η V a U H W Y) (hs : s ∈ K) (hM : M ∈ J s)
    (hx : Allowed G D.m (ceiling α η) s M x) (hw : w ∈ closure (Y s)) :
    G.Admits D.m α η K x ∧
    (∀ i d, ¬ G.Stays K (Function.update x i (pointMass d)) →
      ∃ v, (∀ t ∉ K, v t ∈ Y t) ∧ excess G K α v x i d ≤ 0) ∧
    ∀ j, w j = D.lo η s j → ∀ d, ¬ G.Stays K (Function.update x j (pointMass d)) →
      G.ordinary s D.m x j d < D.m s j := by
  have R := (P.layer F.land.small.1).contact s hs M hM
  have test := P.tests s hs M hM x hx
  have out := test.outside F.land.small.1 R.box
  refine ⟨⟨R.stays hx.1,R.scores hx.1 out⟩,?_,?_⟩
  · intro i d hn
    obtain ⟨v,hv,low⟩ := test i d (fun hd => hn (R.internal_stays hx.1 hd))
    refine ⟨v,?_,low.le⟩
    intro t ht
    by_cases solved : G.Statewise t
    · rw [(h.tuple t).1 solved,(hv t ht).1 solved]
      exact Set.mem_singleton _
    exact ((hv t ht).2 solved).1
  intro j hj d hn
  have he : α j = D.lo η s j :=
    ((P.minima s hs).lower w hw j |>.trans_eq hj).antisymm ((P.region F.land).box s hs j).1
  have hh := out j d (fun hd => hn (R.internal_stays hx.1 hd))
  unfold reference at hh
  rw [Law.sub,Law.const,← floor_iff.mpr he] at hh
  exact sub_neg.mp hh

theorem restriction (L : F.Switch R) (sub : K ⊆ R) (hs : s ∈ K) (hM : M ∈ J s)
    (hx : Allowed G D.m (ceiling α η) s M x) (top : x ∈ eqSet (G.ordinary s u)) :
    ∃ N ∈ L.J s, L.Restricted s N K M := by
  have T := (P.layer F.land.small.1).contact _ hs _ hM
  have kh := sub.trans L.block.sub
  have stay := (T.stays hx.1).mono kh
  obtain ⟨N,hN,hn⟩ := ((L.fam _ (sub hs)).2.2 x top).mp
    ((F.top_iff (kh hs) top).mpr stay)
  have A := (L.fam _ (sub hs)).1 _ hN
  have inc (i) : M i ⊆ N i := fun d hd =>
    (A.safe x hn i d).mpr ((T.internal_stays hx.1 hd).mono kh)
  refine ⟨N,hN,inc,?_⟩
  intro z
  constructor
  · intro hz
    have mem : ∀ i, z i ∈ N i := fun i => inc i (hz i)
    exact ⟨mem,P.stay hs hM hz (zero_lt_one.trans_eq (A.deterministic mem).2.symm)⟩
  rintro ⟨hz,ht⟩ i
  by_contra miss
  obtain ⟨y,hy⟩ := Classical.axiomOfChoice T.ne
  have var : 1 < (N i).card := one_lt_card.mpr
    ⟨z i,hz i,y i,inc i (hy i),fun e => miss (e.symm ▸ hy i)⟩
  have ctrl : Controls N i := fun j hj hj' => hj (A.unique j i hj' var)
  have eq := ctrl.corner (a := y) (fun j => inc j (hy j)) hz
  obtain ⟨t,hn',hp⟩ := P.exits _ hs _ hM y hy i (z i) miss
  rw [← eq] at hp
  exact hn' ((Law.mass_one_unique _ (A.deterministic hz).2 hp).symm ▸ ht)

end Arrival
end

/-! Each row of an arriving certificate is the full restriction of
its parent rectangle to the member set. Thus distinct rows provide
distinct offers, even if they land on the same state. -/
section
open Filter Topology Discounted Index Occupation Morse Finset

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s t : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u : S → I → ℝ}
variable {U W Y : S → Set (I → ℝ)} {H R K : Finset S} {w : I → ℝ} {n : S → ℝ}
variable {F : Phase D η c V a U n w H u W} {X : Finset S}
variable {L : F.Switch R} {M N : ∀ i, Finset (A s i)}
variable {α β : I → ℝ} {J : Menu A}

/-- Conditions for transporting the certificate to a larger region. -/
def Lifted (D : G.Data) (η : ℝ) (α : I → ℝ) (K : Finset S) (J : Menu A) (u : S → I → ℝ) :=
  ∀ s ∈ K, ∀ M ∈ J s, ∀ x, Allowed G D.m (ceiling α η) s M x →
    x ∈ eqSet (G.ordinary s u)

theorem Arrival.top_products (P : Arrival D η Y α K J) (F : Phase D η c V a U n w H u W)
    (h : Completion D η V a U H W Y) (sub : K ⊆ H)
    (lifted : Lifted D η α K J u) :
    (∀ s ∈ K, ∃ x ∈ eqSet (G.ordinary s u), G.Stays H x) ∧ G.Communicates D.m w (3 * η) K := by
  obtain ⟨s,hs⟩ := P.ne
  have hw := h.pending_closure F (sub hs)
  have region := P.region F.land
  have hl := (P.minima s hs).lower w hw
  refine ⟨?_,(region.at_label hl (F.pending s (sub hs)).peak.1.2).comm⟩
  intro t ht
  obtain ⟨M,hM⟩ := P.rows t ht
  obtain ⟨x,hx⟩ := P.prepared t ht M hM
  have R := (P.layer F.land.small.1).contact t ht M hM
  exact ⟨x,lifted t ht M hM x hx,(R.stays hx.1).mono sub⟩

theorem Arrival.supply_at (P : Arrival D η Y α K J) (L : F.Switch R)
    (sub : K ⊆ R) (hs : s ∈ K) (lifted : Lifted D η α K J u) :
    ∃ B ⊆ L.J s, B.card = (J s).card ∧
      ∀ N ∈ B, ∃ M ∈ J s, L.Restricted s N K M := by
  classical
  have ex (M) (hM : M ∈ J s) : ∃ N ∈ L.J s, L.Restricted s N K M := by
    obtain ⟨x,hx⟩ := P.prepared s hs M hM
    exact P.restriction L sub hs hM hx (lifted _ hs _ hM x hx)
  choose! f hf hr using ex
  have eq (M) (hM : M ∈ J s) : M = L.restrict s (f M) K :=
    (hr M hM).unique ((P.layer F.land.small.1).contact s hs M hM).ne
  refine ⟨(J s).image f,image_subset_iff.mpr hf,card_image_of_injOn ?_,?_⟩
  · intro M hM N hN he
    rw [eq M hM,eq N hN,he]
  intro N hN
  obtain ⟨M,hM,rfl⟩ := mem_image.mp hN
  exact ⟨M,hM,hr _ hM⟩

theorem supplies_of_lifted (L : F.Switch R)
    (top : ∀ Y, Completion D η V a U H W Y → ∀ K ⊆ H,
      ∀ α J, Arrival D η Y α K J → Lifted D η α K J u) :
    L.Supplies L.pool (Bad D η V a) := by
  apply L.supplies
  intro X _ Y h _ K sub ob s hs
  obtain ⟨_,α,J,P,_,count⟩ := ob
  have ht := top Y (h.earlier L.block.sub) K (sub.trans L.block.sub) α J P
  obtain ⟨B,hB,num,ex⟩ := P.supply_at L sub hs ht
  refine ⟨B,hB,by rw [num]; exact count s hs,?_⟩
  intro N hN
  obtain ⟨M,hM,r⟩ := ex N hN
  exact ⟨M,α,r,fun t ht => P.common t ht s hs,P.minima s hs,
    P.prepared _ hs _ hM,P.tests _ hs _ hM⟩
end

/-! The type-two part of the global obstruction interface. These
theorems also apply to a pool shared with a second class of arrivals. -/
section
open Filter Topology Discounted Index Occupation Morse Finset

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s t : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u : S → I → ℝ}
variable {U W Y : S → Set (I → ℝ)} {H R K : Finset S} {w : I → ℝ} {n : S → ℝ}
variable {F : Phase D η c V a U n w H u W} {X : Finset S}
variable {L : F.Switch R} {M N : ∀ i, Finset (A s i)}
variable {α β : I → ℝ} {J : Menu A}

theorem Arrival.lifted (P : Arrival D η Y α K J)
    (F : Phase D η c V a U n w H u W) (h : Completion D η V a U H W Y)
    (sub : K ⊆ H) : Lifted D η α K J u := by
  intro s hs M hM x hx
  obtain ⟨adm,weak,strict⟩ := P.lift_inputs F h hs hM hx (h.pending_closure F (sub hs))
  exact F.lift h sub (P.region F.land) P.minima hs adm weak strict

theorem lift (E : Event D η c V a U n) (F : Phase D η c V a U n w H u W)
    (_ : E.Protected (Bad D η V a) H W) (Y : S → Set (I → ℝ))
    (h : Completion D η V a U H W Y) (_ : ∀ s, ¬ G.Statewise s → 0 < h.tuple.N s)
    (K : Finset S) (sub : K ⊆ H) (ob : Bad D η V a Y K) :
    (∀ s ∈ K, ∃ x ∈ eqSet (G.ordinary s u), G.Stays H x) ∧ G.Communicates D.m w (3 * η) K := by
  obtain ⟨_,_,_,P,_⟩ := ob
  exact P.top_products F h sub (P.lifted F h sub)

theorem supplies (L : F.Switch R) : L.Supplies L.pool (Bad D η V a) :=
  supplies_of_lifted L (fun _ h _ sub _ _ P => P.lifted F h sub)

theorem arrivals (E : Event D η c V a U n) (avoid : ¬ Persists D η V a U n) :
    E.Arrivals (Bad D η V a) where
  start := fun F one => start E avoid F one
  nonempty := fun h => h.nonempty
  common := fun h => h.common
  lift := fun F => lift E F
  rows := by
    intro w H u W R F _ L
    have cert : L.pool.Certified := fun _ _ _ _ hM => L.pool_mem hM
    exact ⟨L.pool,supplies L,cert.pairing avoid⟩
end

end MathEconLib.GameTheory.Stochastic.Game.Guardian
end
