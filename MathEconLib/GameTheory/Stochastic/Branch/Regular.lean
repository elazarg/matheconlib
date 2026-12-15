/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Allocation.Completion
public import MathEconLib.ForMathlib.Analysis.Morse.Floors

/-!
# Branch Regular

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

/-! A regular interval is closed at the lower end for the height
exclusion. The upper endpoint may be a critical height. All tuples,
including that final tuple, are taken in the strict sublevels. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Filter Set Topology Discounted Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s t : S} {C : Finset S} {η c a b r q : ℝ} {D : G.Data}
    {x α β : I → ℝ} {V : S → (I → ℝ) → ℝ} {U W : S → Set (I → ℝ)}

/-- Continuation of payoff regions across a regular interval of heights. -/
structure Regular (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ) (a b : ℝ)
    (U W : S → Set (I → ℝ)) : Prop where
  land : Landscape D η c V
  pos : 0 < a
  lt : a < b
  gap : ∀ t ∈ Ico a b, t ∉ heights V (D.lo η) G.high
  lower : D.Tuple η V a U
  upper : D.Tuple η V b W
  sub : U ≤ W

namespace Regular
variable (R : Regular D η c V a b U W)

/-- Selected component at the indicated height and state. -/
def levels (r : ℝ) (s : S) : Set (I → ℝ) :=
  if G.Statewise s then {D.v s} else
    connectedComponentIn (below (V s) (D.lo η s) (G.high s) r) (R.lower.pick s)

include R

theorem mem (hs : ¬ G.Statewise s) (h : a ≤ r) :
    R.lower.pick s ∈ below (V s) (D.lo η s) (G.high s) r :=
  below_mono h (part_subset ((R.lower s).2 hs) (R.lower.pick_mem s))

theorem tuple (h : a ≤ r) : D.Tuple η V r (R.levels r) := by
  intro s
  refine ⟨fun hs => by simp [levels,hs],fun hs => ?_⟩
  simpa only [levels,hs,↓reduceIte] using
    (show connectedComponentIn _ (R.lower.pick s) ∈ parts _ from ⟨_,R.mem hs h,rfl⟩)

theorem pick_mem (s : S) (h : a ≤ r) : R.lower.pick s ∈ R.levels r s := by
  by_cases hs : G.Statewise s
  · rw [(R.tuple h s).1 hs,← (R.lower s).1 hs]
    exact R.lower.pick_mem s
  simpa only [levels,hs,↓reduceIte] using mem_connectedComponentIn (R.mem hs h)

theorem left : R.levels a = U := by
  funext s
  by_cases hs : G.Statewise s
  · exact ((R.tuple le_rfl s).1 hs).trans ((R.lower s).1 hs).symm
  exact part_eq_of_meet ((R.tuple le_rfl s).2 hs) ((R.lower s).2 hs)
    (R.pick_mem s le_rfl) (R.lower.pick_mem s)

theorem right : R.levels b = W := by
  funext s
  by_cases hs : G.Statewise s
  · exact ((R.tuple R.lt.le s).1 hs).trans ((R.upper s).1 hs).symm
  exact part_eq_of_meet ((R.tuple R.lt.le s).2 hs) ((R.upper s).2 hs)
    (R.pick_mem s R.lt.le) (R.sub s (R.lower.pick_mem s))

theorem mono (_hr : a ≤ r) (hrq : r ≤ q) : R.levels r ≤ R.levels q := by
  intro s
  unfold levels
  split
  · exact le_rfl
  exact connectedComponentIn_mono _ (below_mono hrq)

theorem segment (hr : a ≤ r) (hq : q ≤ b) (h : r < q) :
    Regular D η c V r q (R.levels r) (R.levels q) :=
  ⟨R.land,R.pos.trans_le hr,h,fun _ hu => R.gap _ ⟨hr.trans hu.1,hu.2.trans_le hq⟩,
    R.tuple hr,R.tuple (hr.trans h.le),R.mono hr h.le⟩

theorem indices [∀ s i, Nonempty (A s i)] (hs : ¬ G.Statewise s) :
    R.lower.N s = R.upper.N s := by
  obtain ⟨Y,hY,hsub,heq⟩ := R.upper.regular R.land R.pos R.lt R.gap
  have he : Y = U := by
    funext t
    by_cases ht : G.Statewise t
    · exact ((hY t).1 ht).trans ((R.lower t).1 ht).symm
    exact (R.land.generic.regular_continuation R.land.potential.smooth R.lt R.gap
      ((R.upper t).2 ht)).unique ⟨(hY t).2 ht,hsub t⟩ ⟨(R.lower t).2 ht,R.sub t⟩
  subst Y
  exact (heq s hs).symm

theorem closure_part (hr : r ∈ Ico a b) (hs : ¬ G.Statewise s) :
    closure (R.levels r s) ∈ parts (through (V s) (D.lo η s) (G.high s) r) := by
  have hx := (R.tuple hr.1 s).2 hs
  have hh : below (V s) (D.lo η s) (G.high s) r ⊆ through (V s) (D.lo η s) (G.high s) r :=
    fun z hz => ⟨hz.1,(show V s z < r from hz.2).le⟩
  obtain ⟨L,⟨hl,hs'⟩,_⟩ := part_above hh hx
  obtain ⟨x,hx'⟩ := part_nonempty hx
  have he := R.land.generic.whole_closure R.land.potential.smooth hx hl
    (subset_closure hx') (hs' hx') (fun _ _ hp => R.gap r hr (peak_height hp))
  exact he ▸ hl

end Regular
end MathEconLib.GameTheory.Stochastic.Game
end

/-! Regularity of a whole family of tuples. Strict components increase
to the upper endpoint, where a new floor can be touched in the closure. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Regular
open Filter Set Topology Discounted Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s t : S} {C : Finset S} {η c a b r q : ℝ} {D : G.Data}
    {α β : I → ℝ} {V : S → (I → ℝ) → ℝ} {U W : S → Set (I → ℝ)}
variable (R : Regular D η c V a b U W)

/-- The regions share the indicated coordinate minima. -/
def Common (C : Finset S) (r : ℝ) (α : I → ℝ) : Prop :=
  ∀ s ∈ C, Minima (R.levels r s) α ∧ ∀ t ∈ C, R.levels r s = R.levels r t

/-- Conditions on the lower faces touched by the selected regions. -/
def Floors (D : G.Data) (η : ℝ) (C : Finset S) (α : I → ℝ) : Prop :=
  ∀ s ∈ C, ∀ i, α i = D.lo η s i → ∀ t ∈ C, α i = D.lo η t i

/-- Coordinate minima of the region when they exist, zero otherwise. -/
def coord (s : S) (r : ℝ) : I → ℝ :=
  if h : ∃ α, Minima (R.levels r s) α then h.choose else 0

include R

theorem minima (hs : ¬ G.Statewise s) (hr : a ≤ r) :
    Minima (R.levels r s) (R.coord s r) := by
  have h := part_minima ((R.tuple hr s).2 hs)
  rw [coord,dite_eq_left h]
  exact h.choose_spec

theorem coord_eq (hs : ¬ G.Statewise s) (hr : a ≤ r) (hm : Minima (R.levels r s) α) :
    R.coord s r = α := (R.minima hs hr).unique hm

theorem coord_mono (hs : ¬ G.Statewise s) (hr : a ≤ r) (hq : r ≤ q) :
    R.coord s q ≤ R.coord s r :=
  (R.minima hs (hr.trans hq)).le (R.minima hs hr) (R.mono hr hq s)

theorem approach_left (hs : ¬ G.Statewise s) (hr : a < r) :
    Approaches (fun q => R.levels q s) (𝓝[<] r) (R.levels r s) := by
  refine approaches_below (R.land.potential.smooth s).continuous ((R.tuple hr.le s).2 hs)
    tendsto_id (R.pick_mem s hr.le) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr)] with q hq
  exact ⟨(R.tuple (le_of_lt hq) s).2 hs,R.pick_mem s (le_of_lt hq)⟩

theorem approach_right (hs : ¬ G.Statewise s) (hr : r ∈ Ico a b) :
    Approaches (fun q => R.levels q s) (𝓝[>] r) (R.levels r s) := by
  have h : Approaches (fun q => R.levels q s) (𝓝[>] r) (closure (R.levels r s)) := by
    refine approaches_above (R.land.potential.smooth s).continuous (R.closure_part hr hs)
      (R.land.generic.finite_through R.land.potential.smooth s r) tendsto_id ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    have h₁ := hr.1.trans (le_of_lt hq)
    exact ⟨(R.tuple h₁ s).2 hs,_,subset_closure (R.pick_mem s hr.1),R.pick_mem s h₁⟩
  exact ⟨fun T ho hu => h.outer T ho (by rwa [closure_closure]),
    fun y hy => h.inner y (subset_closure hy)⟩

theorem tendsto_minima_left (hs : ¬ G.Statewise s) (hr : a < r)
    (hm : Minima (R.levels r s) α) : Tendsto (R.coord s) (𝓝[<] r) (𝓝 α) := by
  apply (R.approach_left hs hr).minima hm
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr)] with q hq
  exact R.minima hs (le_of_lt hq)

theorem tendsto_minima_right (hs : ¬ G.Statewise s) (hr : r ∈ Ico a b)
    (hm : Minima (R.levels r s) α) : Tendsto (R.coord s) (𝓝[>] r) (𝓝 α) := by
  apply (R.approach_right hs hr).minima hm
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact R.minima hs (hr.1.trans (le_of_lt hq))

theorem floor_eq (hs : ¬ G.Statewise s) (hr : r ∈ Ico a b)
    (hm : Minima (R.levels a s) α) (hn : Minima (R.levels r s) β) (i : I) :
    α i = D.lo η s i ↔ β i = D.lo η s i := by
  rcases hr.1.eq_or_lt with he | h
  · subst r
    rw [hm.unique hn]
  exact R.land.generic.minima_floor_iff R.land.potential.smooth h
    (fun q hq => R.gap q ⟨hq.1,hq.2.trans_lt hr.2⟩)
    ((R.tuple le_rfl s).2 hs) ((R.tuple h.le s).2 hs) (R.mono le_rfl h.le s) hm hn i

theorem uniform_floors (hs : ∀ s ∈ C, ¬ G.Statewise s) (hr : r ∈ Ico a b)
    (hm : R.Common C a α) (hf : Floors D η C α) (hn : R.Common C r β) :
    Floors D η C β := by
  intro s hsc i he t htc
  have hs' := (R.floor_eq (hs s hsc) hr (hm s hsc).1 (hn s hsc).1 i).mpr he
  exact (R.floor_eq (hs t htc) hr (hm t htc).1 (hn t htc).1 i).mp (hf s hsc i hs' t htc)

theorem strict_top (hs : ¬ G.Statewise s) (hm : Minima (U s) α) (hn : Minima (W s) β)
    {i : I} (hi : D.lo η s i < α i) : ∀ z ∈ W s, β i < z i := by
  by_cases hh : β i = D.lo η s i
  · intro z hz
    refine hh.trans_lt (lt_of_le_of_ne ((part_subset ((R.upper s).2 hs) hz).1.1 i) ?_)
    intro eq
    obtain ⟨y,hy,hy'⟩ := (R.land.generic.floor_iff R.land.potential.smooth R.lt R.gap
      ((R.lower s).2 hs) ((R.upper s).2 hs) (R.sub s) i).mpr ⟨z,hz,eq.symm⟩
    exact hi.not_ge ((hm.lower y (subset_closure hy) i).trans_eq hy')
  exact hn.strict (R.land.potential.smooth s).continuous ((R.upper s).2 hs)
    (lt_of_le_of_ne ((hn.bounds ((part_subset ((R.upper s).2 hs)).trans inter_subset_left)).1 i)
      (Ne.symm hh))

theorem common_next (hr : r ∈ Ico a b) (hm : R.Common C r α)
    (hf : Floors D η C α) (hreg : Region D η c V C α) (hs : s ∈ C) :
    ∀ᶠ q in 𝓝[>] r, R.Common C q (R.coord s q) := by
  let L := closure (R.levels r s)
  have hl : ∀ t ∈ C, L ∈ parts (through (V t) (D.lo η t) (G.high t) r) := by
    intro t ht
    unfold L
    rw [(hm s hs).2 t ht]
    exact R.closure_part hr (hreg.unsolved t ht)
  have he := hreg.upper_common hl (hm s hs).1.closure_eq hf
  filter_upwards [self_mem_nhdsWithin,he] with q hq hq'
  have ha := hr.1.trans (le_of_lt hq)
  have hx (t : S) (ht : t ∈ C) : (L ∩ R.levels q t).Nonempty := by
    unfold L
    rw [(hm s hs).2 t ht]
    exact ⟨_,subset_closure (R.pick_mem t hr.1),R.pick_mem t ha⟩
  have eq (t : S) (ht : t ∈ C) : R.levels q t = R.levels q s :=
    hq' t ht s hs _ ((R.tuple ha t).2 (hreg.unsolved t ht))
      _ ((R.tuple ha s).2 (hreg.unsolved s hs)) (hx t ht) (hx s hs)
  intro t ht
  exact ⟨(eq t ht).symm ▸ R.minima (hreg.unsolved s hs) ha,
    fun v hv => (eq t ht).trans (eq v hv).symm⟩

/-- At the terminal height the strict components are increasing unions
of the earlier ones. This includes the case of a merger. -/
theorem common_limit (hs : ∀ s ∈ C, ¬ G.Statewise s) (hr : a < r)
    (h : ∀ᶠ q in 𝓝[<] r, ∃ β, R.Common C q β) (ht : t ∈ C) :
    R.Common C r (R.coord t r) := by
  have sub (j : S) (hj : j ∈ C) (k : S) (hk : k ∈ C) : R.levels r j ⊆ R.levels r k := by
    intro y hy
    obtain ⟨q,hq,⟨β,hβ⟩,hy'⟩ := ((show ∀ᶠ q in 𝓝[<] r, q ∈ Ioo a r from
      Ioo_mem_nhdsLT hr).and (h.and ((R.approach_left (hs j hj) hr).inner y hy))).exists
    rw [(hβ j hj).2 k hk] at hy'
    exact R.mono hq.1.le hq.2.le k hy'
  have eq (j : S) (hj : j ∈ C) : R.levels r j = R.levels r t :=
    Set.Subset.antisymm (sub _ hj _ ht) (sub _ ht _ hj)
  intro j hj
  exact ⟨(eq j hj).symm ▸ R.minima (hs t ht) hr.le,
    fun k hk => (eq j hj).trans (eq k hk).symm⟩

end MathEconLib.GameTheory.Stochastic.Game.Regular
end

/-! A communicating family with one common strict component cannot
straddle the original pending set. The finite closed components separate
a neighborhood of their common critical label. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Completion
open Filter Topology Morse

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s t : S} {K H : Finset S} {η c a : ℝ} {D : G.Data}
    {w α : I → ℝ} {u : S → I → ℝ} {V : S → (I → ℝ) → ℝ}
    {U W Y : S → Set (I → ℝ)} {n : S → ℝ}
variable (h : Completion D η V a U H W Y) (F : Phase D η c V a U n w H u W)
include h F

theorem pending_closure (hs : s ∈ H) : w ∈ closure (Y s) :=
  (F.pending s hs).approach ((h.tuple s).2 (F.unsolved s hs))
    (closure_minimal (h.subset s) (part_closed ((F.event.upper s).2 (F.unsolved s hs))
      (through_closed (F.land.potential.smooth s).continuous _ _ _)))

/-- A new floor cannot be reached for the first time on one side of a
pending merger, even when the member that attains the floor is a
different state. -/
theorem pending_floors (reg : Region D η c V K α) (hm : ∀ s ∈ K, Minima (Y s) α)
    (floors : ∀ s ∈ K, ∀ i, (∃ z ∈ Y s, z i = D.lo η s i) →
      ∀ t ∈ K, α i = D.lo η t i) (hs : s ∈ K) (hp : s ∈ H) :
    Regular.Floors D η K α := by
  intro t ht i he
  have hc := (h.tuple t).2 (reg.unsolved t ht)
  obtain ⟨x,hx,hxi⟩ := (hm t ht).attain i
  have hbox : Y t ⊆ D.box η t := by
    rw [Data.box_eq]
    exact (part_subset hc).trans Set.inter_subset_left
  have agree := reg.agree_on_closure ht hs (hm t ht) hbox hx
  have hhi : D.lo η t i < G.high s i := D.nondegenerate F.land.small.1.le t i
  exact floors t ht i (F.land.generic.floor_shared_peak (F.land.potential.smooth t)
    (F.pending s hp).peak hc hx (hxi.trans he) hhi agree)

theorem pending_dichotomy (one : ∀ s ∉ H, U s = closure (W s))
    (reg : Region D η c V K α) (hm : ∀ s ∈ K, Minima (Y s) α)
    (same : ∀ s ∈ K, ∀ t ∈ K, Y s = Y t)
    (floors : ∀ s ∈ K, ∀ i, (∃ z ∈ Y s, z i = D.lo η s i) →
      ∀ t ∈ K, α i = D.lo η t i) :
    K ⊆ H ∨ Disjoint K H := by
  by_cases hd : Disjoint K H
  · exact .inr hd
  obtain ⟨s,hs,hp⟩ := Finset.not_disjoint_iff.mp hd
  have hf := h.pending_floors F reg hm floors hs hp
  have hw := h.pending_closure F hp
  have fork := F.pending s hp
  have part := (h.tuple s).2 (reg.unsolved s hs)
  left
  intro t ht
  by_contra hn
  have eq := same s hs t ht
  have he : U t = closure (Y s) := by rw [one t hn,← h.fixed t hn,eq]
  have hw' : w ∈ U t := he.symm ▸ hw
  have hu := (F.event.upper t).2 (reg.unsolved t ht)
  have hc := F.land.potential.smooth
  have hsep := part_complement_closed hu (through_closed (hc t).continuous _ _ _)
    (F.land.generic.finite_through hc t a)
  have near := reg.shared_near hs ht ((hm s hs).lower w hw) fork.peak.1.2
    (fun i hi => hf t ht i hi s hs)
  have loc : ∀ᶠ z in 𝓝 w, z ∈ below (V s) (D.lo η s) (G.high s) a → z ∈ Y s := by
    filter_upwards [near,hsep.isOpen_compl.mem_nhds (show w ∈ _ from fun h' => h'.2 hw')]
      with z hz hz' hbelow
    have low : V t z < a := hz.1.symm.trans_lt hbelow.2
    have mem : z ∈ U t := by_contra fun hno => hz' ⟨⟨hz.2 hbelow.1,low.le⟩,hno⟩
    exact part_mem_of_closure part hbelow (he ▸ mem)
  rcases fork.shape with hb | ⟨X,Z,hX,hZ,hne,_,hx,hz⟩
  · obtain ⟨z,hz⟩ := part_nonempty part
    have heq : z = w := Set.mem_singleton_iff.mp (hb ▸ h.subset s hz)
    exact (show V s z < a from (part_subset part hz).2).ne
      ((congrArg (V s) heq).trans fork.peak.2.1)
  obtain ⟨x,hx',hxX⟩ := mem_closure_iff_nhds.mp hx _ loc
  obtain ⟨z,hz',hzZ⟩ := mem_closure_iff_nhds.mp hz _ loc
  exact hne ((part_eq_of_meet hX part hxX (hx' (part_subset hX hxX))).trans
    (part_eq_of_meet part hZ (hz' (part_subset hZ hzZ)) hzZ))

end MathEconLib.GameTheory.Stochastic.Game.Completion
end

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Regular
open Filter Set Topology Discounted Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s t : S} {C : Finset S} {η c a b r q : ℝ} {D : G.Data}
    {α β : I → ℝ} {V : S → (I → ℝ) → ℝ} {U W : S → Set (I → ℝ)}
variable (R : Regular D η c V a b U W)

/-! Right-continuation on a regular interval, up to and including
the open sublevel at the terminal height. The limiting certificate
may differ from those used at the preceding regular levels. -/
section
/-- A one-sided form of continuous induction. The least possible failure
would be reached from below and then passed by a short right step. -/
theorem continue_right {P : ℝ → Prop}
    (progress : ∀ r ∈ Ico a b, (∀ t ∈ Ico a r, P t) → P r ∧ ∀ᶠ t in 𝓝[>] r, P t) :
    ∀ r ∈ Ico a b, P r := by
  intro r hr
  by_contra hn
  let Y := {t ∈ Ico a b | ¬ P t}
  have hy : r ∈ Y := ⟨hr,hn⟩
  have hb : a ∈ lowerBounds Y := fun t ht => ht.1.1
  let m := sInf Y
  have hm := isGLB_csInf (show Y.Nonempty from ⟨r,hy⟩) ⟨a,hb⟩
  have h₀ : a ≤ m := hm.2 hb
  have h₁ : m < b := (hm.1 hy).trans_lt hr.2
  have h₂ : ∀ t ∈ Ico a m, P t := by
    intro t ht
    by_contra ht'
    exact ht.2.not_ge (hm.1 (show t ∈ Y from ⟨⟨ht.1,ht.2.trans h₁⟩,ht'⟩))
  obtain ⟨hp,he⟩ := progress m ⟨h₀,h₁⟩ h₂
  obtain ⟨v,hv,hv'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  refine (show m < v from hv).not_ge (hm.2 ?_)
  intro t ht
  have ht' : m < t := lt_of_le_of_ne (hm.1 ht) (by rintro rfl; exact ht.2 hp)
  exact le_of_not_gt (fun hl => ht.2 (hv' ⟨ht',hl⟩))

variable {Q T : ℝ → (I → ℝ) → Prop}

theorem ascent (hne : C.Nonempty) (hs : ∀ s ∈ C, ¬ G.Statewise s)
    (hi : R.Common C a α) (hf : Floors D η C α) (hQ : Q a α)
    (step : ∀ r ∈ Ico a b, ∀ β, R.Common C r β → Q r β →
      Region D η c V C β ∧ ∀ᶠ t in 𝓝[>] r, ∀ γ, R.Common C t γ → Q t γ)
    (limit : ∀ r ∈ Ioc a b, ∀ β, R.Common C r β →
      (∀ t ∈ Ico a r, ∃ γ, R.Common C t γ ∧ Q t γ) →
      (r < b → Q r β) ∧ (r = b → T r β)) :
    (∀ r ∈ Ico a b, ∃ β, R.Common C r β ∧ Q r β) ∧
      ∃ β, R.Common C b β ∧ T b β := by
  obtain ⟨s,hsc⟩ := hne
  let P (r : ℝ) := ∃ β, R.Common C r β ∧ Q r β
  have hlim (r : ℝ) (hr : a < r) (hp : ∀ t ∈ Ico a r, P t) :
      R.Common C r (R.coord s r) := by
    refine R.common_limit hs hr ?_ hsc
    filter_upwards [Ioo_mem_nhdsLT hr] with t ht
    obtain ⟨γ,hγ,_⟩ := hp t ⟨ht.1.le,ht.2⟩
    exact ⟨γ,hγ⟩
  have main : ∀ r ∈ Ico a b, P r := by
    apply continue_right
    intro r hr hp
    have here : P r := by
      rcases hr.1.eq_or_lt with he | h
      · subst r
        exact ⟨α,hi,hQ⟩
      have hm := hlim r h hp
      exact ⟨_,hm,(limit r ⟨h,hr.2.le⟩ _ hm hp).1 hr.2⟩
    refine ⟨here,?_⟩
    obtain ⟨β,hm,hq⟩ := here
    obtain ⟨reg,next⟩ := step r hr β hm hq
    have h' := R.uniform_floors hs hr hi hf hm
    filter_upwards [R.common_next hr hm h' reg hsc,next] with t ht ht'
    exact ⟨_,ht,ht' _ ht⟩
  have hb := hlim b R.lt main
  exact ⟨main,_,hb,(limit b ⟨R.lt,le_rfl⟩ _ hb main).2 rfl⟩
end

/-! A continuation may have to replace its history and pass to a smaller
member set. Strict contraction bounds the number of such restarts, including
multiple contractions at a single level. -/
section
theorem uniform_floors_from (hs : ∀ s ∈ C, ¬ G.Statewise s)
    (hq : a ≤ q) (hr : r ∈ Ico q b)
    (hm : R.Common C q α) (hf : Floors D η C α) (hn : R.Common C r β) :
    Floors D η C β := by
  rcases hr.1.eq_or_lt with he | h
  · subst r
    intro s hsc
    rw [← (hm s hsc).1.unique (hn s hsc).1]
    exact hf s hsc
  have he (s : S) (hsc : s ∈ C) (i : I) : α i = D.lo η s i ↔ β i = D.lo η s i :=
    R.land.generic.minima_floor_iff R.land.potential.smooth h
      (fun t ht => R.gap t ⟨hq.trans ht.1,ht.2.trans_lt hr.2⟩)
      ((R.tuple hq s).2 (hs s hsc)) ((R.tuple (hq.trans h.le) s).2 (hs s hsc))
      (R.mono hq h.le s) (hm s hsc).1 (hn s hsc).1 i
  exact fun s hsc i hi t htc =>
    (he t htc i).mp (hf s hsc i ((he s hsc i).mpr hi) t htc)

variable {H : Type*} {Q : H → Finset S → ℝ → (I → ℝ) → Prop}
    {T : H → Finset S → (I → ℝ) → Prop}

/-- At a level with an incoming history, either continue with that history
on the same members, or replace it at this level by one on fewer states. -/
def Progress (Q : H → Finset S → ℝ → (I → ℝ) → Prop)
    (h : H) (K : Finset S) (r : ℝ) (α : I → ℝ) : Prop :=
  (Region D η c V K α ∧ ∀ᶠ t in 𝓝[>] r, ∀ β, R.Common K t β → Q h K t β) ∨
    ∃ L ⊂ K, L.Nonempty ∧ ∃ h', Q h' L r α

/-- Weak communication is needed only at the limiting level. A strict
subgraph may cause a contraction at that very level in the next step. -/
theorem ascent_with_cuts
    (hne : C.Nonempty) (hs : ∀ s ∈ C, ¬ G.Statewise s)
    (hi : R.Common C a α) (hf : Floors D η C α) {h₀ : H} (hQ : Q h₀ C a α)
    (step : ∀ K ⊆ C, K.Nonempty → ∀ r ∈ Ico a b, ∀ h β,
      R.Common K r β → Floors D η K β → Q h K r β → R.Progress Q h K r β)
    (limit : ∀ K ⊆ C, K.Nonempty → ∀ q ∈ Ico a b, ∀ r ∈ Ioc q b, ∀ h β,
      R.Common K r β → (∀ t ∈ Ico q r, ∃ γ, R.Common K t γ ∧ Q h K t γ) →
      (r < b → Q h K r β) ∧ (r = b → T h K β)) :
    ∃ K ⊆ C, K.Nonempty ∧ ∃ h β, R.Common K b β ∧ T h K β := by
  by_contra hno
  suffices ∀ n : ℕ, ∀ K ⊆ C, K.card ≤ n → K.Nonempty → ∀ q ∈ Ico a b, ∀ h β,
      R.Common K q β → Floors D η K β → Q h K q β → False from
    this C.card C Finset.Subset.rfl le_rfl hne a ⟨le_rfl,R.lt⟩ h₀ α hi hf hQ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K hK hk he q hq h β hm hfloor hstart
    obtain ⟨s,hsc⟩ := he
    have hu : ∀ s ∈ K, ¬ G.Statewise s := fun s hs' => hs s (hK hs')
    let P (r : ℝ) := ∃ γ, R.Common K r γ ∧ Q h K r γ
    have hlim (r : ℝ) (hr : q < r) (hp : ∀ t ∈ Ico q r, P t) :
        R.Common K r (R.coord s r) := by
      refine R.common_limit hu (hq.1.trans_lt hr) ?_ hsc
      filter_upwards [Ioo_mem_nhdsLT hr] with t ht
      obtain ⟨γ,hγ,_⟩ := hp t ⟨ht.1.le,ht.2⟩
      exact ⟨γ,hγ⟩
    have main : ∀ r ∈ Ico q b, P r := by
      apply continue_right
      intro r hr hp
      have here : P r := by
        rcases hr.1.eq_or_lt with heq | hlt
        · subst r
          exact ⟨β,hm,hstart⟩
        have hmem := hlim r hlt hp
        exact ⟨_,hmem,(limit K hK ⟨s,hsc⟩ q hq r ⟨hlt,hr.2.le⟩ h _ hmem hp).1 hr.2⟩
      refine ⟨here,?_⟩
      obtain ⟨γ,hγ,hq'⟩ := here
      have ff := R.uniform_floors_from hu hq.1 hr hm hfloor hγ
      have hra : r ∈ Ico a b := ⟨hq.1.trans hr.1,hr.2⟩
      rcases step K hK ⟨s,hsc⟩ r hra h γ hγ ff hq' with
        ⟨reg,next⟩ | ⟨L,hL,hne',h',hQ'⟩
      · filter_upwards [R.common_next hra hγ ff reg hsc,next] with t ht ht'
        exact ⟨_,ht,ht' _ ht⟩
      have sub : L ⊆ C := hL.1.trans hK
      have hsm := (Finset.card_lt_card hL).trans_le hk
      have hc : R.Common L r γ := fun t ht =>
        ⟨(hγ t (hL.1 ht)).1,fun v hv => (hγ t (hL.1 ht)).2 v (hL.1 hv)⟩
      have hf' : Floors D η L γ := fun t ht i hti v hv =>
        ff t (hL.1 ht) i hti v (hL.1 hv)
      exact (ih L.card hsm L sub le_rfl hne' r hra h' γ hc hf' hQ').elim
    have hb := hlim b hq.2 main
    exact hno ⟨K,hK,⟨s,hsc⟩,h,_,hb,
      (limit K hK ⟨s,hsc⟩ q hq b ⟨hq.2,le_rfl⟩ h _ hb main).2 rfl⟩
end

end MathEconLib.GameTheory.Stochastic.Game.Regular
end
