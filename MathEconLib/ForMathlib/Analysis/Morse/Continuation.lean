/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.Morse.Levels

/-!
# Morse Continuation

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

noncomputable section
namespace MathEconLib.Morse
open Filter Set Topology
open scoped ContDiff
variable {I S : Type} [Fintype I] [DecidableEq I]
local notation "E" => I → ℝ
variable {V : (I → ℝ) → ℝ} {lo hi x y d : I → ℝ} {a b : ℝ} {C D T L : Set (I → ℝ)}
variable {W : S → (I → ℝ) → ℝ} {l u : S → I → ℝ} {s : S}

omit [Fintype I] [DecidableEq I] in
theorem below_mono (h : a ≤ b) : below V lo hi a ⊆ below V lo hi b :=
  fun _ hx => ⟨hx.1, lt_of_lt_of_le hx.2 h⟩

omit [Fintype I] [DecidableEq I] in
theorem through_below (h : a < b) : through V lo hi a ⊆ below V lo hi b :=
  fun _ hx => ⟨hx.1, lt_of_le_of_lt hx.2 h⟩

omit [Fintype I] [DecidableEq I] in
theorem through_mono (h : a ≤ b) : through V lo hi a ⊆ through V lo hi b :=
  fun _ hx => ⟨hx.1, le_trans hx.2 h⟩

omit [Fintype I] [DecidableEq I] in
theorem part_grow {T U : Set (E)} (h : T ⊆ U) (hc : C ∈ parts T) (hd : D ∈ parts U)
    (hx : x ∈ C) (hy : x ∈ D) : C ⊆ D := by
  rw [part_eq hc hx, part_eq hd hy]
  exact connectedComponentIn_mono x h

omit [Fintype I] [DecidableEq I] in
theorem part_closed (hc : C ∈ parts T) (ht : IsClosed T) : IsClosed C :=
  isClosed_of_closure_subset (fun _ hx =>
    part_mem_of_closure hc (closure_minimal (part_subset hc) ht hx) hx)

omit [Fintype I] [DecidableEq I] in
theorem part_complement_closed (hc : C ∈ parts T) (ht : IsClosed T)
    (hf : (parts T).Finite) : IsClosed (T \ C) := by
  have he : T \ C = ⋃ D ∈ {D ∈ parts T | D ≠ C}, D := by
    ext z
    constructor
    · rintro ⟨hz,hz'⟩
      exact mem_iUnion₂.mpr ⟨connectedComponentIn T z, ⟨⟨z,hz,rfl⟩,
        fun h => hz' (h ▸ mem_connectedComponentIn hz)⟩, mem_connectedComponentIn hz⟩
    · intro hz
      obtain ⟨D, ⟨hd,hne⟩, hz'⟩ := mem_iUnion₂.mp hz
      exact ⟨part_subset hd hz', fun h => hne (part_eq_of_meet hd hc hz' h)⟩
  rw [he]
  exact (hf.sep _).isClosed_biUnion (fun D h => part_closed h.1 ht)

omit [Fintype I] [DecidableEq I] in
theorem through_closed (hv : Continuous V) (lo hi : E) (a : ℝ) :
    IsClosed (through V lo hi a) := isClosed_Icc.inter (isClosed_le hv continuous_const)

omit [Fintype I] [DecidableEq I] in
theorem through_compact (hv : Continuous V) (lo hi : E) (a : ℝ) :
    IsCompact (through V lo hi a) :=
  isCompact_Icc.inter_right (isClosed_le hv continuous_const)

omit [Fintype I] [DecidableEq I] in
theorem eventually_through_subset (hv : Continuous V) (ho : IsOpen T)
    (hs : through V lo hi a ⊆ T) : ∀ᶠ b in 𝓝 a, through V lo hi b ⊆ T := by
  by_cases he : (Icc lo hi \ T).Nonempty
  · obtain ⟨z,hz,hm⟩ := (isCompact_Icc.diff ho).exists_isMinOn he hv.continuousOn
    have hz' : a < V z := lt_of_not_ge (fun h => hz.2 (hs ⟨hz.1,h⟩))
    filter_upwards [eventually_lt_nhds hz'] with b hb
    intro w hw
    by_contra hn
    exact hb.not_ge ((isMinOn_iff.mp hm w ⟨hw.1,hn⟩).trans hw.2)
  exact Eventually.of_forall fun _ _ hw => by_contra fun hn => he ⟨_,hw.1,hn⟩

omit [DecidableEq I] in
theorem upper_part_subset (hv : Continuous V) (hl : L ∈ parts (through V lo hi a))
    (hf : (parts (through V lo hi a)).Finite) (ho : IsOpen T) (hs : L ⊆ T) :
    ∀ᶠ b in 𝓝 a, ∀ D ∈ parts (below V lo hi b), (L ∩ D).Nonempty → closure D ⊆ T := by
  let R := through V lo hi a \ L
  have hL := part_closed hl (through_closed hv lo hi a)
  have hR : IsClosed R := part_complement_closed hl (through_closed hv lo hi a) hf
  obtain ⟨U,hu,hlu,hcl⟩ := normal_exists_closure_subset hL (ho.sdiff hR)
    (show L ⊆ T \ R from fun _ hx => ⟨hs hx, fun h => h.2 hx⟩)
  let W' := (closure U)ᶜ
  have hW : IsOpen W' := isClosed_closure.isOpen_compl
  have hsep : Disjoint U W' := disjoint_left.mpr fun _ h h' => h' (subset_closure h)
  have hcov : through V lo hi a ⊆ U ∪ W' := by
    intro z hz
    by_cases h : z ∈ L
    · exact .inl (hlu h)
    exact .inr (fun hc => (hcl hc).2 ⟨hz,h⟩)
  filter_upwards [eventually_through_subset hv (hu.union hW) hcov] with b hb
  intro D hd hD
  obtain ⟨z,hz,hz'⟩ := hD
  have hsub : D ⊆ U ∪ W' :=
    fun y hy => hb ⟨(part_subset hd hy).1, (show V y < b from (part_subset hd hy).2).le⟩
  have hh := (part_preconnected hd).subset_left_of_subset_union hu hW hsep hsub
    ⟨z, hz', hlu hz⟩
  exact (closure_mono hh).trans (hcl.trans sdiff_subset)

omit [DecidableEq I] in
/-- Any connection in an open strict level already occurs at a smaller
height. The two classes of points distinguished by a prior connection are
both relatively open, so a connected component cannot contain both. -/
theorem sooner (hv : Continuous V) (hc : C ∈ parts (below V lo hi b))
    (hx : x ∈ C) (hy : y ∈ C) :
    ∃ t < b, y ∈ connectedComponentIn (below V lo hi t) x := by
  let A := {z ∈ C | ∃ t < b, z ∈ connectedComponentIn (below V lo hi t) x}
  have local_eq (z : E) (hz : z ∈ C) :
      ∀ᶠ w in 𝓝[Icc lo hi] z, w ∈ C ∧ (w ∈ A ↔ z ∈ A) := by
    obtain ⟨t, hzt, htb⟩ := exists_between (show V z < b from (part_subset hc hz).2)
    have hzt' : z ∈ below V lo hi t := ⟨(part_subset hc hz).1,hzt⟩
    filter_upwards [part_nhds hv hc hz,
      part_nhds hv (show connectedComponentIn (below V lo hi t) z ∈ parts _ from
        ⟨z,hzt',rfl⟩) (mem_connectedComponentIn hzt')] with w hw hw'
    refine ⟨hw, ?_, ?_⟩
    · rintro ⟨_,r,hr,hwr⟩
      have h₁ := connectedComponentIn_mono x (below_mono (le_max_left r t)) hwr
      have h₂ := connectedComponentIn_mono z (below_mono (le_max_right r t)) hw'
      refine ⟨hz,max r t,max_lt hr htb,?_⟩
      rw [connectedComponentIn_eq h₁, ← connectedComponentIn_eq h₂]
      exact mem_connectedComponentIn (below_mono (le_max_right r t) hzt')
    · rintro ⟨_,r,hr,hzr⟩
      have h₁ := connectedComponentIn_mono x (below_mono (le_max_left r t)) hzr
      refine ⟨hw,max r t,max_lt hr htb,?_⟩
      rw [connectedComponentIn_eq h₁]
      exact connectedComponentIn_mono z (below_mono (le_max_right r t)) hw'
  have hxn : x ∈ A := by
    obtain ⟨t, hxt, htb⟩ := exists_between (show V x < b from (part_subset hc hx).2)
    exact ⟨hx,t,htb,mem_connectedComponentIn ⟨(part_subset hc hx).1,hxt⟩⟩
  suffices y ∈ A from this.2
  by_contra hn
  have hcov : C ⊆ closure A ∪ closure (C \ A) := by
    intro z hz
    by_cases h : z ∈ A
    · exact .inl (subset_closure h)
    exact .inr (subset_closure ⟨hz,h⟩)
  obtain ⟨z,hz,ha,hb⟩ := isPreconnected_closed_iff.mp (part_preconnected hc)
    _ _ isClosed_closure isClosed_closure hcov ⟨x,hx,subset_closure hxn⟩
      ⟨y,hy,subset_closure ⟨hy,hn⟩⟩
  obtain ⟨U,hu,hU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (local_eq z hz)
  obtain ⟨v,hv',hvA⟩ := mem_closure_iff_nhds.mp ha U hu
  obtain ⟨w,hw',hwC,hwA⟩ := mem_closure_iff_nhds.mp hb U hu
  have hzA := (hU ⟨hv',(part_subset hc hvA.1).1⟩).2.mp hvA
  exact hwA ((hU ⟨hw',(part_subset hc hwC).1⟩).2.mpr hzA)

private theorem first_connection (hg : Generic W l u) (hv : ∀ s, ContDiff ℝ ∞ (W s))
    (hab : a < b) (hgap : ∀ t ∈ Ioo a b, t ∉ heights W l u)
    (hd : D ∈ parts (below (W s) (l s) (u s) b))
    (hx : x ∈ D) (hy : y ∈ D)
    (hxa : x ∈ through (W s) (l s) (u s) a)
    (hya : y ∈ through (W s) (l s) (u s) a) :
    y ∈ connectedComponentIn (through (W s) (l s) (u s) a) x := by
  let A := {t : ℝ | a ≤ t ∧ y ∈ connectedComponentIn (below (W s) (l s) (u s) t) x}
  obtain ⟨t,ht,hty⟩ := sooner (hv s).continuous hd hx hy
  have hm : max a t ∈ A :=
    ⟨le_max_left _ _, connectedComponentIn_mono x (below_mono (le_max_right _ _)) hty⟩
  have he : A.Nonempty := ⟨_, hm⟩
  have hb : BddBelow A := ⟨a, fun _ h => h.1⟩
  let c := sInf A
  have hac : a ≤ c := le_csInf he (fun _ h => h.1)
  have hcb : c < b := (csInf_le hb hm).trans_lt (max_lt hab ht)
  let L := connectedComponentIn (through (W s) (l s) (u s) c) x
  have hxc := through_mono hac hxa
  have hxl : x ∈ L := mem_connectedComponentIn hxc
  have hl : L ∈ parts (through (W s) (l s) (u s) c) := ⟨_, hxc, rfl⟩
  have hyl : y ∈ L := by
    by_contra hn
    have hh := upper_part_subset (hv s).continuous hl (hg.finite_through hv s c)
      (isClosed_singleton (X := (E)) (x := y)).isOpen_compl
      (show L ⊆ {y}ᶜ from fun z hz he' => hn ((show z = y from he') ▸ hz))
    obtain ⟨δ,pδ,hδ⟩ := Metric.mem_nhds_iff.mp hh
    obtain ⟨r,hr,hr'⟩ := exists_lt_of_csInf_lt he (show c < c + δ from lt_add_of_pos_right _ pδ)
    have hcr : c ≤ r := csInf_le hb hr
    have hxr : x ∈ below (W s) (l s) (u s) r := by
      by_contra h
      have hy' := hr.2
      rw [connectedComponentIn_eq_empty h] at hy'
      exact hy'
    have hball : r ∈ Metric.ball c δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hcr)]
      linarith only [hr']
    exact hδ hball _ ⟨x,hxr,rfl⟩ ⟨x,hxl,mem_connectedComponentIn hxr⟩
      (subset_closure hr.2) (mem_singleton y)
  rcases hac.eq_or_lt with heq | hac'
  · rw [heq]
    exact hyl
  obtain ⟨C,hc,hcl⟩ := hg.no_peak_single hv hl (hgap c ⟨hac',hcb⟩)
  have hxc' := part_mem_of_closure hc (through_below hac' hxa) (hcl ▸ hxl)
  have hyc' := part_mem_of_closure hc (through_below hac' hya) (hcl ▸ hyl)
  obtain ⟨r,hr,hyr⟩ := sooner (hv s).continuous hc hxc' hyc'
  have hmr : max a r ∈ A :=
    ⟨le_max_left _ _, connectedComponentIn_mono x (below_mono (le_max_right _ _)) hyr⟩
  exact ((max_lt hac' hr).not_ge (csInf_le hb hmr)).elim

/-- Closed components at the left endpoint correspond by inclusion to
strict components at the right endpoint across any interval without cuts. -/
theorem Generic.through_continuation (hg : Generic W l u)
    (hv : ∀ s, ContDiff ℝ ∞ (W s)) {s : S} {a b : ℝ} (hab : a < b)
    (hgap : ∀ t ∈ Ioo a b, t ∉ heights W l u)
    (hd : D ∈ parts (below (W s) (l s) (u s) b)) :
    ∃! C, C ∈ parts (through (W s) (l s) (u s) a) ∧ C ⊆ D := by
  obtain ⟨x,hx,hv',_⟩ := part_minimum_height hv hd
  have hxa : x ∈ through (W s) (l s) (u s) a := by
    refine ⟨(part_subset hd hx).1, ?_⟩
    exact le_of_not_gt fun h => hgap _ ⟨h,(part_subset hd hx).2⟩ hv'
  let L := connectedComponentIn (through (W s) (l s) (u s) a) x
  have hl : L ∈ parts (through (W s) (l s) (u s) a) := ⟨_,hxa,rfl⟩
  have hxl : x ∈ L := mem_connectedComponentIn hxa
  refine ⟨L, ⟨hl, part_grow (through_below hab) hl hd hxl hx⟩, ?_⟩
  rintro C ⟨hc,hs⟩
  obtain ⟨y,hy⟩ := part_nonempty hc
  exact part_eq_of_meet hc hl hy (first_connection hg hv hab hgap hd hx (hs hy)
    hxa (part_subset hc hy))

/-- The same correspondence for two strict levels if the lower endpoint
is also free of critical heights. -/
theorem Generic.regular_continuation (hg : Generic W l u)
    (hv : ∀ s, ContDiff ℝ ∞ (W s)) {s : S} {a b : ℝ} (hab : a < b)
    (hgap : ∀ t ∈ Ico a b, t ∉ heights W l u)
    (hd : D ∈ parts (below (W s) (l s) (u s) b)) :
    ∃! C, C ∈ parts (below (W s) (l s) (u s) a) ∧ C ⊆ D := by
  have ho : ∀ t ∈ Ioo a b, t ∉ heights W l u := fun t ht => hgap t ⟨ht.1.le,ht.2⟩
  obtain ⟨L, ⟨hl,hld⟩, _⟩ := hg.through_continuation hv hab ho hd
  obtain ⟨C,hc,hcl⟩ := hg.no_peak_single hv hl (hgap _ ⟨le_rfl,hab⟩)
  have hsub : C ⊆ L := by rw [hcl]; exact subset_closure
  refine ⟨C, ⟨hc, hsub.trans hld⟩, ?_⟩
  rintro B ⟨hb,hbd⟩
  obtain ⟨y,hy⟩ := part_nonempty hb
  obtain ⟨x,hx⟩ := part_nonempty hc
  have hy' := part_subset hb hy
  have hya : y ∈ through (W s) (l s) (u s) a :=
    ⟨hy'.1, (show W s y < a from hy'.2).le⟩
  have hyl : y ∈ L := by
    rw [part_eq hl (hsub hx)]
    exact first_connection hg hv hab ho hd (hld (hsub hx)) (hbd hy)
      (part_subset hl (hsub hx)) hya
  exact part_eq_of_meet hb hc hy (part_mem_of_closure hc hy' (hcl ▸ hyl))

omit [Fintype I] [DecidableEq I] in
/-- Every part has exactly one continuation to a larger sublevel. -/
theorem part_above {T U : Set (E)} (h : T ⊆ U) (hc : C ∈ parts T) :
    ∃! D, D ∈ parts U ∧ C ⊆ D := by
  obtain ⟨x,hx⟩ := part_nonempty hc
  have hu := h (part_subset hc hx)
  have hd : connectedComponentIn U x ∈ parts U := ⟨_, hu, rfl⟩
  refine ⟨_, ⟨hd, part_grow h hc hd hx (mem_connectedComponentIn hu)⟩, ?_⟩
  exact fun _ hh => part_eq hh.1 (hh.2 hx)

end MathEconLib.Morse
