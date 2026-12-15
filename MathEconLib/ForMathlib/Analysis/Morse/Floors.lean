/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.Morse.Approach

/-!
# Morse Floors

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

/-!
Between two consecutive heights of critical points on all faces,
an expanding open component cannot acquire a new floor. Its closure
can first touch a new floor only at the terminal critical height.
-/
noncomputable section
namespace MathEconLib.Morse
open Filter Set Topology
open scoped ContDiff
variable {I S : Type} [Fintype I] [DecidableEq I]
local notation "E" => I → ℝ
variable {V : (I → ℝ) → ℝ} {lo hi x y α β : I → ℝ} {a b : ℝ} {X Y : Set (I → ℝ)}
variable {W : S → (I → ℝ) → ℝ} {l u : S → I → ℝ} {s t : S} {i : I}

omit [Fintype I] in
theorem critical_height {r q : Finset I}
    (h : x ∈ points (W s) (l s) (u s) r q) : W s x ∈ heights W l u :=
  mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨r,mem_iUnion.mpr ⟨q,x,h,rfl⟩⟩⟩

/-- Minimize the potential over a floor slice that meets the strict
component. Its minimum is an ordinary face-critical point. -/
theorem floor_minimum (hv : ContDiff ℝ ∞ V) (hc : X ∈ parts (below V lo hi b))
    (h : ∃ z ∈ X, z i = lo i) :
    ∃ z ∈ X, z i = lo i ∧ z ∈ points V lo hi (free lo hi z) (top hi z) := by
  let v := Function.update hi i (lo i)
  have he (z : E) : z ∈ Icc lo v ↔ z ∈ Icc lo hi ∧ z i = lo i := by
    obtain ⟨y,hy,_⟩ := h
    have hl := (part_subset hc hy).1
    constructor
    · intro hz
      have hi' : z i ≤ lo i := by simpa [v] using hz.2 i
      refine ⟨⟨hz.1,fun j => ?_⟩,le_antisymm hi' (hz.1 i)⟩
      by_cases hj : j = i
      · subst j
        exact hi'.trans ((hl.1 i).trans (hl.2 i))
      simpa [v,hj] using hz.2 j
    intro hz
    refine ⟨hz.1.1,fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      simp [v,hz.2]
    simpa [v,hj] using hz.1.2 j
  obtain ⟨y,hy,hy'⟩ := h
  have hyv := (he y).mpr ⟨(part_subset hc hy).1,hy'⟩
  have hk : IsCompact (Icc lo v ∩ closure X) := isCompact_Icc.inter_right isClosed_closure
  obtain ⟨z,⟨hzv,hz⟩,hm⟩ := hk.exists_isMinOn ⟨y,hyv,subset_closure hy⟩ hv.continuous.continuousOn
  obtain ⟨hb,hzi⟩ := (he z).mp hzv
  have hlt : V z < b :=
    (isMinOn_iff.mp hm y ⟨hyv,subset_closure hy⟩).trans_lt (part_subset hc hy).2
  have hzc := part_mem_of_closure hc ⟨hb,hlt⟩ hz
  have hloc : IsLocalMinOn V (Icc lo v) z := by
    have hh : X ∈ 𝓝[Icc lo v] z :=
      nhdsWithin_mono z (show Icc lo v ⊆ Icc lo hi from fun w hw => ((he w).mp hw).1)
        (part_nhds hv.continuous hc hzc)
    filter_upwards [self_mem_nhdsWithin,hh] with w hw hw'
    exact isMinOn_iff.mp hm w ⟨hw,subset_closure hw'⟩
  have hcrit := local_extremum_critical (hv.differentiable (by simp)) hzv (.inl hloc)
  refine ⟨z,hzc,hzi,hb,fixed_endpoint hb,?_⟩
  intro j hj
  have hji : j ≠ i := by
    rintro rfl
    exact (mem_free.mp hj).1.ne hzi.symm
  exact hcrit.2.2 j (mem_free.mpr (by simpa [v,hji] using mem_free.mp hj))

/-- The strict (open) floor set is constant, including the open
sublevel at the terminal critical height. -/
theorem Generic.floor_iff (hg : Generic W l u) (hv : ∀ s, ContDiff ℝ ∞ (W s))
    (hab : a < b) (hgap : ∀ r ∈ Ico a b, r ∉ heights W l u)
    (hx : X ∈ parts (below (W s) (l s) (u s) a))
    (hy : Y ∈ parts (below (W s) (l s) (u s) b)) (hs : X ⊆ Y) (i : I) :
    (∃ z ∈ X, z i = l s i) ↔ ∃ z ∈ Y, z i = l s i := by
  refine ⟨fun ⟨z,hz,hzi⟩ => ⟨z,hs hz,hzi⟩,fun h => ?_⟩
  obtain ⟨z,hz,hzi,hcrit⟩ := floor_minimum (hv s) hy h
  have ht : W s z < a := lt_of_not_ge (fun hle =>
    hgap _ ⟨hle,(part_subset hy hz).2⟩ (critical_height hcrit))
  have hz' : z ∈ below (W s) (l s) (u s) a := ⟨(part_subset hy hz).1,ht⟩
  have hpart : connectedComponentIn (below (W s) (l s) (u s) a) z ∈
      parts (below (W s) (l s) (u s) a) := ⟨_,hz',rfl⟩
  have hm := mem_connectedComponentIn hz'
  rw [(hg.regular_continuation hv hab hgap hy).unique ⟨hx,hs⟩
    ⟨hpart,part_grow (below_mono hab.le) hpart hy hm hz⟩]
  exact ⟨z,hm,hzi⟩

theorem floor_regular (hv : ContDiff ℝ ∞ (W s)) (hr : a ∉ heights W l u)
    (hx : X ∈ parts (below (W s) (l s) (u s) a))
    (hm : Minima X α) (i : I) : α i = l s i ↔ ∃ z ∈ X, z i = l s i := by
  constructor
  · intro he
    by_contra! h
    obtain ⟨x,hx',hxi⟩ := hm.attain i
    have hi' := hxi.trans he
    have hs : ∀ z ∈ X, x i < z i := fun z hz =>
      hi'.trans_lt (lt_of_le_of_ne ((part_subset hx hz).1.1 i) (h z hz).symm)
    have ht := contact_height hv.continuous hx hx' hs
    exact hr (ht ▸ critical_height ((facing hv hx hx' hs).critical hi'))
  rintro ⟨z,hz,hzi⟩
  exact le_antisymm ((hm.lower z (subset_closure hz) i).trans_eq hzi)
    ((hm.bounds ((part_subset hx).trans inter_subset_left)).1 i)

theorem Generic.minima_floor_iff (hg : Generic W l u) (hv : ∀ s, ContDiff ℝ ∞ (W s))
    (hab : a < b) (hgap : ∀ r ∈ Icc a b, r ∉ heights W l u)
    (hx : X ∈ parts (below (W s) (l s) (u s) a))
    (hy : Y ∈ parts (below (W s) (l s) (u s) b)) (hs : X ⊆ Y)
    (hm : Minima X α) (hn : Minima Y β) (i : I) :
    α i = l s i ↔ β i = l s i := by
  rw [floor_regular (hv s) (hgap _ ⟨le_rfl,hab.le⟩) hx hm,
    floor_regular (hv s) (hgap _ ⟨hab.le,le_rfl⟩) hy hn]
  exact hg.floor_iff hv hab (fun r hr => hgap r ⟨hr.1,hr.2.le⟩) hx hy hs i

/-- If the common component has a stationary limit in any member, a
first lower contact in another member is impossible. Common gradients
and the strict room above its floor suffice. -/
theorem Generic.floor_shared_peak (hg : Generic W l u)
    (hv : ContDiff ℝ ∞ (W s)) (hy : y ∈ peaks (W t) (l t) (u t) b)
    (hc : Y ∈ parts (below (W s) (l s) (u s) b)) (hx : x ∈ closure Y)
    (hxi : x i = l s i) (hhi : l s i < u t i)
    (he : W s =ᶠ[𝓝 x] W t) : ∃ z ∈ Y, z i = l s i := by
  by_contra! h
  have hs : ∀ z ∈ Y, x i < z i := fun z hz =>
    hxi.trans_lt (lt_of_le_of_ne ((part_subset hc hz).1.1 i) (h z hz).symm)
  have heq := contact_height hv.continuous hc hx hs
  have hf := facing hv hc hx hs
  have hcrit := hf.critical hxi
  have hne := hg.normal_ne hcrit (j := i) (fun hi => (mem_free.mp hi).1.ne hxi.symm)
  have hxy := hg.unique s t _ _ _ _ x y hcrit (hy.2.2.critical hy.1)
    (heq.trans hy.2.1.symm)
  subst y
  have hh : partialAt (W s) x i = partialAt (W t) x i := by
    simp only [partialAt,he.fderiv_eq (𝕜 := ℝ)]
  exact hne (le_antisymm hf.owner (hh.ge.trans' (hy.2.2.up (hxi.trans_lt hhi))))

end MathEconLib.Morse
