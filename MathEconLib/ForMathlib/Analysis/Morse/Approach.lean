/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.Morse.Weights
public import Mathlib.Topology.Ultrafilter

/-!
# Morse Approach

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

/-! Continuation of coordinate minima and simultaneous owner contacts.
The same compactness argument works from either side of a critical level. -/
noncomputable section
namespace MathEconLib.Morse
open Filter Set Topology
open scoped ContDiff
variable {I S : Type} {T : Type*}
local notation "E" => I → ℝ
variable {V : (I → ℝ) → ℝ} {lo hi x α : I → ℝ} {a : ℝ} {C L : Set (I → ℝ)}
variable {W : S → (I → ℝ) → ℝ} {l u : S → I → ℝ} {s : S}
variable {f : Filter T} {X : T → Set (I → ℝ)} {r : T → ℝ} {β : T → I → ℝ}

/-- The upper inclusion controls limit points. The lower inclusion
covers every fixed strict witness at the limiting level. -/
structure Approaches (X : T → Set (E)) (f : Filter T) (C : Set (E)) : Prop where
  outer : ∀ U, IsOpen U → closure C ⊆ U → ∀ᶠ n in f, closure (X n) ⊆ U
  inner : ∀ y ∈ C, ∀ᶠ n in f, y ∈ X n

theorem Approaches.mono (h : Approaches X f C) {g : Filter T} (hg : g ≤ f) :
    Approaches X g C :=
  ⟨fun U ho hu => (h.outer U ho hu).filter_mono hg,
    fun y hy => (h.inner y hy).filter_mono hg⟩

theorem Approaches.limit_mem [Fintype I] [NeBot f] (h : Approaches X f C) {z : T → I → ℝ}
    (hz : Tendsto z f (𝓝 x)) (hx : ∀ᶠ n in f, z n ∈ closure (X n)) : x ∈ closure C := by
  by_contra hn
  obtain ⟨U,hu,hU,hc⟩ := normal_exists_closure_subset isClosed_closure
    (isClosed_singleton (X := E) (x := x)).isOpen_compl
    (show closure C ⊆ {x}ᶜ by
      intro y hy he
      exact hn ((mem_singleton_iff.mp he) ▸ hy))
  have hs : ∀ᶠ n in f, z n ∈ closure U := by
    filter_upwards [h.outer U hu hU,hx] with n hn hn'
    exact subset_closure (hn hn')
  exact hc (isClosed_closure.mem_of_tendsto hz hs) (mem_singleton _)

theorem Approaches.minima (h : Approaches X f C) (ha : Minima C α)
    (hb : ∀ᶠ n in f, Minima (X n) (β n)) :
    Tendsto β f (𝓝 α) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_order.mpr ⟨?_,?_⟩
  · intro l hl
    have ho : IsOpen {z : E | l < z i} := isOpen_lt continuous_const (continuous_apply i)
    have hu : closure C ⊆ {z : E | l < z i} := fun z hz => hl.trans_le (ha.lower z hz i)
    filter_upwards [h.outer _ ho hu,hb] with n hn hn'
    obtain ⟨y,hy,hy'⟩ := hn'.attain i
    exact (show l < y i from hn hy).trans_eq hy'
  intro u hu
  obtain ⟨x,hx,hxi⟩ := ha.attain i
  have he : ∀ᶠ z : E in 𝓝 x, z i < u :=
    ((continuous_apply i).tendsto x).eventually (eventually_lt_nhds (hxi.trans_lt hu))
  obtain ⟨z,hz,hzc⟩ := mem_closure_iff_nhds.mp hx _ he
  filter_upwards [h.inner z hzc,hb] with n hn hn'
  exact (hn'.lower z (subset_closure hn) i).trans_lt hz

variable [Fintype I]

theorem approaches_above (hv : Continuous V) (hl : L ∈ parts (through V lo hi a))
    (hf : (parts (through V lo hi a)).Finite) (hr : Tendsto r f (𝓝[>] a))
    (hx : ∀ᶠ n in f, X n ∈ parts (below V lo hi (r n)) ∧ (L ∩ X n).Nonempty) :
    Approaches X f L := by
  obtain ⟨ht,hh⟩ := tendsto_nhdsWithin_iff.mp hr
  constructor
  · intro U ho hu
    filter_upwards [ht.eventually (upper_part_subset hv hl hf ho (subset_closure.trans hu)),hx]
      with n hn hn'
    exact hn _ hn'.1 hn'.2
  intro y hy
  filter_upwards [hh,hx] with n hn hn'
  obtain ⟨z,hz,hz'⟩ := hn'.2
  exact part_grow (through_below hn) hl hn'.1 hz hz' hy

theorem approaches_below (hv : Continuous V) (hc : C ∈ parts (below V lo hi a))
    (hr : Tendsto r f (𝓝[<] a)) (hz : x ∈ C)
    (hx : ∀ᶠ n in f, X n ∈ parts (below V lo hi (r n)) ∧ x ∈ X n) :
    Approaches X f C := by
  obtain ⟨ht,hh⟩ := tendsto_nhdsWithin_iff.mp hr
  constructor
  · intro U _ hu
    filter_upwards [hh,hx] with n hn hn'
    exact (closure_mono (part_grow (below_mono (le_of_lt hn)) hn'.1 hc hn'.2 hz)).trans hu
  intro y hy
  obtain ⟨b,hb,hb'⟩ := sooner hv hc hz hy
  filter_upwards [ht.eventually (eventually_gt_nhds hb),hx] with n hn hn'
  rw [part_eq hn'.1 hn'.2]
  exact connectedComponentIn_mono x (below_mono hn.le) hb'

variable [DecidableEq I]

theorem Generic.approaches_below [Fintype S] (hg : Generic W l u)
    (hv : ∀ s, ContDiff ℝ ∞ (W s)) (hc : C ∈ parts (below (W s) (l s) (u s) a))
    (hr : Tendsto r f (𝓝[<] a))
    (hx : ∀ᶠ n in f, X n ∈ parts (below (W s) (l s) (u s) (r n)) ∧ X n ⊆ C) :
    Approaches X f C := by
  classical
  have hclosed := (hg.finite_heights.sdiff (t := {a})).isClosed
  have hU : (heights W l u \ {a})ᶜ ∈ 𝓝[<] a :=
    mem_nhdsWithin_of_mem_nhds (hclosed.isOpen_compl.mem_nhds (by simp))
  obtain ⟨b,hb,hb'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hU
  obtain ⟨x,hxc⟩ := part_nonempty hc
  have hxa : W s x < a := (part_subset hc hxc).2
  refine Morse.approaches_below (hv s).continuous hc hr hxc ?_
  obtain ⟨ht,hh⟩ := tendsto_nhdsWithin_iff.mp hr
  filter_upwards [hx,hh,ht.eventually (eventually_gt_nhds hb),
    ht.eventually (eventually_gt_nhds hxa)] with n hn hn' hrb hrx
  have hgap : ∀ t ∈ Ico (r n) a, t ∉ heights W l u := fun t h h' =>
    hb' ⟨hrb.trans_le h.1,h.2⟩ ⟨h',h.2.ne⟩
  have hx' : x ∈ below (W s) (l s) (u s) (r n) := ⟨(part_subset hc hxc).1,hrx⟩
  have hd : connectedComponentIn (below (W s) (l s) (u s) (r n)) x ∈
      parts (below (W s) (l s) (u s) (r n)) := ⟨_,hx',rfl⟩
  have hm := mem_connectedComponentIn hx'
  refine ⟨hn.1,?_⟩
  rw [(hg.regular_continuation hv hn' hgap hc).unique hn
    ⟨hd, part_grow (below_mono (le_of_lt hn')) hd hc hm hxc⟩]
  exact hm

/-- Simultaneous owner limits and the support property on all
coordinates previously above the floor. No alignment of maximizers or
minimizers from one approximating level to another is required. -/
theorem Approaches.contact_limits [NeBot f] (h : Approaches X f C)
    (hv : ContDiff ℝ ∞ V) (hr : Tendsto r f (𝓝 a)) (ha : Minima C α)
    (hx : ∀ᶠ n in f, X n ∈ parts (below V lo hi (r n)) ∧ Minima (X n) (β n))
    (z : T → I → I → ℝ)
    (hz : ∀ᶠ n in f, ∀ i, z n i ∈ closure (X n) ∧ z n i i = β n i) :
    ∃ (g : Filter T) (y : I → I → ℝ), g ≤ f ∧ NeBot g ∧ Tendsto z g (𝓝 y) ∧
      ∀ i, y i ∈ closure C ∧ y i i = α i ∧
        ((∀ᶠ n in f, lo i < β n i) → V (y i) = a ∧ Facing V lo hi i (y i) ∧
          ∀ j, j ≠ i → (∀ᶠ n in f, lo j < β n j) → ∀ seed, weights V (y i) i seed j = 0) := by
  let R := Set.univ.pi (fun _ : I => Icc lo hi)
  have hk : IsCompact R := isCompact_univ_pi (fun i => isCompact_Icc)
  have hb : ∀ᶠ n in f, z n ∈ R := by
    filter_upwards [hx,hz] with n hn hn' i _
    exact (part_closure_subset hv.continuous hn.1 (hn' i).1).1
  obtain ⟨y,_,hy⟩ := hk.exists_mapClusterPt_of_frequently hb.frequently
  obtain ⟨g,hg,hz'⟩ := mapClusterPt_iff_ultrafilter.mp hy
  have hm := (h.minima ha (hx.mono fun _ hh => hh.2)).mono_left hg
  refine ⟨g,y,hg,inferInstance,hz',fun i => ?_⟩
  have hi' := tendsto_pi_nhds.mp hz' i
  have hzi := (hz.mono fun _ hn => hn i).filter_mono hg
  have hmem := (h.mono hg).limit_mem hi' (hzi.mono fun _ hh => hh.1)
  have heq : y i i = α i :=
    tendsto_nhds_unique (tendsto_pi_nhds.mp hi' i)
      ((tendsto_pi_nhds.mp hm i).congr' (hzi.mono fun _ hh => hh.2.symm))
  refine ⟨hmem,heq,fun hfree => ?_⟩
  have hc : ∀ᶠ n in (g : Filter T), V (z n i) = r n ∧ Facing V lo hi i (z n i) := by
    filter_upwards [hx.filter_mono hg,hzi,hfree.filter_mono hg] with n hn hn' ht
    have hs : ∀ w ∈ X n, z n i i < w i := fun w hw =>
      hn'.2.trans_lt (hn.2.strict hv.continuous hn.1 ht w hw)
    exact ⟨contact_height hv.continuous hn.1 hn'.1 hs,facing hv hn.1 hn'.1 hs⟩
  have hf := hc.mono fun _ hh => hh.2
  refine ⟨tendsto_nhds_unique ((hv.continuous.tendsto _).comp hi')
    ((hr.mono_left hg).congr' (hc.mono fun _ hh => hh.1.symm)),
    facing_limit hv hi' hf,fun j hj hfree' => incoming_zero hv hi' hf hj ?_⟩
  filter_upwards [hx.filter_mono hg,hzi,hfree'.filter_mono hg] with n hn hn' ht
  exact ht.trans_le (hn.2.lower _ hn'.1 j)

end MathEconLib.Morse
