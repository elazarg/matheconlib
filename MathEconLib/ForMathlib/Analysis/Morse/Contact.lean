/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.Morse.Continuation
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Morse Contact

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

/-!
Coordinate minima at a strict component's boundary control all directional
derivatives transverse to the owner's coordinate. At an incoming first
contact the owner derivative is nonpositive, including on the floor.
-/
noncomputable section
namespace MathEconLib.Morse
open Filter Set Topology
open scoped ContDiff
variable {I S : Type}
local notation "E" => I → ℝ
variable {V : (I → ℝ) → ℝ} {lo hi x y d α : I → ℝ} {a : ℝ} {C D : Set (I → ℝ)}
variable {W : S → (I → ℝ) → ℝ} {l u : S → I → ℝ} {s : S} {i j : I}

/-- The vector of coordinate minima. Different coordinates may attain
their minima at different labels. -/
structure Minima (C : Set (E)) (α : E) : Prop where
  lower : ∀ z ∈ closure C, α ≤ z
  attain : ∀ i, ∃ z ∈ closure C, z i = α i

theorem Minima.le (h : Minima C α) {β : I → ℝ} (h' : Minima D β) (hs : D ⊆ C) :
    α ≤ β := by
  intro i
  obtain ⟨x,hx,hxi⟩ := h'.attain i
  exact (h.lower x (closure_mono hs hx) i).trans_eq hxi

theorem Minima.unique (h : Minima C α) {β : I → ℝ} (h' : Minima C β) : α = β :=
  le_antisymm (h.le h' Subset.rfl) (h'.le h Subset.rfl)

theorem Minima.bounds (h : Minima C α) (hbox : C ⊆ Icc lo hi) : α ∈ Icc lo hi := by
  have hb (i : I) : α i ∈ Icc (lo i) (hi i) := by
    obtain ⟨z,hz,hzi⟩ := h.attain i
    have hh := closure_minimal hbox isClosed_Icc hz
    exact ⟨(hh.1 i).trans_eq hzi,hzi.ge.trans (hh.2 i)⟩
  exact ⟨fun i => (hb i).1,fun i => (hb i).2⟩

theorem minima_of_bounded (hc : C.Nonempty) (hbox : C ⊆ Icc lo hi) :
    ∃ α, Minima C α := by
  have hk := isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hbox isClosed_Icc)
  have ex (i : I) := hk.exists_isMinOn hc.closure (continuous_apply i).continuousOn
  choose x hx hm using ex
  exact ⟨fun i => x i i,fun z hz i => isMinOn_iff.mp (hm i) z hz,fun i => ⟨x i,hx i,rfl⟩⟩

theorem part_minima (hc : C ∈ parts (below V lo hi a)) : ∃ α, Minima C α :=
  minima_of_bounded (part_nonempty hc) ((part_subset hc).trans inter_subset_left)

variable [Fintype I] [DecidableEq I]

/-- Every label above the owner floor in a strict component can be
improved in that coordinate, while keeping all other coordinates. -/
theorem part_decrease (hv : Continuous V) (hc : C ∈ parts (below V lo hi a))
    (hx : x ∈ C) (h : lo i < x i) :
    ∃ z ∈ C, z i < x i ∧ ∀ j, j ≠ i → z j = x j := by
  let d : E := -Pi.single i 1
  have hf : Feasible lo hi x d := by
    intro j
    by_cases hj : j = i
    · subst j
      simp [d,h.ne']
    simp [d,Pi.single_eq_of_ne hj]
  have hb := (part_subset hc hx).1
  have he : Tendsto (fun r : ℝ => x + r • d) (𝓝[>] 0) (𝓝[Icc lo hi] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((line_derivative d x 0).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0)))
    have hh : Tendsto (fun r : ℝ => (x,r)) (𝓝[>] 0) (𝓝 (x,0)) :=
      tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hh.eventually (eventually_feasible hb hf)] with r hr h'
    exact h' hb (le_of_lt hr)
  obtain ⟨r,hr,hz⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (he.eventually (part_nhds hv hc hx))).exists
  exact ⟨_,hz,by simpa [d],fun j hj => by simp [d,Pi.single_eq_of_ne hj]⟩

theorem Minima.strict (h : Minima C α) (hv : Continuous V)
    (hc : C ∈ parts (below V lo hi a)) (hi' : lo i < α i) :
    ∀ z ∈ C, α i < z i := by
  intro z hz
  have hl := h.lower z (subset_closure hz) i
  obtain ⟨v,hv',hvz,_⟩ := part_decrease hv hc hz (hi'.trans_le hl)
  exact (h.lower v (subset_closure hv') i).trans_lt hvz

omit [DecidableEq I] [Fintype I] in
theorem contact_height (hv : Continuous V) (hc : C ∈ parts (below V lo hi a))
    (hx : x ∈ closure C) (h : ∀ z ∈ C, x i < z i) : V x = a := by
  have hb := part_closure_subset hv hc hx
  exact le_antisymm hb.2 (le_of_not_gt fun hl =>
    (h x (part_mem_of_closure hc ⟨hb.1,hl⟩ hx)).false)

omit [DecidableEq I] in
theorem contact_deriv (hv : ContDiff ℝ ∞ V) (hc : C ∈ parts (below V lo hi a))
    (hx : x ∈ closure C) (h : ∀ z ∈ C, x i < z i) (hf : Feasible lo hi x d)
    (hd : d i ≤ 0) : 0 ≤ fderiv ℝ V x d := by
  have hb := (part_closure_subset hv.continuous hc hx).1
  have he := contact_height hv.continuous hc hx h
  by_contra! hneg
  have hn : ¬ Stationary V lo hi x := fun hs => hneg.not_ge (hs d hf)
  obtain ⟨_,_,_,hu⟩ := nonstationary_single hv hb hn
  obtain ⟨D,hD,hx',hr,_⟩ := downward_branch hv hb hf hneg.le (.inl hneg)
  rw [he] at hD hu
  have eq := (hu D hD hx').trans (hu C hc hx).symm
  obtain ⟨r, hpos, hz⟩ :=
    ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and hr).exists
  exact (h _ (eq ▸ hz)).not_ge
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hpos.le hd))

/-- Projection to the owner minimum would reduce the potential if
the owner derivative were positive. The whole short segment is strict,
so its endpoint belongs to the same component. -/
theorem owner_nonpos (hv : ContDiff ℝ ∞ V) (hc : C ∈ parts (below V lo hi a))
    (hx : x ∈ closure C) (h : ∀ z ∈ C, x i < z i) :
    fderiv ℝ V x (Pi.single i 1) ≤ 0 := by
  by_contra! hpos
  let d : E := -Pi.single i 1
  have hd : fderiv ℝ V x d < 0 := by simpa [d]
  have hg : Continuous (fun q : (E) × ℝ => fderiv ℝ V (q.1 + q.2 • d) d) :=
    ((gradient_smooth hv).continuous.comp
      (continuous_fst.add (continuous_snd.smul continuous_const))).clm_apply continuous_const
  have he : ∀ᶠ q : (E) × ℝ in 𝓝 (x,0), fderiv ℝ V (q.1 + q.2 • d) d < 0 :=
    (hg.tendsto (x,0)).eventually (eventually_lt_nhds (by simpa))
  rw [nhds_prod_eq, eventually_prod_iff] at he
  obtain ⟨P,hP,Q,hQ,hgrad⟩ := he
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hQ
  have hy : ∀ᶠ y : E in 𝓝 x, y i < x i + r :=
    ((continuous_apply i).tendsto x).eventually (eventually_lt_nhds (lt_add_of_pos_right _ hr))
  obtain ⟨z,⟨hp,hz⟩,hzc⟩ := mem_closure_iff_nhds.mp hx _ (hP.and hy)
  have hz' := h z hzc
  let b := z i - x i
  have h₀ : 0 < b := sub_pos.mpr hz'
  have hb : b < r := by unfold b; linarith only [hz]
  let f (t : ℝ) := z + t • d
  have sub : f '' Icc 0 b ⊆ below V lo hi a := by
    rintro _ ⟨t,ht,rfl⟩
    have hu := part_subset hc hzc
    have hh (j : I) : lo j ≤ f t j ∧ f t j ≤ hi j := by
      by_cases hj : j = i
      · subst j
        simp only [f,d,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,Pi.single_eq_same,smul_eq_mul]
        have h₁ := (part_closure_subset hv.continuous hc hx).1.1 i
        have h₂ := hu.1.2 i
        have h₃ : t ≤ z i - x i := ht.2
        constructor <;> linarith only [h₁,h₂,h₃,ht.1]
      simpa [f,d,Pi.single_eq_of_ne hj] using And.intro (hu.1.1 j) (hu.1.2 j)
    refine ⟨⟨fun j => (hh j).1,fun j => (hh j).2⟩,?_⟩
    rcases ht.1.eq_or_lt with h₁ | h₁
    · subst t
      simpa [f] using (show V z < a from hu.2)
    obtain ⟨u,hu',hm⟩ := line_mean (hv.differentiable (by simp)) z d h₁
    have hq : Q u := hball (by
      simpa [Metric.mem_ball, abs_of_pos hu'.1] using hu'.2.trans (ht.2.trans_lt hb))
    have hlt : fderiv ℝ V (z + u • d) d < 0 := hgrad hp hq
    rw [hm,div_lt_iff₀ h₁,zero_mul,sub_neg] at hlt
    exact hlt.trans hu.2
  have hw : f b ∈ C := by
    rw [part_eq hc hzc]
    have hf : Continuous f := by unfold f; fun_prop
    exact (isPreconnected_Icc.image f hf.continuousOn).subset_connectedComponentIn
      ⟨0,⟨le_rfl,h₀.le⟩,by simp [f]⟩ sub ⟨b,⟨h₀.le,le_rfl⟩,rfl⟩
  have heq : f b i = x i := by simp [f,b,d]
  exact (h _ hw).ne' heq

/-- Directional derivative along coordinate `i`. -/
def partialAt (V : (E) → ℝ) (x : E) (i : I) := fderiv ℝ V x (Pi.single i 1)

/-- Normal signs for an owner's contact, allowing a zero derivative
in the owner coordinate. -/
structure Facing (V : (E) → ℝ) (lo hi : E) (i : I) (x : E) : Prop where
  box : x ∈ Icc lo hi
  owner : partialAt V x i ≤ 0
  up : ∀ j, j ≠ i → x j < hi j → 0 ≤ partialAt V x j
  down : ∀ j, lo j < x j → partialAt V x j ≤ 0

theorem facing (hv : ContDiff ℝ ∞ V) (hc : C ∈ parts (below V lo hi a))
    (hx : x ∈ closure C) (h : ∀ z ∈ C, x i < z i) : Facing V lo hi i x := by
  refine ⟨(part_closure_subset hv.continuous hc hx).1,owner_nonpos hv hc hx h,?_,?_⟩
  · intro j hji hj
    have hf : Feasible lo hi x (Pi.single j 1) := by
      intro k
      by_cases hk : k = j
      · subst k
        simp [hj.ne]
      simp [Pi.single_eq_of_ne hk]
    exact contact_deriv hv hc hx h hf (by simp [Pi.single_eq_of_ne hji.symm])
  intro j hj
  have hf : Feasible lo hi x (-Pi.single j 1) := by
    intro k
    by_cases hk : k = j
    · subst k
      simp [hj.ne']
    simp [Pi.single_eq_of_ne hk]
  have hn : (-Pi.single j 1 : E) i ≤ 0 := by
    by_cases hi : i = j <;> simp [hi]
  simpa [partialAt] using contact_deriv hv hc hx h hf hn

theorem Minima.contact (h : Minima C α) (hv : ContDiff ℝ ∞ V)
    (hc : C ∈ parts (below V lo hi a)) (hi' : lo i < α i) :
    ∃ x ∈ closure C, x i = α i ∧ V x = a ∧ Facing V lo hi i x := by
  obtain ⟨x,hx,hxi⟩ := h.attain i
  have hs : ∀ z ∈ C, x i < z i := fun z hz => hxi.trans_lt (h.strict hv.continuous hc hi' z hz)
  exact ⟨x,hx,hxi,contact_height hv.continuous hc hx hs,facing hv hc hx hs⟩

theorem Facing.critical (h : Facing V lo hi i x) (hi' : x i = lo i) :
    x ∈ points V lo hi (free lo hi x) (top hi x) := by
  refine ⟨h.box,fixed_endpoint h.box,?_⟩
  intro j hj
  have hb := mem_free.mp hj
  exact le_antisymm (h.down j hb.1)
    (h.up j (by rintro rfl; exact hb.1.ne hi'.symm) hb.2)

end MathEconLib.Morse
