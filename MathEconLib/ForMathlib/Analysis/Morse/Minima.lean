/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.Morse.Approach
public import MathEconLib.ForMathlib.Analysis.Morse.Poles

/-!
# Branch Minima

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

/-! Side minima, their union at a merger, and interior witnesses. -/
noncomputable section
namespace MathEconLib.Morse
open Filter Set Topology
variable {I : Type}
local notation "E" => I → ℝ
variable {V : (I → ℝ) → ℝ} {lo hi w e α β x : I → ℝ} {a : ℝ} {X Y L U : Set (I → ℝ)}

theorem Minima.closure_eq (h : Minima X α) : Minima (closure X) α := by
  constructor
  · rw [closure_closure]
    exact h.lower
  simp only [closure_closure]
  exact h.attain

theorem Minima.union (h : Minima X α) (h' : Minima Y β) :
    Minima (X ∪ Y) (fun i => min (α i) (β i)) := by
  constructor
  · intro z hz i
    rw [closure_union] at hz
    rcases hz with hz | hz
    · exact (min_le_left _ _).trans (h.lower z hz i)
    exact (min_le_right _ _).trans (h'.lower z hz i)
  intro i
  rw [closure_union]
  rcases le_total (α i) (β i) with hle | hle
  · obtain ⟨z,hz,hzi⟩ := h.attain i
    exact ⟨z,.inl hz,hzi.trans (min_eq_left hle).symm⟩
  obtain ⟨z,hz,hzi⟩ := h'.attain i
  exact ⟨z,.inr hz,hzi.trans (min_eq_right hle).symm⟩

theorem Minima.merged (h : Minima X α) (h' : Minima Y β) (he : L = closure X ∪ closure Y) :
    Minima L (fun i => min (α i) (β i)) := by
  rw [he]
  exact h.closure_eq.union h'.closure_eq

theorem Poles.separate_minima (p : Poles V lo hi a w e X Y) {k : I}
    (hk : 0 < e k) (h : ∀ z ∈ below V lo hi a, z k ≠ w k)
    (hx : Minima X α) (hy : Minima Y β) :
    α k = w k ∧ β k < w k ∧ lo k < w k := by
  obtain ⟨hp,hm⟩ := p.separate hk h
  obtain ⟨y,hy'⟩ := part_nonempty p.minus
  have hl := hm y hy'
  refine ⟨le_antisymm (hx.lower _ p.plus_closure k) ?_,
    (hy.lower y (subset_closure hy') k).trans_lt hl,
    ((part_subset p.minus hy').1.1 k).trans_lt hl⟩
  obtain ⟨x,hx',hxi⟩ := hx.attain k
  have hu : closure X ⊆ {z : E | w k ≤ z k} :=
    closure_minimal (fun z hz => (hp z hz).le) (isClosed_le continuous_const (continuous_apply k))
  exact (show w k ≤ x k from hu hx').trans_eq hxi

variable [Fintype I]

/-- Every neighborhood of a point in the closure contains a strict
label away from all box faces. -/
theorem part_interior (hv : Continuous V) (hb : ∀ i, lo i < hi i)
    (h : X ∈ parts (below V lo hi a)) (hx : x ∈ closure X) (hu : U ∈ 𝓝 x) :
    ∃ z ∈ X, z ∈ U ∧ ∀ i, lo i < z i ∧ z i < hi i := by
  obtain ⟨W,hw,ho,hx'⟩ := mem_nhds_iff.mp hu
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hx _ (ho.mem_nhds hx')
  let m := fun i => (lo i + hi i)/2
  let f (δ : ℝ) (i : I) := (1-δ) * y i + δ * m i
  have hc : Continuous f := continuous_pi fun i => by unfold f; fun_prop
  have ht : Tendsto f (𝓝[>] 0) (𝓝 y) := by
    simpa [f] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have he : ∀ᶠ z in 𝓝 y, z ∈ Icc lo hi → z ∈ X :=
    eventually_nhdsWithin_iff.mp (part_nhds hv h hy')
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < 1 :=
    (show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))
  obtain ⟨δ,⟨hδ,hδ'⟩,hr,hr'⟩ :=
    (hp.and (ht.eventually (he.and (ho.eventually_mem hy)))).exists
  have hbox := (part_subset h hy').1
  have hi' (i : I) : lo i < f δ i ∧ f δ i < hi i := by
    have h₁ : lo i < m i := by unfold m; linarith only [hb i]
    have h₂ : m i < hi i := by unfold m; linarith only [hb i]
    have h₃ := (sub_pos.mpr hδ').le
    unfold f
    constructor
    · linarith only [mul_le_mul_of_nonneg_left (hbox.1 i) h₃, mul_lt_mul_of_pos_left h₁ hδ]
    · linarith only [mul_le_mul_of_nonneg_left (hbox.2 i) h₃, mul_lt_mul_of_pos_left h₂ hδ]
  exact ⟨_,hr ⟨fun i => (hi' i).1.le,fun i => (hi' i).2.le⟩,hw hr',hi'⟩

theorem Minima.approx (hm : Minima X α) (hv : Continuous V)
    (hb : ∀ i, lo i < hi i) (h : X ∈ parts (below V lo hi a)) {k : I}
    {r : ℝ} (hr : α k < r) :
    ∃ z ∈ X, z k < r ∧ ∀ i, lo i < z i ∧ z i < hi i := by
  obtain ⟨x,hx,hxi⟩ := hm.attain k
  exact part_interior hv hb h hx (U := {z | z k < r})
    (((continuous_apply k).tendsto x).eventually (eventually_lt_nhds (hxi.trans_lt hr)))

variable [DecidableEq I]

theorem part_interior_decrease (hv : Continuous V) (hb : ∀ i, lo i < hi i)
    (h : X ∈ parts (below V lo hi a)) (hx : x ∈ X) {k : I} (hk : lo k < x k) :
    ∃ z ∈ X, z k < x k ∧ ∀ i, lo i < z i ∧ z i < hi i := by
  obtain ⟨y,hy,hy',_⟩ := part_decrease hv h hx hk
  exact part_interior hv hb h (subset_closure hy) (U := {z | z k < x k})
    (((continuous_apply k).tendsto y).eventually (eventually_lt_nhds hy'))

end MathEconLib.Morse
