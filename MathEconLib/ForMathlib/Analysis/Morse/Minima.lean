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
  -- The component is open relative to the box, whose interior is dense.
  let R := univ.pi (fun i => Ioo (lo i) (hi i))
  have hr : y ∈ closure R := by
    unfold R
    rw [closure_pi_set]
    intro i _
    dsimp only
    rw [closure_Ioo (hb i).ne]
    exact ⟨(part_subset h hy').1.1 i, (part_subset h hy').1.2 i⟩
  have near := eventually_nhdsWithin_iff.mp (part_nhds hv h hy')
  obtain ⟨z,⟨hz,mem⟩,inner⟩ := mem_closure_iff_nhds.mp hr _ (inter_mem (ho.mem_nhds hy) near)
  have hz' (i) := inner i (mem_univ _)
  exact ⟨z, mem ⟨fun i => (hz' i).1.le, fun i => (hz' i).2.le⟩, hw hz, hz'⟩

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
