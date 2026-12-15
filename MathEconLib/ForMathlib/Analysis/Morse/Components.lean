/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.Morse.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Topology

/-!
# Morse Components

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

noncomputable section
namespace MathEconLib.Morse
open Filter Set Topology
open scoped ContDiff
variable {I S : Type} [Fintype I] [DecidableEq I]
local notation "E" => I → ℝ

/-- The nonempty components of a subset of ambient Euclidean space. -/
def parts (T : Set (E)) : Set (Set (E)) := (connectedComponentIn T) '' T

/-- Strict sublevel set relative to the box. -/
def below (V : (E) → ℝ) (lo hi : E) (a : ℝ) := Icc lo hi ∩ {x | V x < a}
/-- Closed sublevel set relative to the box. -/
def through (V : (E) → ℝ) (lo hi : E) (a : ℝ) := Icc lo hi ∩ {x | V x ≤ a}

variable {V : (I → ℝ) → ℝ} {lo hi x y : I → ℝ} {a : ℝ} {C D T : Set (I → ℝ)}

omit [DecidableEq I] [Fintype I] in
theorem part_subset (h : C ∈ parts T) : C ⊆ T := by
  obtain ⟨x, _, rfl⟩ := h
  exact connectedComponentIn_subset _ _

omit [DecidableEq I] [Fintype I] in
theorem part_nonempty (h : C ∈ parts T) : C.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨x, mem_connectedComponentIn hx⟩

omit [DecidableEq I] [Fintype I] in
theorem part_eq (h : C ∈ parts T) (hx : x ∈ C) : C = connectedComponentIn T x := by
  obtain ⟨y, _, rfl⟩ := h
  exact connectedComponentIn_eq hx

omit [DecidableEq I] [Fintype I] in
theorem part_preconnected (h : C ∈ parts T) : IsPreconnected C := by
  obtain ⟨x, _, rfl⟩ := h
  exact isPreconnected_connectedComponentIn

omit [DecidableEq I] [Fintype I] in
theorem part_eq_of_meet (h : C ∈ parts T) (h' : D ∈ parts T) (hx : x ∈ C) (hx' : x ∈ D) :
    C = D := (part_eq h hx).trans (part_eq h' hx').symm

omit [DecidableEq I] [Fintype I] in
theorem part_mem_of_closure (h : C ∈ parts T) (hx : x ∈ T) (hc : x ∈ closure C) :
    x ∈ C := by
  obtain ⟨y, hy, rfl⟩ := h
  have hp : IsPreconnected (insert x (connectedComponentIn T y)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hc subset_closure)
  exact hp.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hy))
    (insert_subset hx (connectedComponentIn_subset T y)) (mem_insert _ _)

omit [DecidableEq I] in
theorem part_nhds (hv : Continuous V) (h : C ∈ parts (below V lo hi a))
    (hx : x ∈ C) : C ∈ 𝓝[Icc lo hi] x := by
  have h₀ := part_subset h hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hv.continuousAt.preimage_mem_nhds (Iio_mem_nhds h₀.2))
  refine Metric.mem_nhdsWithin_iff.mpr ⟨r, hr, ?_⟩
  rw [part_eq h hx]
  exact ((convex_ball x r).inter (convex_Icc lo hi)).isPreconnected.subset_connectedComponentIn
    ⟨Metric.mem_ball_self hr, h₀.1⟩ (fun _ hz => ⟨hz.2, hball hz.1⟩)

omit [DecidableEq I] [Fintype I] in
/-- Below the level, nearby points of the box stay on the same side of
the partition into a component and its complement. -/
theorem eventually_mem_part_iff [Finite I] (hv : Continuous V)
    (h : C ∈ parts (below V lo hi a)) (hx : x ∈ below V lo hi a) :
    ∀ᶠ y in 𝓝 x, y ∈ Icc lo hi → (y ∈ C ↔ x ∈ C) := by
  letI := Fintype.ofFinite I
  by_cases hc : x ∈ C
  · filter_upwards [eventually_nhdsWithin_iff.mp (part_nhds hv h hc)] with y hy hy'
    exact iff_of_true (hy hy') hc
  have hn : x ∉ closure C := fun hh => hc (part_mem_of_closure h hx hh)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy _
  exact iff_of_false (fun h => hy (subset_closure h)) hc

omit [DecidableEq I] [Fintype I] in
theorem part_closure_subset (hv : Continuous V) (h : C ∈ parts (below V lo hi a)) :
    closure C ⊆ through V lo hi a :=
  closure_minimal (fun z hx => ⟨(part_subset h hx).1, (show V z < a from (part_subset h hx).2).le⟩)
    (isClosed_Icc.inter (isClosed_le hv continuous_const))

omit [DecidableEq I] in
theorem part_minimum (hv : Continuous V) (h : C ∈ parts (below V lo hi a)) :
    ∃ x ∈ C, IsMinOn V (closure C) x ∧ IsLocalMinOn V (Icc lo hi) x := by
  obtain ⟨y, hy⟩ := part_nonempty h
  have hs : closure C ⊆ Icc lo hi := (part_closure_subset hv h).trans inter_subset_left
  have hk := isCompact_Icc.of_isClosed_subset isClosed_closure hs
  obtain ⟨x, hx, hm⟩ := hk.exists_isMinOn ⟨y, subset_closure hy⟩ hv.continuousOn
  have hxa : V x < a := (isMinOn_iff.mp hm y (subset_closure hy)).trans_lt (part_subset h hy).2
  have hxc := part_mem_of_closure h ⟨hs hx, hxa⟩ hx
  refine ⟨x, hxc, hm, ?_⟩
  filter_upwards [part_nhds hv h hxc] with z hz
  exact isMinOn_iff.mp hm z (subset_closure hz)

/-- Free coordinates of the smallest face containing x. -/
def free (lo hi x : E) : Finset I :=
  Finset.univ.filter fun i => lo i < x i ∧ x i < hi i

/-- Coordinates on the upper face of the box. -/
def top (hi x : E) : Finset I := Finset.univ.filter fun i => x i = hi i

omit [DecidableEq I] in
theorem mem_free {j : I} : j ∈ free lo hi x ↔ lo j < x j ∧ x j < hi j := by simp [free]

theorem fixed_endpoint (hx : x ∈ Icc lo hi) (i : I) (hi' : i ∉ free lo hi x) :
    x i = endpoints lo hi (top hi x) i := by
  by_cases h : x i = hi i
  · simp [endpoints, top, h]
  · have hl : x i = lo i := by
      apply le_antisymm _ (hx.1 i)
      exact le_of_not_gt (fun h' => hi' (mem_free.mpr ⟨h', lt_of_le_of_ne (hx.2 i) h⟩))
    simp [endpoints, top, h, ← hl]

theorem local_extremum_critical (hv : Differentiable ℝ V) (hx : x ∈ Icc lo hi)
    (he : IsLocalExtrOn V (Icc lo hi) x) :
    x ∈ points V lo hi (free lo hi x) (top hi x) := by
  let A := free lo hi x
  let P := label A x
  have hp : P x = x := by ext i; simp [P, label]
  have hs : Tendsto P (𝓝 x) (𝓝[Icc lo hi] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto P (𝓝 x) (𝓝 (P x)) := (label_smooth A x).continuous.tendsto x
      rwa [hp] at h
    · have h : ∀ᶠ z in 𝓝 x, ∀ i, lo i ≤ P z i ∧ P z i ≤ hi i := by
        apply eventually_all.mpr
        intro i
        by_cases hi' : i ∈ A
        · have hb := mem_free.mp hi'
          filter_upwards [(continuous_apply i).continuousAt.preimage_mem_nhds
            (Ioo_mem_nhds hb.1 hb.2)] with z hz
          simp only [P, label, hi', ite_true]
          exact ⟨hz.1.le, hz.2.le⟩
        · exact Eventually.of_forall fun z => by
            simp only [P, label, hi', ite_false]
            exact ⟨hx.1 i, hx.2 i⟩
      exact h.mono fun _ hz => ⟨fun i => (hz i).1, fun i => (hz i).2⟩
  have hl : IsLocalExtr (V ∘ P) x := by
    rcases he with h | h
    · left
      filter_upwards [hs.eventually h] with z hz
      simpa only [Function.comp_apply, hp] using hz
    · right
      filter_upwards [hs.eventually h] with z hz
      simpa only [Function.comp_apply, hp] using hz
  have hz := hl.hasFDerivAt_eq_zero ((hv (P x)).hasFDerivAt.comp x (label_diff A x x))
  rw [hp] at hz
  refine ⟨hx, fixed_endpoint hx, ?_⟩
  intro i hi'
  have ht : tangent A (Pi.single i 1) = Pi.single i 1 := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [A, hi']
    · simp [Pi.single_eq_of_ne hj]
  have h₁ := DFunLike.congr_fun hz (Pi.single i 1)
  simpa only [ContinuousLinearMap.comp_apply, ht, zero_apply] using h₁

variable {W : S → (I → ℝ) → ℝ} {l u : S → I → ℝ}

theorem Generic.finite_parts (hg : Generic W l u)
    (h : ∀ s, ContDiff ℝ ∞ (W s)) (s : S) (a : ℝ) :
    (parts (below (W s) (l s) (u s) a)).Finite := by
  let T := below (W s) (l s) (u s) a
  let P := ⋃ b, ⋃ c, points (W s) (l s) (u s) b c
  have hp : P.Finite := finite_iUnion fun b => finite_iUnion fun c => hg.finite s b c
  apply (hp.image (connectedComponentIn T)).subset
  intro C hc
  obtain ⟨x, hx, _, he⟩ := part_minimum (h s).continuous hc
  have hcrit := local_extremum_critical ((h s).differentiable (by simp))
    (part_subset hc hx).1 (Or.inl he)
  exact ⟨x, mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨_, hcrit⟩⟩, (part_eq hc hx).symm⟩

theorem extremum_height (h : ∀ s, ContDiff ℝ ∞ (W s)) {s : S}
    (hx : x ∈ Icc (l s) (u s)) (he : IsLocalExtrOn (W s) (Icc (l s) (u s)) x) :
    W s x ∈ heights W l u := by
  have hc := local_extremum_critical ((h s).differentiable (by simp)) hx he
  exact mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨_, ⟨x, hc, rfl⟩⟩⟩⟩

theorem part_minimum_height (h : ∀ s, ContDiff ℝ ∞ (W s)) {s : S}
    (hc : C ∈ parts (below (W s) (l s) (u s) a)) :
    ∃ x ∈ C, W s x ∈ heights W l u ∧ IsMinOn (W s) (closure C) x := by
  obtain ⟨x, hx, hm, he⟩ := part_minimum (h s).continuous hc
  exact ⟨x, hx, extremum_height h (part_subset hc hx).1 (Or.inl he), hm⟩

end MathEconLib.Morse
