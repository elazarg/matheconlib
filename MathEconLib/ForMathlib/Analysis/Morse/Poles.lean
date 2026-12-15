/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.Morse.Continuation
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Poles

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

/-!
The sign of a tangent direction labels the incident components at every
state of a common block. Component membership is local near the critical
point, even when some pairs of branches reconnect farther out.
-/
noncomputable section
namespace MathEconLib.Morse
open Filter Set Topology
open scoped ContDiff
variable {I : Type}
local notation "E" => I → ℝ
variable {V : (I → ℝ) → ℝ} {lo hi w e : I → ℝ} {a : ℝ} {X Y L M : Set (I → ℝ)}

/-- Two components approached from opposite directions at a critical point. -/
structure Poles (V : (E) → ℝ) (lo hi : E) (a : ℝ) (w e : E) (X Y : Set (E)) : Prop where
  plus : X ∈ parts (below V lo hi a)
  minus : Y ∈ parts (below V lo hi a)
  plus_closure : w ∈ closure X
  minus_closure : w ∈ closure Y
  rays : ∀ᶠ r : ℝ in 𝓝[>] 0, w + r • e ∈ X ∧ w - r • e ∈ Y
  sides : ∀ᶠ z in 𝓝 w, z ∈ below V lo hi a →
    (fderiv ℝ V z e ≤ 0 → z ∈ X) ∧ (0 ≤ fderiv ℝ V z e → z ∈ Y)
  cover : ∀ C ∈ parts (below V lo hi a), w ∈ closure C → C = X ∨ C = Y

namespace Poles
variable (p : Poles V lo hi a w e X Y)
include p

theorem flip : Poles V lo hi a w (-e) Y X := by
  refine ⟨p.minus, p.plus, p.minus_closure, p.plus_closure, ?_, ?_,
    fun C hc hcw => (p.cover C hc hcw).symm⟩
  · filter_upwards [p.rays] with t ht
    simpa [sub_eq_add_neg] using ht.symm
  filter_upwards [p.sides] with z hz h
  simpa only [map_neg,neg_nonpos,neg_nonneg] using (hz h).symm

theorem distinct (hL : L ∈ parts (below V lo hi a)) (hM : M ∈ parts (below V lo hi a))
    (hwL : w ∈ closure L) (hwM : w ∈ closure M) (hne : L ≠ M) :
    X ≠ Y := by
  rintro rfl
  exact hne ((or_self_iff.mp (p.cover L hL hwL)).trans (or_self_iff.mp (p.cover M hM hwM)).symm)

theorem signs (h : X ≠ Y) :
    ∀ᶠ z in 𝓝 w,
      (z ∈ X ↔ z ∈ below V lo hi a ∧ fderiv ℝ V z e < 0) ∧
      (z ∈ Y ↔ z ∈ below V lo hi a ∧ 0 < fderiv ℝ V z e) := by
  filter_upwards [p.sides] with z hz
  constructor
  · constructor
    · intro hx
      have hb := part_subset p.plus hx
      exact ⟨hb, lt_of_not_ge (fun h' => h (part_eq_of_meet p.plus p.minus hx ((hz hb).2 h')))⟩
    exact fun ⟨hb,h'⟩ => (hz hb).1 h'.le
  constructor
  · intro hy
    have hb := part_subset p.minus hy
    exact ⟨hb, lt_of_not_ge (fun h' => h (part_eq_of_meet p.plus p.minus ((hz hb).1 h') hy))⟩
  exact fun ⟨hb,h'⟩ => (hz hb).2 h'.le

/-- At a varying controller, one excluded coordinate slice separates
the entire two incoming components by connectedness. -/
theorem separate {k : I} (hk : 0 < e k)
    (h : ∀ z ∈ below V lo hi a, z k ≠ w k) :
    (∀ z ∈ X, w k < z k) ∧ (∀ z ∈ Y, z k < w k) := by
  obtain ⟨r,hr,hx,hy⟩ :=
    ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and p.rays).exists
  have hp := mul_pos hr hk
  constructor
  · intro z hz
    by_contra! hle
    obtain ⟨u,hu,hu'⟩ := (part_preconnected p.plus).intermediate_value hz hx
      (continuous_apply k).continuousOn (show w k ∈ Icc (z k) ((w + r • e) k) from
        ⟨hle, by simpa using hp.le⟩)
    exact h u (part_subset p.plus hu) hu'
  intro z hz
  by_contra! hle
  obtain ⟨u,hu,hu'⟩ := (part_preconnected p.minus).intermediate_value hy hz
    (continuous_apply k).continuousOn (show w k ∈ Icc ((w - r • e) k) (z k) from
      ⟨by simpa using hp.le, hle⟩)
  exact h u (part_subset p.minus hu) hu'

end Poles
end MathEconLib.Morse
