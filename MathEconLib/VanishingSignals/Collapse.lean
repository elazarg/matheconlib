/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Decreasing pseudometrics with a fixed measurable structure

A directed system of identity arrows keeps every measurable label. Only maps
to separated metric targets that are nonexpansive at every scale have to forget
the labels. No Borel compatibility between the limit and the observations is imposed.
-/

@[expose] public section

open Set Filter Topology

namespace MathEconLib.VanishingSignals

namespace Collapse

variable {ι X Y : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]

/-- The metric is an explicit parameter to keep different scales on one set. -/
abbrev gap (d : PseudoMetricSpace X) := @dist X d.toDist

variable (d : ι → PseudoMetricSpace X)
  (h : ∀ x y, Antitone fun i ↦ gap (d i) x y)

omit [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] in
lemma lower (x y : X) : BddBelow (range fun i ↦ gap (d i) x y) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨i, rfl⟩
  let := d i
  exact dist_nonneg

include h

/-- The limiting distance is the pointwise infimum. -/
@[instance_reducible] noncomputable def limit (h : ∀ x y, Antitone fun i ↦ gap (d i) x y) :
    PseudoMetricSpace X where
  dist x y := ⨅ i, gap (d i) x y
  dist_self x := by simp [gap]
  dist_comm x y := iInf_congr fun i ↦ @dist_comm X (d i) x y
  dist_triangle x y z := le_of_tendsto_of_tendsto'
    (tendsto_atTop_ciInf (h x z) (lower d x z))
    ((tendsto_atTop_ciInf (h x y) (lower d x y)).add
      (tendsto_atTop_ciInf (h y z) (lower d y z)))
    (fun i ↦ @dist_triangle X (d i) x y z)

theorem convergence (x y : X) :
    Tendsto (fun i ↦ gap (d i) x y) atTop (𝓝 (gap (limit d h) x y)) :=
  tendsto_atTop_ciInf (h x y) (lower d x y)

variable [MeasurableSpace X] [MeasurableSpace Y] [PseudoMetricSpace Y]

/-- A morphism in the observation diagram. -/
def Arrow (p : PseudoMetricSpace X) (f : X → Y) : Prop :=
  Measurable f ∧ ∀ x y, dist (f x) (f y) ≤ gap p x y

theorem arrow_iff (f : X → Y) :
    Arrow (limit d h) f ↔ ∀ i, Arrow (d i) f := by
  constructor
  · exact fun hf i ↦ ⟨hf.1, fun x y ↦ (hf.2 x y).trans (ciInf_le (lower d x y) i)⟩
  · intro hf
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨(hf i).1, fun x y ↦ le_ciInf fun j ↦ (hf j).2 x y⟩

/-- Compatible cocones factor uniquely over the limiting observation space. -/
theorem colimit (f : ι → X → Y) (hf : ∀ i, Arrow (d i) (f i))
    (hc : ∀ i j, i ≤ j → f i = f j) :
    ∃! g, Arrow (limit d h) g ∧ ∀ i, g = f i := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have he (j) : f i = f j := by
    obtain ⟨k, h₁, h₂⟩ := exists_ge_ge i j
    exact (hc _ _ h₁).trans (hc _ _ h₂).symm
  exact ⟨f i, ⟨(arrow_iff d h _).mpr (fun j ↦ by rw [he j]; exact hf j), he⟩,
    fun _ hg ↦ hg.2 i⟩

omit [MeasurableSpace X] in
/-- Identify the quotient distance from any vanishing residual, without specifying
a rate or requiring a metric on the label space. -/
theorem physical {Z : Type*} [PseudoMetricSpace Z] (q : X → Z)
    (ht : ∀ x y, Tendsto (fun i ↦ gap (d i) x y - dist (q x) (q y)) atTop (𝓝 0))
    (x y : X) : gap (limit d h) x y = dist (q x) (q y) := by
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((convergence d h x y).sub (tendsto_const_nhds (x := dist (q x) (q y)))) (ht x y))

end Collapse

end MathEconLib.VanishingSignals
