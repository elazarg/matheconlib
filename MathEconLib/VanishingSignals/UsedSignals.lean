/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.FullInterval
public import MathEconLib.VanishingSignals.ColimitMaps
public import MathEconLib.VanishingSignals.StrategicEntanglement

/-!
# Including the used signals into all possible moves

The smaller diagram is a subdiagram via isometries. The induced map on
topological colimits is the entire vertical arm. The induced map on metric
colimits picks physical zero. Thus the singleton and interval computations
fit into the same commuting square.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v

namespace FullInterval

open unitInterval Ramp splitSpace

/-- The observation `r` occupies the same distance along the shrinking
arm in both diagrams. -/
theorem tracks :
    ShrinkingInterval.system.Tracks system (fiber (0 : I) (1 : I)) := by
  intro n r s
  change dist (chart n (fiber 0 1 r)) (chart n (fiber 0 1 s)) ≤
    dist (ShrinkingInterval.send n r) (ShrinkingInterval.send n s)
  rw [chart_distance, gap, ShrinkingInterval.dist_send]
  simp only [fiber, dist_self, zero_add, ShrinkingInterval.width, le_refl]

/-- The inclusion of used signals is natural in the scale. -/
def inclusion : ShrinkingInterval.system.diagram ⟶ system.diagram :=
  tracks.transformation

theorem inclusion_send (n : ℕ) (r : I) :
    inclusion.app n (ShrinkingInterval.send n r) = chart n (fiber 0 1 r) :=
  congrArg (chart n ∘ fiber 0 1) (ShrinkingInterval.decode_send n r)

theorem inclusion_isometry (n : ℕ) :
    Isometry (fun x : ShrinkingInterval.Signal n ↦ (inclusion.app n x : Stage n)) := by
  apply Isometry.of_dist_eq
  intro x y
  obtain ⟨a, rfl⟩ := (ShrinkingInterval.chart n).surjective x
  obtain ⟨b, rfl⟩ := (ShrinkingInterval.chart n).surjective y
  change dist (inclusion.app n (ShrinkingInterval.send n a) : Stage n)
    (inclusion.app n (ShrinkingInterval.send n b) : Stage n) =
      dist (ShrinkingInterval.send n a) (ShrinkingInterval.send n b)
  erw [inclusion_send, inclusion_send, chart_distance, gap, ShrinkingInterval.dist_send]
  simp only [fiber, dist_self, zero_add, ShrinkingInterval.width]

theorem included_action (n : ℕ) (r : I) :
    action n (inclusion.app n (ShrinkingInterval.send n r)) = width n * r := by
  rw [inclusion_send, action_chart, encode_fiber]

/-- The map induced by the universal property in Top inserts the entire
vertical arm of the split interval. -/
theorem top_inclusion : Rescaling.labelMap inclusion = fiber (0 : I) (1 : I) := tracks.labels

/-- The map induced in Met includes just the point zero. -/
theorem metric_inclusion :
    ShrinkingInterval.projection.metricColimit.map projection.metricCocone inclusion () =
      (0 : I) := by
  have h := ShrinkingInterval.projection.naturality projection inclusion 0
  rw [top_inclusion] at h
  exact h

open MeasureTheory IntervalPlay Matching
open scoped MathEconLib.VanishingSignals.Dynamic

set_option synthInstance.maxSize 512

/-- A literal evaluation of the two induced colimit maps. The strategy
at any finite scale agrees with the label on the vertical arm. The
physical state attached to this entire arm is the image of the point. -/
theorem used_play (n : ℕ) (r : I) :
    let z := Rescaling.labelMap inclusion r
    ShrinkingInterval.response (n + 1)
      (action n (inclusion.app n (ShrinkingInterval.send n r))) = matchAt z.val.2 ∧
    physical 0 1 z =
      ShrinkingInterval.projection.metricColimit.map projection.metricCocone inclusion () := by
  have hw : ShrinkingInterval.width (n + 1) = width n := by
    apply Subtype.ext
    simp only [ShrinkingInterval.width, width, Nat.cast_add, Nat.cast_one]
    ring
  rw [top_inclusion, metric_inclusion]
  refine ⟨?_, rfl⟩
  rw [included_action, ShrinkingInterval.response, comp_apply, hw, reply_mul (width_pos n)]
  rfl

end FullInterval

end MathEconLib.VanishingSignals
