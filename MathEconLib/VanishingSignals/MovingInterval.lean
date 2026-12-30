/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.DecoderEquilibrium
public import MathEconLib.VanishingSignals.ThreeLimits
public import Mathlib.Topology.Order.ProjIcc

/-!
# Moving the encoding interval

The game at a fixed scale allows continuous coordination near
any physical signal. Requiring compatibility with the given
arrows pins the nonconstant limiting match to zero. Freely
changing the encoding accommodates every limiting signal.
-/

@[expose] public noncomputable section

open Filter Topology MeasureTheory Set Function unitInterval

namespace MathEconLib.VanishingSignals.FullInterval

open IntervalPlay Matching PublicModel
open scoped Rescaling.StageBorel MathEconLib.VanishingSignals.Dynamic

set_option synthInstance.maxSize 1024

namespace Moving

variable (x : I) (n : ℕ)

open ShrinkingInterval in
/-- Encode the rank on a small interval approaching `x` from within the action space. -/
def send (r : I) : I :=
  ⟨(1 - (width n : ℝ)) * x + width n * r,
    add_nonneg (mul_nonneg (sub_nonneg.mpr (width n).property.2) x.property.1)
      (mul_nonneg (width_pos n).le r.property.1),
    by nlinarith [x.property.2, r.property.2, (width n).property.2, (width_pos n)]⟩

theorem continuous_send : Continuous (send x n) :=
  (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _

/-- Extend the decoder continuously to every possible deviation. -/
def read (y : I) : I :=
  projIcc (0 : ℝ) 1 zero_le_one
    (((y : ℝ) - (1 - (ShrinkingInterval.width n : ℝ)) * x) / ShrinkingInterval.width n)

theorem continuous_read : Continuous (read x n) :=
  continuous_projIcc.comp ((continuous_subtype_val.sub continuous_const).div_const _)

theorem recovers (r : I) : read x n (send x n r) = r := by
  unfold read send
  dsimp only
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (ShrinkingInterval.width_pos n).ne',
    projIcc_of_mem _ r.property]

theorem tends (r : I) : Tendsto (fun i ↦ send x i r) atTop (𝓝 x) := by
  apply tendsto_subtype_rng.mpr
  have h := ShrinkingInterval.width_zero
  simpa only [sub_zero, one_mul, zero_mul, add_zero] using!
    ((tendsto_const_nhds (x := (1 : ℝ))).sub h).mul_const (x : ℝ) |>.add (h.mul_const (r : ℝ))

variable (μ : ProbabilityMeasure I)

theorem stage :
    Followers.SequentialProfile (utility 0) followers id
      (μ.map (send x n)) (matchAt ∘ read x n) 0 :=
  (Followers.profile_iff _ _ measurable_id).mpr
    (matching_plays measurable_id (continuous_read x n).measurable _)

theorem outcome :
    Followers.realized (markedLaw id (μ.map (send x n)) (matchAt ∘ read x n)) =
      μ.map (fun r ↦ (send x n r, fun _ : Bool ↦ r)) := by
  refine (realized_ranked measurable_id (continuous_read x n).measurable _).trans ?_
  rw [PublicGame.map_comp (measurable_id.prodMk (Measurable.of_eval fun _ ↦
    (continuous_read x n).measurable)) (continuous_send x n).measurable]
  simp [comp_def, recovers]

end Moving

/-- Weak limit of exact sequential equilibria with continuous
responses in the original game. No compatibility is imposed. -/
def ContinuousLimit (ν : ProbabilityMeasure Outcome) :=
  ∃ (ρ : ℕ → ProbabilityMeasure I) (s : ℕ → I → Profile),
    (∀ n, Continuous (s n) ∧ Followers.SequentialProfile (utility 0) followers id (ρ n) (s n) 0) ∧
    Tendsto (fun n ↦ Followers.realized (markedLaw id (ρ n) (s n))) atTop (𝓝 ν)

theorem moving_limit (x : I) (μ : ProbabilityMeasure I) :
    ContinuousLimit (diagonalAt x μ) := by
  refine ⟨fun n ↦ μ.map (Moving.send x n), fun n ↦ matchAt ∘ Moving.read x n,
    fun n ↦ ⟨continuous_matchAt.comp (Moving.continuous_read x n), Moving.stage x n μ⟩, ?_⟩
  simp_rw [Moving.outcome]
  have hc : Continuous (fun r : I ↦ fun _ : Bool ↦ r) := continuous_pi fun _ ↦ continuous_id
  exact tendsto_map_of_tendsto_ae μ
    (fun n ↦ ((Moving.continuous_send x n).prodMk hc).measurable)
    (continuous_const.prodMk hc).measurable
    (Eventually.of_forall fun r ↦ (Moving.tends x r).prodMk_nhds tendsto_const_nhds)

local instance : CompactSpace Ramp.K := isCompact_iff_compactSpace.mp Ramp.compact

/-- The physical game, compatible limits, and freely chosen continuous
responses give three different predictions for exactly the same target. -/
theorem three_predictions (x : I) :
    ¬ Followers.SequentialLaw (utility 0) followers id (diagonalAt x uniform) 0 ∧
    (diagonalAt x uniform ∈ realization.exactSequentialLimits (utility 0) followers ↔ x = 0) ∧
    ContinuousLimit (diagonalAt x uniform) := by
  have hd : ¬ ∃ r, uniform = diracProba r := fun ⟨r, hr⟩ ↦ uniform_diffuse r hr
  refine ⟨?_, ?_, moving_limit x _⟩
  · rw [zero_utility]
    exact mt (Matching.physical_iff _ _).mp hd
  rw [realization.exact_sequential_limits_eq _ _ (by rw [zero_utility]; exact fun _ _ _ ↦ rfl)
    (fun _ _ _ _ ↦ rfl)]
  exact (split_diagonal_iff x uniform).trans (or_iff_left hd)

end MathEconLib.VanishingSignals.FullInterval
