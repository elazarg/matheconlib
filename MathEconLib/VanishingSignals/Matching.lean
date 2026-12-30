/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.IntervalPlay

/-!
# Quadratic matching as an actual continuation game

Against any opponent lottery the unique best reply is its mean. In
particular every equilibrium is a pure match. This deduction is needed
at unused public signals, including the sender's cheapest deviation.
-/

@[expose] public section

open MeasureTheory Set Topology Filter Function unitInterval MathEconLib.GameTheory
open scoped MathEconLib.VanishingSignals.Dynamic

noncomputable section

namespace MathEconLib.VanishingSignals.Matching

open IntervalPlay

/-- Follower payoffs are minus the square of the difference. -/
def followers (i : Bool) : C(Outcome, ℝ) :=
  ⟨fun w ↦ -((w.2 i : ℝ) - w.2 (!i)) ^ 2, by fun_prop⟩

/-- The sender incurs the same loss and pays a linear signal cost. -/
def utility (κ : ℝ) : C(Outcome, ℝ) :=
  ⟨fun w ↦ followers false w - κ * w.1, by fun_prop⟩

/-- The full public game, with independent mixed responses after every signal. -/
def game (κ : ℝ) := Followers.sender (utility κ) followers

/-- Expected utility against an arbitrary lottery of the other player. -/
def score (μ : ProbabilityMeasure I) (b : I) :=
  ∫ r, -((b : ℝ) - r) ^ 2 ∂(μ : Measure I)

theorem score_eq (μ : ProbabilityMeasure I) (b : I) :
    score μ b = -((b : ℝ) ^ 2) + 2 * b * mean μ -
      ∫ r, (r : ℝ) ^ 2 ∂(μ : Measure I) := by
  have hi : Integrable (fun r : I ↦ (r : ℝ)) (μ : Measure I) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun r : I ↦ (r : ℝ) ^ 2) (μ : Measure I) :=
    (continuous_subtype_val.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (r : I) : -((b : ℝ) - r) ^ 2 = -((b : ℝ) ^ 2) + 2 * b * r - (r : ℝ) ^ 2 := by
    ring
  unfold score
  simp_rw [he]
  have hk : Integrable (fun r : I ↦ -((b : ℝ) ^ 2) + 2 * b * r) (μ : Measure I) :=
    (integrable_const _).add (hi.const_mul _)
  rw [integral_sub hk hj,
    integral_add (integrable_const _) (hi.const_mul _), integral_const_mul,
    integral_const, probReal_univ, one_smul]
  rfl

theorem score_loss (μ : ProbabilityMeasure I) (b : I) :
    score μ (mean μ) - score μ b = ((b : ℝ) - mean μ) ^ 2 := by
  rw [score_eq, score_eq]
  ring

theorem unique_reply (μ : ProbabilityMeasure I) (b : I) :
    score μ (mean μ) ≤ score μ b ↔ b = mean μ := by
  rw [← sub_nonpos, score_loss]
  exact ⟨fun h ↦ Subtype.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm h (sq_nonneg _)))), fun h ↦ by simp [h]⟩

theorem pure_return (x : I) (α : Profile) (i : Bool) (b : I) :
    (Followers.game followers x).pureReturn α i b = score (α (!i)) b := by
  have hc : Continuous (fun r : I ↦ -((b : ℝ) - r) ^ 2) := by fun_prop
  refine Eq.trans ?_ (IntervalPlay.eval α (!i) _ hc)
  apply integral_congr_ae
  filter_upwards with a
  simp [Followers.game, followers]

theorem nash_iff (x : I) (α : Profile) :
    (Followers.game followers x).IsMixedNash α ↔ ∃ r, α = matchAt r := by
  have hi := Followers.integrable followers (x, α)
  constructor
  · intro hn
    have he (i : Bool) : α i = diracProba (mean (α (!i))) := by
      refine hn.eq_dirac_of_unique hi i _ fun b hb ↦ ?_
      rw [pure_return, pure_return] at hb
      exact (unique_reply _ _).mp hb
    refine ⟨mean (α true), funext fun i ↦ ?_⟩
    cases i
    · exact he false
    · have hf : α false = diracProba (mean (α true)) := he false
      have ht : α true = diracProba (mean (α false)) := he true
      rw [hf, mean_dirac] at ht
      exact ht
  · rintro ⟨r, rfl⟩
    apply (StrategicGame.isMixedNash_iff_pure _ _ hi).mpr
    intro i b
    rw [pure_return]
    change score (diracProba r) b ≤ Followers.expected (followers i) (x, matchAt r)
    rw [expected_match, score, show (diracProba r : Measure I) = Measure.dirac r from rfl,
      integral_dirac]
    simpa [followers] using neg_nonpos.mpr (sq_nonneg ((b : ℝ) - r))

theorem regret_zero (κ : ℝ) (z : Mark) :
    (game κ).regret z = 0 ↔ ∃ r, z.2 = matchAt r :=
  (Followers.regret_zero followers z).trans (nash_iff z.1 z.2)

theorem payoff_match (κ : ℝ) (x r : I) : (game κ).payoff (x, matchAt r) = -κ * x := by
  change Followers.expected (utility κ) _ = _
  rw [expected_match]
  simp [utility, followers]

end MathEconLib.VanishingSignals.Matching
