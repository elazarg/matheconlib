/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.ShrinkingInterval
public import MathEconLib.VanishingSignals.MatchingSeparation

/-!
# Strategic entanglement from a shrinking public observation

In the quadratic matching game the two optimal continuation strategies
use the legs of the topological colimit. Every unused signal still has a
specified equilibrium response. The limiting law is implemented on the
split observation space. No independent randomizations at the physical
limit can reproduce the same law.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v

namespace ShrinkingInterval

open unitInterval

open MeasureTheory IntervalPlay Matching splitSpace
open scoped MathEconLib.VanishingSignals.Dynamic

set_option synthInstance.maxSize 512

/-- Both followers play the decoded rank, with a continuous extension to
all signals available to the sender. -/
def response (n : ℕ) : I → Profile := matchAt ∘ Ramp.reply (width n)

theorem follows_decoder (n : ℕ) (x : Signal n) :
    response n (action x) = matchAt (system.topCocone.ι.app n x) := by
  rw [response, comp_apply, reply_eq, decoder_leg]

theorem response_compatible (n m : ℕ) (x : Signal n) :
    response m (action (transfer n m x)) = response n (action x) := by
  rw [follows_decoder, follows_decoder, decoder_leg, decoder_leg, compatible]

/-- There is no plan on the metric colimit with the same behavior. -/
theorem no_descent :
    ¬ ∃ g : Unit → Profile, ∀ n (x : Signal n),
      response n (action x) = g (projection.metricCocone.ι.app n x) := by
  rintro ⟨g, hg⟩
  have he (a : I) : matchAt a = g () := by
    have h := hg 0 (send 0 a)
    rw [follows_decoder, decoder_leg, decode_send] at h
    exact h
  have hc := congrArg (fun s : Profile ↦ mean (s false)) ((he 0).trans (he 1).symm)
  simp [matchAt, mean_dirac] at hc

/-- The game tests the entire response, including at unused signals. -/
theorem stage_play (μ : ProbabilityMeasure I) (n : ℕ) :
    Continuous (response n) ∧
    marks μ (width n) = (μ.map (fun u ↦ action (send n u))).map (fun x ↦ (x, response n x)) ∧
    (∀ x, (game 0).model.loss (marks μ (width n)) (x, response n x) = 0) ∧
    (game 0).model.Implements id (marks μ (width n)) 0 := by
  have h := continuous_plan (κ := 0) le_rfl μ (width_pos n)
  refine ⟨h.1, ?_, ?_, by simpa using h.2.1⟩
  · have he : (fun u ↦ action (send n u)) = fun u ↦ width n * u := rfl
    rw [he]
    apply ProbabilityMeasure.toMeasure_injective
    rw [marks, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map, Measure.map_map
        (show Measurable (fun x ↦ (x, response n x)) from measurable_id.prodMk h.1.measurable)
        (show Measurable (fun u ↦ width n * u) from
          (continuous_const.mul continuous_id).measurable)]
    congr 1
    funext u
    simp [response, Ramp.reply_mul (width_pos n)]
  intro x
  simp [response, Matching.loss]

/-- Use the surviving label at physical zero. At other signals the
response is the match at one. The two rules agree at the seam. -/
theorem split_play_priced {κ : ℝ} (hk : 0 ≤ κ) (μ : ProbabilityMeasure I) :
    (game κ).model.Implements (physical (0 : I) (1 : I)) (marks μ 0) 0 := by
  let s (z : Ramp.K) := matchAt z.val.2
  have hs : Measurable s := continuous_matchAt.measurable.comp measurable_subtype_coe.snd
  refine ⟨mem_univ _, μ.map (fiber (0 : I) (1 : I)), s, hs, ?_, fun z ↦ ?_⟩
  · apply ProbabilityMeasure.toMeasure_injective
    rw [marks, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map, Measure.map_map
        ((measurable_physical _ _).prodMk hs) (measurable_fiber _ _)]
    congr 1
    funext u
    rw [zero_mul]
    rfl
  rw [show s z = matchAt z.val.2 from rfl, Matching.loss, max_le_iff]
  exact ⟨le_rfl, by
    simpa using neg_nonpos.mpr (mul_nonneg hk (physical (0 : I) (1 : I) z).property.1)⟩

theorem split_play (μ : ProbabilityMeasure I) :
    (game 0).model.Implements (physical (0 : I) (1 : I)) (marks μ 0) 0 :=
  split_play_priced le_rfl μ

theorem play_limit (μ : ProbabilityMeasure I) :
    Tendsto (fun n ↦ Followers.realized (marks μ (width n))) atTop (𝓝 (actions μ 0)) := by
  have ht : Tendsto width atTop (𝓝 (0 : I)) := tendsto_subtype_rng.mpr width_zero
  simp_rw [realized_marks]
  have hc : Continuous (fun r : I ↦ fun _ : Bool ↦ r) := continuous_pi fun _ ↦ continuous_id
  apply tendsto_map_of_tendsto_ae μ
    (fun _ ↦ ((continuous_const.mul continuous_id).prodMk hc).measurable)
    ((continuous_const.mul continuous_id).prodMk hc).measurable
  filter_upwards with r
  exact (ht.mul tendsto_const_nhds).prodMk_nhds tendsto_const_nhds

/-- The shrinking-interval answer for the original continuous game.
The decoder is compatible, each profile is exact, and the weak limit is
the uniform diagonal at physical zero. Neither a new product law nor any
other equilibrium using only the physical observation can implement it. -/
theorem strategic_entanglement :
    Nonempty (IsColimit system.topCocone) ∧ Nonempty (IsColimit projection.metricCocone) ∧
    ¬ PreservesColimit system.diagram (forget₂ MetCat TopCat) ∧
    (∀ n m (x : Signal n), response m (action (transfer n m x)) = response n (action x)) ∧
    (∀ n, (game 0).model.Implements id (marks uniform (width n)) 0) ∧
    Tendsto (fun n ↦ Followers.realized (marks uniform (width n))) atTop
      (𝓝 (actions uniform 0)) ∧
    (game 0).model.Implements (physical (0 : I) (1 : I)) (marks uniform 0) 0 ∧
    (¬ ∃ α : Profile, actions uniform 0 = (diracProba (0 : I)).prod (ProbabilityMeasure.pi α)) ∧
    ¬ Followers.Implements (utility 0) followers (actions uniform 0) := by
  have hn : ¬ ∃ r, uniform = diracProba r := fun ⟨r, hr⟩ ↦ uniform_diffuse r hr
  exact ⟨⟨system.topColimit⟩, ⟨projection.metricColimit⟩, not_preserved, response_compatible,
    fun n ↦ (stage_play uniform n).2.2.2, play_limit _, split_play _,
    mt (product_iff _).mp hn, mt (implements_iff le_rfl _).mp hn⟩

end ShrinkingInterval

end MathEconLib.VanishingSignals
