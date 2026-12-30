/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.FreeColimit
public import MathEconLib.VanishingSignals.RankProfiles

/-!
# The decoder strategy is transported by the equilibrium functor

On the full action intervals take the actual equilibrium with signal
`U/(n+2)` and response `min ((n+2)*x) 1`. Its image along every game
colimit leg is exactly the same strategy on the split interval,
including the response at every unused observation.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter MeasureTheory

namespace MathEconLib.VanishingSignals.FullInterval

open unitInterval Ramp splitSpace IntervalPlay Matching PublicModel
open scoped Rescaling.StageBorel MathEconLib.VanishingSignals.Dynamic

set_option synthInstance.maxSize 1024

local instance : CompactSpace K := isCompact_iff_compactSpace.mp Ramp.compact

variable (μ : ProbabilityMeasure I)

theorem matching_plays {Y : Type*} [MeasurableSpace Y]
    {q r : Y → I} (hq : Measurable q) (hr : Measurable r) (ρ : ProbabilityMeasure Y) :
    (game 0).model.Plays q ρ (matchAt ∘ r) 0 := by
  rw [rank_profile_iff hq (game 0) 0 (fun x α ↦ regret_zero 0 (x, α))
    (by intro y a; simp [payoff_match])]
  exact ⟨⟨r, hr, rfl⟩, by simp⟩

/-- On the observation colimit the sender uses the vertical arm with
rank law `μ`. Both followers play the rank after every observation. -/
def decoderLimit : costless.cocone.pt.Profile 0 where
  lottery := μ.map (fiber (0 : I) (1 : I))
  plan z := matchAt z.val.2
  plays := matching_plays (measurable_physical _ _) measurable_subtype_coe.snd _

/-- The equilibrium on the full action interval, including all deviations. -/
def decoderAt (n : ℕ) : (costless.games.obj n).Profile 0 where
  lottery := (decoderLimit μ).lottery.map (system.code n)
  plan := (decoderLimit μ).plan ∘ (system.code n).symm
  plays := matching_plays (realization.measurable n)
    (measurable_subtype_coe.snd.comp (system.code n).symm.measurable) _

/-- In the original units the sender chooses exactly the scaled rank. -/
theorem physical_lottery (n : ℕ) :
    (decoderAt μ n).lottery.map (action n) = μ.map (fun r ↦ width n * r) := by
  change ((μ.map (fiber (0 : I) (1 : I))).map (system.code n)).map (action n) = _
  erw [PublicGame.map_comp (realization.measurable n) (system.code n).measurable,
    PublicGame.map_comp ((realization.measurable n).comp (system.code n).measurable)
      (measurable_fiber _ _)]
  exact congrArg μ.map (funext fun r ↦ (action_chart n _).trans (encode_fiber _ _))

/-- The behavioral response is exactly the continuous capped decoder. -/
theorem physical_plan (n : ℕ) (x : Stage n) :
    (decoderAt μ n).plan x = matchAt (reply (width n) (action n x)) :=
  congrArg matchAt (reply_leg n x).symm

/-- The comparison from the colimit of equilibria sends the class
of these profiles to this particular sequential profile, on and off path. -/
theorem transport_decoder (n : ℕ) :
    (PublicGame.equilibria 0).map (costless.cocone.ι.app n) (decoderAt μ n) =
      decoderLimit μ := by
  apply PublicGame.Profile.ext
  · change ((decoderLimit μ).lottery.map (system.code n)).map (system.code n).symm = _
    erw [PublicGame.map_comp (system.code n).symm.measurable (system.code n).measurable,
      (system.code n).symm_comp_self, PublicGame.map_id]
  funext z
  exact congrArg (decoderLimit μ).plan ((system.code n).symm_apply_apply z)

theorem compatible_decoder {i j : ℕ} (h : i ≤ j) :
    (PublicGame.equilibria 0).map (costless.games.map (homOfLE h)) (decoderAt μ i) =
      decoderAt μ j := by
  apply PublicGame.Profile.transport_injective (costless.cocone.ι.app j)
  have e := ConcreteCategory.congr_hom
    (((PublicGame.equilibria 0).mapCocone costless.cocone).w (homOfLE h)) (decoderAt μ i)
  exact e.trans ((transport_decoder μ i).trans (transport_decoder μ j).symm)

theorem decoder_outcome : costless.outcome (decoderLimit μ) = actions μ 0 := by
  refine Eq.trans (realized_ranked (measurable_physical (0 : I) (1 : I))
    measurable_subtype_coe.snd (μ.map (fiber (0 : I) (1 : I)))) ?_
  erw [PublicGame.map_comp ((measurable_physical _ _).prodMk
    (Measurable.of_eval fun _ ↦ measurable_subtype_coe.snd)) (measurable_fiber _ _)]
  simp [actions, Function.comp_def, physical, fiber]

/-- Realized law of the decoder equilibrium at scale `n`. -/
theorem decoder_stage_law (n : ℕ) :
    Followers.realized (markedLaw (realization.action n) (decoderAt μ n).lottery
      (decoderAt μ n).plan) = actions μ (width n) := by
  let ρ := μ.map (fiber (0 : I) (1 : I))
  let s (z : K) := matchAt z.val.2
  have hs : Measurable s := continuous_matchAt.measurable.comp measurable_subtype_coe.snd
  have h := marked_reindex (system.code n).toMeasurableEquiv (realization.measurable n) hs ρ
  refine (congrArg Followers.realized h).trans ?_
  rw [← realized_marks]
  congr 1
  unfold markedLaw ρ
  erw [PublicGame.map_comp (((realization.measurable n).comp (system.code n).measurable).prodMk hs)
    (measurable_fiber _ _)]
  exact congrArg μ.map (funext fun r ↦
    Prod.ext ((action_chart n (fiber 0 1 r)).trans (encode_fiber _ _)) rfl)

/-- The original example. The same compatible exact profiles give
the weak limit and transport to an equilibrium with that realized law.
No physical strategy profile with independent draws reproduces it. -/
theorem uniform_decoder :
    (∀ n, Followers.SequentialProfile (utility 0) followers (realization.action n)
      (decoderAt uniform n).lottery (decoderAt uniform n).plan 0) ∧
    (∀ n, (PublicGame.equilibria 0).map (costless.cocone.ι.app n)
      (decoderAt uniform n) = decoderLimit uniform) ∧
    Tendsto (fun n ↦ actions uniform (width n)) atTop
      (𝓝 (costless.outcome (decoderLimit uniform))) ∧
    costless.outcome (decoderLimit uniform) = actions uniform 0 ∧
    ¬ Followers.ConditionalProduct (costless.outcome (decoderLimit uniform)) := by
  refine ⟨fun n ↦ costless.stage_profile n _, transport_decoder _, ?_,
    decoder_outcome _, ?_⟩
  · have ht := costless.tendsto_outcome (decoderLimit uniform)
    exact ht.congr (fun n ↦ decoder_stage_law uniform n)
  rw [decoder_outcome, Followers.conditionalProduct_fixed (fixed uniform), product_iff]
  exact fun ⟨r, hr⟩ ↦ uniform_diffuse r hr

end MathEconLib.VanishingSignals.FullInterval
