/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.CrediblePayoffs

/-!
# A sharp failure of interchange at zero regret

Every strictly positive tolerance gives a functor preserving the game
colimit. At zero tolerance preservation holds iff the signal price
is zero. With a positive price the comparison picks out exactly those
profiles whose rank lottery is concentrated at zero. This differs from
physical play, which can produce *any* constant pair of matching actions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter MeasureTheory

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v w

namespace ShrinkingInterval

open unitInterval IntervalPlay Matching PublicModel
open scoped Rescaling.StageBorel MathEconLib.VanishingSignals.Dynamic

set_option synthInstance.maxSize 1024

namespace Price

open PublicGame

variable {κ ε : ℝ}

/-- All apex profiles pass the follower tests, irrespective of the price. -/
lemma apex_regret (p : (decreasing κ).cocone.pt.Profile ε) (a : I) :
    Followers.regret followers (0, p.plan a) ≤ ε :=
  (le_max_left _ _).trans (p.plays.2.2 a)

/-- A profile comes from some finite stage exactly when its expected
price fits within the tolerance at that width. -/
theorem attained_iff_width (hk : 0 ≤ κ) (p : (decreasing κ).cocone.pt.Profile ε) :
    Attained (decreasing κ).cocone p ↔
      ∃ n, (width n : ℝ) * (κ * mean p.lottery) ≤ ε := by
  rw [(decreasing κ).attained_iff]
  refine exists_congr fun i ↦ ?_
  let μ : ProbabilityMeasure I := p.lottery
  let s : I → IntervalPlay.Profile := p.plan
  exact (plays_iff hk (width i) μ s).trans
    ⟨fun h ↦ h.2.2, fun h ↦ ⟨p.plays.1, apex_regret p, h⟩⟩

/-- Exact image of the canonical comparison at any nonnegative price. -/
theorem attained_iff (hk : 0 ≤ κ) (p : (decreasing κ).cocone.pt.Profile ε) :
    Attained (decreasing κ).cocone p ↔
      0 < ε ∨ κ = 0 ∨ p.lottery = diracProba (0 : I) := by
  have he : 0 ≤ ε := (Followers.nonneg followers _).trans (apex_regret p 0)
  rw [attained_iff_width hk]
  let μ : ProbabilityMeasure I := p.lottery
  constructor
  · rintro ⟨n, hn⟩
    rcases he.eq_or_lt with rfl | hε
    · right
      have hz : κ * (mean μ : ℝ) = 0 :=
        le_antisymm ((mul_le_mul_iff_right₀ (width_pos n)).mp (hn.trans_eq (mul_zero _).symm))
          (mul_nonneg hk (mean μ).property.1)
      exact (mul_eq_zero.mp hz).imp_right (mean_zero_iff μ).mp
    exact Or.inl hε
  rintro (hε | hκ | hμ)
  · have ht : Tendsto (fun n ↦ (width n : ℝ) * (κ * mean μ)) atTop (𝓝 0) := by
      simpa using width_zero.mul_const (κ * (mean μ : ℝ))
    exact ((ht.eventually (gt_mem_nhds hε)).mono fun _ h ↦ h.le).exists
  · exact ⟨0, by simpa [hκ] using he⟩
  have hm := (mean_zero_iff μ).mpr hμ
  exact ⟨0, by change (width 0 : ℝ) * (κ * mean μ) ≤ ε; rwa [hm, mul_zero, mul_zero]⟩

/-- Any rank law can be matched perfectly in the limiting game. -/
def matchProfile (hk : 0 ≤ κ) (μ : ProbabilityMeasure I) :
    (decreasing κ).cocone.pt.Profile 0 where
  lottery := μ
  plan := matchAt
  plays := by
    have he : (fun a : I ↦ (0 : I) * a) = (fun _ ↦ 0) := funext fun a ↦ zero_mul _
    have h := plays_iff (ε := 0) hk 0 μ matchAt
    rw [he] at h
    apply h.mpr
    refine ⟨continuous_matchAt.measurable, fun a ↦ ?_, by simp⟩
    exact ((regret_zero κ (0, matchAt a)).mpr ⟨a, rfl⟩).le

/-- Every tolerance strictly above zero works. At zero, preservation
is equivalent to absence of a signal price. -/
theorem preserves_iff (hk : 0 ≤ κ) (he : 0 ≤ ε) :
    PreservesColimit (decreasing κ).games (equilibria ε) ↔ 0 < ε ∨ κ = 0 := by
  rw [PublicGame.preserves_iff (decreasing κ).gameColimit]
  refine ⟨fun hall ↦ ?_, fun h p ↦ (attained_iff hk p).mpr
    (h.imp_right fun hκ ↦ Or.inl hκ)⟩
  rcases (attained_iff hk _).mp (hall ((matchProfile hk uniform).relax he)) with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  exact (uniform_diffuse 0 h).elim

/-- The natural interchange map is always injective, and it is an
isomorphism precisely at positive tolerance or at zero price. -/
theorem interchange_iff (hk : 0 ≤ κ) (he : 0 ≤ ε) :
    IsIso (colimitLimToLimitColim (regretDiagram (decreasing κ).games ε)) ↔
      0 < ε ∨ κ = 0 :=
  (((decreasing κ).approximable ε).interchange_iff
    (decreasing κ).gameColimit).trans (preserves_iff hk he)

/-- All positive-regret functors preserve this colimit, but the exact
functor does not. This is a failure to interchange a filtered colimit
of scales with an inverse limit over accuracies. -/
theorem strict (hk : 0 < κ) :
    Nonempty (IsColimit (decreasing κ).cocone) ∧
    PreservesColimit (decreasing κ).games observations ∧
    (∀ ε > 0, PreservesColimit (decreasing κ).games (equilibria ε)) ∧
    ¬ PreservesColimit (decreasing κ).games (equilibria 0) ∧
    Injective (colimitLimToLimitColim (regretDiagram (decreasing κ).games 0)) ∧
    ¬ Surjective (colimitLimToLimitColim (regretDiagram (decreasing κ).games 0)) := by
  have hi := ((decreasing κ).approximable 0).interchange_injective
  have he : ¬ ((0 : ℝ) < 0 ∨ κ = 0) := not_or.mpr ⟨lt_irrefl _, hk.ne'⟩
  exact ⟨⟨(decreasing κ).gameColimit⟩, (decreasing κ).preserves_observations,
    fun ε hε ↦ (preserves_iff hk.le hε.le).mpr (.inl hε),
    mt (preserves_iff hk.le le_rfl).mp he, hi,
    fun hs ↦ he ((interchange_iff hk.le le_rfl).mp
      ((isIso_iff_bijective _).mpr ⟨hi, hs⟩))⟩

end Price

end ShrinkingInterval

end MathEconLib.VanishingSignals
