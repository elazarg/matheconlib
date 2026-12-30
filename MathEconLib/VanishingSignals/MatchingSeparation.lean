/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.MatchingLaws
public import MathEconLib.ForMathlib.MeasureTheory.IndependentAgreement

/-!
# A strict separation for actual action laws

Positive signal cost forces a deterministic match at zero in every
exact public equilibrium and in every exact limit. With zero cost the
same conclusion holds if the actual signal is fixed at zero. In both
games every diagonal lottery is a limit of continuous response plans.
-/

@[expose] public section

open MeasureTheory Set Topology Filter Function unitInterval MathEconLib.GameTheory
open scoped MathEconLib.VanishingSignals.Dynamic

noncomputable section

namespace MathEconLib.VanishingSignals.Matching

open IntervalPlay

set_option synthInstance.maxSize 512

variable {κ : ℝ} {ν : ProbabilityMeasure Mark}

theorem deter_zero {v : ℝ} (h : (game κ).Deters v) : 0 ≤ v := by
  obtain ⟨α, hα, hle⟩ := h 0
  obtain ⟨r, hr⟩ := (regret_zero κ _).mp hα
  change α = _ at hr
  rw [hr, payoff_match] at hle
  simpa using hle

theorem deterministic (h : (game κ).model.Implements id ν 0)
    (hx : 0 < κ ∨ ν.map Prod.fst = diracProba 0) :
    ∃ r, ν = diracProba (0, matchAt r) := by
  obtain ⟨v, s, hv, he⟩ := Sender.exact_graph h
  have hn := deter_zero hv
  have hz : ∀ᵐ z ∂(ν : Measure Mark), z.1 = 0 := by
    rcases hx with hk | hx
    · filter_upwards [he] with z hz
      obtain ⟨r, hr⟩ := (regret_zero κ _).mp hz.2.1
      have hu : 0 ≤ (game κ).payoff (z.1, z.2) := hn.trans_eq hz.2.2.symm
      rw [hr, payoff_match, neg_mul, neg_nonneg] at hu
      exact Subtype.ext (le_antisymm (nonpos_of_mul_nonpos_right hu hk) z.1.2.1)
    · apply ae_of_ae_map (p := fun x ↦ x = 0) measurable_fst.aemeasurable
      rw [← ProbabilityMeasure.toMeasure_map, hx]
      exact ae_eq_dirac id
  obtain ⟨w, hw, hw'⟩ := (he.and hz).exists
  obtain ⟨r, hr⟩ := (regret_zero κ _).mp hw.2.1
  have hs : s 0 = matchAt r := by rw [← hw', ← hw.1, hr]
  have ha : id =ᵐ[(ν : Measure Mark)] fun _ ↦ ((0 : I), matchAt r) := by
    filter_upwards [he, hz] with z hz h0
    exact Prod.ext h0 (hz.1.trans ((congrArg s h0).trans hs))
  have hm := Measure.map_congr (mβ := inferInstance) ha
  rw [Measure.map_id, Measure.map_const, measure_univ, one_smul] at hm
  exact ⟨r, ProbabilityMeasure.toMeasure_injective hm⟩

theorem implements_match (hk : 0 ≤ κ) (r : I) :
    (game κ).model.Implements id (diracProba (0, matchAt r)) 0 := by
  refine ⟨mem_univ _, diracProba (0 : I), fun _ ↦ matchAt r, measurable_const, ?_, fun x ↦ ?_⟩
  · apply ProbabilityMeasure.toMeasure_injective
    change Measure.dirac _ = Measure.map _ (Measure.dirac (0 : I))
    rw [Measure.map_dirac]
    rfl
  · rw [Sender.loss_iff]
    refine ⟨(regret_zero κ _).mpr ⟨_, rfl⟩, ?_⟩
    rw [Sender.value, show (diracProba ((0 : I), matchAt r) : Measure Mark) =
      Measure.dirac (0, matchAt r) from rfl, integral_dirac, payoff_match, payoff_match]
    simpa using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) x.2.1

/-- Positive cost forces a point mass in the limit as well. -/
theorem exact_iff (hk : 0 < κ) :
    (game κ).ExactLimit ν ↔ ∃ r, ν = diracProba (0, matchAt r) := by
  constructor
  · rintro ⟨μ, ht, h⟩
    have hc : Continuous (fun r ↦ diracProba ((0 : I), matchAt r)) :=
      continuous_diracProba.comp (continuous_const.prodMk continuous_matchAt)
    obtain ⟨r, hr⟩ := (isCompact_range hc).isClosed.mem_of_tendsto ht
      (Eventually.of_forall fun n ↦ by
        obtain ⟨r, hr⟩ := deterministic (h n) (.inl hk)
        exact ⟨r, hr.symm⟩)
    exact ⟨r, hr.symm⟩
  · rintro ⟨r, rfl⟩
    exact ⟨_, tendsto_const_nhds, fun n ↦ implements_match hk.le r⟩

theorem realized_match (r : I) :
    Followers.realized (diracProba ((0 : I), matchAt r)) =
      diracProba ((0 : I), fun _ ↦ r) := by
  rw [Followers.realized_dirac]
  apply ProbabilityMeasure.toMeasure_injective
  rw [Followers.draw, ProbabilityMeasure.toMeasure_prod]
  change (Measure.dirac (0 : I)).prod (ProbabilityMeasure.pi (matchAt r) :
    Measure (Bool → I)) = Measure.dirac _
  rw [pi_matchAt, Measure.dirac_prod, Measure.map_dirac]

theorem marginalized (μ : ProbabilityMeasure I) (a : I) (i : Bool) :
    (actions μ a).map (fun w ↦ w.2 i) = μ := by
  have hc : Continuous (fun r : I ↦ (a * r, fun _ : Bool ↦ r)) :=
    (continuous_const.mul continuous_id).prodMk (continuous_pi fun _ ↦ continuous_id)
  apply ProbabilityMeasure.toMeasure_injective
  rw [actions, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (show Measurable (fun w : Outcome ↦ w.2 i) from
      (measurable_pi_apply i).comp measurable_snd) hc.measurable]
  exact Measure.map_id

theorem fixed (μ : ProbabilityMeasure I) :
    (actions μ 0).map Prod.fst = diracProba (0 : I) := by
  have hc : Continuous (fun r : I ↦ ((0 : I) * r, fun _ : Bool ↦ r)) :=
    (continuous_const.mul continuous_id).prodMk (continuous_pi fun _ ↦ continuous_id)
  apply ProbabilityMeasure.toMeasure_injective
  rw [actions, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_fst hc.measurable]
  simp only [comp_def, zero_mul, Measure.map_const, measure_univ, one_smul]
  rfl

private theorem read_rank {μ : ProbabilityMeasure I} {r : I}
    (he : actions μ 0 = diracProba ((0 : I), fun _ ↦ r)) : μ = diracProba r := by
  rw [← marginalized μ 0 false, he]
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map _ (Measure.dirac _) = _
  rw [Measure.map_dirac]
  rfl

theorem diagonal_dirac (r : I) :
    actions (diracProba r) 0 = diracProba ((0 : I), fun _ ↦ r) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map _ (Measure.dirac r) = _
  rw [Measure.map_dirac]
  simp only [zero_mul]
  rfl

/-- If one must implement the outcome exactly, the limiting public
observation by itself permits only deterministic matches. -/
theorem implements_iff (hk : 0 ≤ κ) (μ : ProbabilityMeasure I) :
    Followers.Implements (utility κ) followers (actions μ 0) ↔ ∃ r, μ = diracProba r := by
  constructor
  · rintro ⟨ν, h, hr⟩
    have hx : ν.map Prod.fst = diracProba (0 : I) := by
      rw [← Followers.realized_signal, hr, fixed]
    obtain ⟨r, rfl⟩ := deterministic (κ := κ) h (.inr hx)
    exact ⟨r, read_rank (hr.symm.trans (realized_match r))⟩
  · rintro ⟨r, rfl⟩
    exact ⟨_, implements_match hk r, (realized_match r).trans (diagonal_dirac r).symm⟩

/-- Diagonal actions at a constant signal are independent exactly for point masses. -/
theorem product_iff (μ : ProbabilityMeasure I) :
    (∃ α : Profile, actions μ 0 = (diracProba (0 : I)).prod (ProbabilityMeasure.pi α)) ↔
      ∃ r, μ = diracProba r := by
  constructor
  · rintro ⟨α, hα⟩
    let m := (ProbabilityMeasure.pi α : Measure (Bool → I))
    let both (r : I) (_ : Bool) := r
    have he : m = (μ : Measure I).map both := by
      have h := congrArg (fun ν : ProbabilityMeasure Outcome ↦
        (ν : Measure Outcome).map Prod.snd) hα
      have hc : Continuous (fun r : I ↦ ((0 : I) * r, fun _ : Bool ↦ r)) :=
        (continuous_const.mul continuous_id).prodMk (continuous_pi fun _ ↦ continuous_id)
      simp only [actions, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
        Measure.map_map measurable_snd hc.measurable, Measure.map_snd_prod,
        measure_univ, one_smul] at h
      exact h.symm
    have ha : (fun w ↦ w false) =ᵐ[m] (fun w ↦ w true) := by
      rw [he]
      have hm : Measurable both := Measurable.of_eval fun _ ↦ measurable_id
      exact (ae_map_iff hm.aemeasurable
        (measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _))).mpr
        (Eventually.of_forall fun _ ↦ rfl)
    have hi := (ProbabilityTheory.iIndepFun_pi (μ := fun i ↦ (α i : Measure I))
      (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)).indepFun Bool.false_ne_true
    obtain ⟨r, hr⟩ := hi.constant_of_agreement (measurable_pi_apply _) (measurable_pi_apply _) ha
    refine ⟨r, ProbabilityMeasure.toMeasure_injective ?_⟩
    change (fun w ↦ w false) =ᵐ[m] (fun _ ↦ r) at hr
    rw [he] at hr
    have hm : Measurable both := Measurable.of_eval fun _ ↦ measurable_id
    have hc : id =ᵐ[(μ : Measure I)] fun _ ↦ r := ae_of_ae_map hm.aemeasurable hr
    have hm' := Measure.map_congr (mβ := inferInstance) hc
    rw [Measure.map_id, Measure.map_const, measure_univ, one_smul] at hm'
    exact hm'
  rintro ⟨r, rfl⟩
  exact ⟨matchAt r, (diagonal_dirac r).trans (realized_match r).symm |>.trans
    (Followers.realized_dirac _)⟩

/-- The full distinction persists after forgetting all mixed-strategy
marks. With positive cost the exact projected limit set shrinks
to deterministic matches. -/
theorem exact_actions_iff (hk : 0 ≤ κ) (μ : ProbabilityMeasure I) :
    (∃ ν : ℕ → ProbabilityMeasure Mark,
      Tendsto (Followers.realized ∘ ν) atTop (𝓝 (actions μ 0)) ∧
      ∀ n, (game κ).model.Implements id (ν n) 0) ↔
    κ = 0 ∨ ∃ r, μ = diracProba r := by
  constructor
  · rintro ⟨ν, ht, h⟩
    rcases hk.eq_or_lt with he | hp
    · exact Or.inl he.symm
    obtain ⟨ρ, _, φ, hφ, hρ⟩ := isCompact_univ.tendsto_subseq (fun n ↦ mem_univ (ν n))
    have he := tendsto_nhds_unique ((Followers.continuous_realized.tendsto ρ).comp hρ)
      (ht.comp hφ.tendsto_atTop)
    obtain ⟨r, rfl⟩ := (exact_iff hp (ν := ρ)).mp ⟨ν ∘ φ, hρ, fun n ↦ h _⟩
    exact Or.inr ⟨r, read_rank (he.symm.trans (realized_match r))⟩
  · rintro (rfl | h)
    · obtain ⟨ν, ht, he⟩ := exact_free μ
      rw [← realized_marks]
      exact ⟨ν, (Followers.continuous_realized.tendsto _).comp ht, he⟩
    · obtain ⟨ν, he, hr⟩ := (implements_iff hk μ).mpr h
      rw [← hr]
      exact ⟨fun _ ↦ ν, tendsto_const_nhds, fun _ ↦ he⟩

theorem uniform_diffuse (r : I) : uniform ≠ diracProba r := by
  intro h
  have he := congrArg (fun ν : ProbabilityMeasure I ↦ (ν : Measure I) {r}) h
  change (volume : Measure I) {r} = Measure.dirac r {r} at he
  simp at he

end MathEconLib.VanishingSignals.Matching
