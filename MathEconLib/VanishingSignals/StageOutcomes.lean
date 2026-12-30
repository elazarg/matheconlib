/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.PairEquilibrium

/-!
# Reading the stage equilibrium laws through the colimit legs

The sender can start at any stage and push a lottery forward
along arrows out of it. A compatible decoder makes these laws agree
in the metric colimit coordinates. Converging physical evaluations
give weak convergence to that same law.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

universe u v w

namespace MathEconLib.VanishingSignals.Observation

open MeasureTheory TopologicalSpace unitInterval IntervalPlay Matching
open scoped Rescaling.StageBorel MathEconLib.VanishingSignals.Dynamic

set_option synthInstance.maxSize 1024

variable {J : Type v} [Category.{w} J] {F : J ⥤ MetCat.{u}} {m : Cocone F}
    {t : Cocone (F ⋙ forget₂ MetCat TopCat)}
    {i j : J} {X : Type*} [MeasurableSpace X]

namespace Decoder

/-- Actual joint actions when the sender's move is reported using
a specified physical coordinate. -/
def report (s : Decoder F) (e : F.obj i → X) (ρ : ProbabilityMeasure (F.obj i)) :=
  Followers.realized (ranked e (s.read i) ρ)

/-- Sender lotteries and responses have opposite variance. Their
effects on the realized actions cancel under transport. -/
theorem report_map (s : Decoder F) (f : i ⟶ j)
    {e : F.obj j → X} (he : Measurable e) (ρ : ProbabilityMeasure (F.obj i)) :
    s.report e (ρ.map (F.map f)) = s.report (e ∘ F.map f) ρ := by
  unfold report
  congr 1
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ranked, ProbabilityMeasure.toMeasure_map]
  have hs := continuous_matchAt.measurable.comp (s.continuous j).measurable
  rw [Measure.map_map (he.prodMk hs) (ConcreteCategory.hom (F.map f)).continuous.measurable]
  simp only [comp_def, compatible]

/-- The two laws agree exactly in the coordinates of a metric cocone. -/
theorem report_leg (s : Decoder F) (m : Cocone F) (f : i ⟶ j)
    (ρ : ProbabilityMeasure (F.obj i)) :
    s.report (m.ι.app j) (ρ.map (F.map f)) = s.report (m.ι.app i) ρ := by
  rw [s.report_map f (ConcreteCategory.hom (m.ι.app j)).continuous.measurable]
  have he : (fun a : F.obj j ↦ m.ι.app j a) ∘ F.map f = (fun a : F.obj i ↦ m.ι.app i a) :=
    funext fun a ↦ ConcreteCategory.congr_hom (m.w f) a
  exact congrArg (fun g ↦ s.report g ρ) he

variable [MetricSpace X] [CompactSpace X] [BorelSpace X]

theorem report_profile (s : Decoder F) [SeparableSpace (F.obj i)]
    {e : F.obj i → X} (he : Measurable e) (ρ : ProbabilityMeasure (F.obj i)) :
    Followers.SequentialProfile (overPayoff X false) (overPayoff X)
      e ρ (matchAt ∘ s.read i) 0 :=
  (Followers.profile_iff _ _ he).mpr
    ((free_profile_iff he).mpr ⟨_, (s.continuous i).measurable, rfl⟩)

/-- A weak limit in physical coordinates uses an extra hypothesis
about those coordinates. Only the initial stage is a common domain. -/
theorem tendsto_report (s : Decoder F) {B : Type*} {l : Filter B} {k : B → J}
    (f : ∀ b, i ⟶ k b) {e : ∀ b, F.obj (k b) → X} (he : ∀ b, Measurable (e b))
    {p : F.obj i → X} (hp : Measurable p)
    (h : TendstoUniformly (fun b ↦ e b ∘ F.map (f b)) p l)
    (ρ : ProbabilityMeasure (F.obj i)) :
    Tendsto (fun b ↦ s.report (e b) (ρ.map (F.map (f b)))) l (𝓝 (s.report p ρ)) := by
  have hf (b : B) : Measurable (e b ∘ F.map (f b)) :=
    (he b).comp (ConcreteCategory.hom (F.map (f b))).continuous.measurable
  have ht := PublicModel.tendsto_markedLaw hf hp h ρ
    (continuous_matchAt.measurable.comp (s.continuous i).measurable)
  simp_rw [s.report_map _ (he _)]
  exact (Followers.continuous_realized.tendsto _).comp ht

end Decoder

variable (ht : IsColimit t) (hm : IsColimit m)

/-- Topological leg with the underlying stage as domain. -/
def labelLeg (t : Cocone (F ⋙ forget₂ MetCat TopCat)) (i : J) (a : F.obj i) : t.pt :=
  t.ι.app i a

/-- Physical coordinate given by the leg of a metric cocone. -/
def metricLeg (m : Cocone F) (i : J) (a : F.obj i) : m.pt := m.ι.app i a

private theorem measurable_label_leg (t : Cocone (F ⋙ forget₂ MetCat TopCat))
    [MeasurableSpace t.pt] [BorelSpace t.pt] (i : J) : Measurable (labelLeg t i) :=
  (show Continuous (labelLeg t i) from (t.ι.app i).hom.continuous).measurable

section ObservationLaw

variable [MeasurableSpace t.pt] [BorelSpace t.pt] [CompactSpace t.pt]

include hm in
/-- Transport to the observation colimit and evaluate there, or
evaluate at the stage using the metric leg. Both give the same law. -/
theorem Decoder.joint_leg (s : Decoder F) (i : J) (ρ : ProbabilityMeasure (F.obj i)) :
    s.joint ht m (ρ.map (labelLeg t i)) = s.report (metricLeg m i) ρ := by
  have := compact_metric ht hm
  have hs : Measurable (fun a : t.pt ↦ fun _ : Bool ↦ s.plan ht a) :=
    Measurable.of_eval fun _ ↦ (s.plan ht).continuous.measurable
  have hi : Measurable (metricLeg m i) :=
    (ConcreteCategory.hom (m.ι.app i)).continuous.measurable
  rw [Decoder.report, realized_ranked hi (s.continuous i).measurable]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [Decoder.joint, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map ((measurable_physical ht).prodMk hs) (measurable_label_leg t i)]
  congr 1
  funext a
  exact Prod.ext (physical_leg ht i a) (funext fun _ ↦ s.plan_leg ht i a)

end ObservationLaw

private theorem map_pair {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass Z] {f : Y → Z}
    (hf : Measurable f) (a b : Y) :
    (pairLaw a b).map f = pairLaw (f a) (f b) := by
  have h (z : Y) : (diracProba z).map f = diracProba (f z) :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_dirac z)
  rw [pairLaw, mix_map _ _ _ hf, h, h]
  rfl

variable [IsFilteredOrEmpty J] [CompactSpace t.pt] [T2Space t.pt]

include ht hm in
/-- A test involving only stage lotteries, stage decoders and the
metric cocone. No separability of the topological colimit is needed. -/
theorem preserves_iff_stage_pairs :
    PreservesColimit F (forget₂ MetCat TopCat) ↔
      ∀ (s : Decoder F) (i : J) (a b : F.obj i),
        Followers.SequentialLaw (overPayoff m.pt false) (overPayoff m.pt)
          id (s.report (metricLeg m i) (pairLaw a b)) 0 := by
  let := borel t.pt
  have : BorelSpace t.pt := ⟨rfl⟩
  constructor
  · intro h s i a b
    rw [← s.joint_leg ht hm]
    exact s.physical_of_fibers ht hm
      (fun x y he ↦ congrArg _ ((preserves_iff_injective ht hm).mp h he)) _
  intro h
  by_contra hn
  obtain ⟨s, i, a, b, ha, hb, he, _⟩ :=
    ((vanishingPair_iff ht hm).mpr hn).collision ht hm
  have hν := h s i a b
  rw [← s.joint_leg ht hm, map_pair (measurable_label_leg t i)] at hν
  refine s.no_physical ht hm ?_ ?_ hν
  · exact (physical_leg ht i a).trans (he.trans (physical_leg ht i b).symm)
  unfold labelLeg
  rw [s.plan_leg, s.plan_leg, ha, hb]
  exact zero_ne_one

end MathEconLib.VanishingSignals.Observation
