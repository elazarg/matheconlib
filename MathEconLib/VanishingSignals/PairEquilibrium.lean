/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.CompatibleLottery
public import MathEconLib.VanishingSignals.MatchingDescent
public import MathEconLib.VanishingSignals.RankProfiles
public import MathEconLib.VanishingSignals.VanishingPair

/-!
# A continuous game tests the comparison of colimits

Players use continuous decoders, with one plan at each stage.
The comparison carries all the realized matching laws precisely
when it is an isomorphism. Even for a fixed plan, fair lotteries
over pairs suffice to test descent.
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

/-- The comparison as a function, with the ordinary Borel structure
of the metric colimit on its codomain. -/
def physical (ht : IsColimit t) (m : Cocone F) (a : t.pt) : m.pt := comparison ht m a

variable (ht : IsColimit t) (hm : IsColimit m)

theorem physical_leg (i : J) (a : F.obj i) :
    physical ht m (t.ι.app i a) = m.ι.app i a :=
  comparison_leg ht m i a

/-- The decoder specifies an exact sequential profile for every
sender lottery. This includes following the plan after unused moves. -/
theorem Decoder.stage_equilibrium (s : Decoder F) (i : J) [CompactSpace (F.obj i)]
    (ρ : ProbabilityMeasure (F.obj i)) :
    Followers.SequentialProfile (overPayoff (F.obj i) false) (overPayoff (F.obj i))
      id ρ (matchAt ∘ s.read i) 0 :=
  (Followers.profile_iff _ _ measurable_id).mpr
    ((free_profile_iff measurable_id).mpr ⟨_, (s.continuous i).measurable, rfl⟩)

variable [MeasurableSpace t.pt] [BorelSpace t.pt]

theorem measurable_physical : Measurable (physical ht m) :=
  (show Continuous (physical ht m) from (comparison ht m).hom.continuous).measurable

/-- The joint law of the physical image and the two realized actions. -/
def Decoder.joint (s : Decoder F) (ht : IsColimit t) (m : Cocone F)
    (ρ : ProbabilityMeasure t.pt) : ProbabilityMeasure (Followers.Actions m.pt Action) :=
  ρ.map (fun a ↦ (physical ht m a, fun _ : Bool ↦ s.plan ht a))

variable [CompactSpace t.pt] [T2Space t.pt] [SeparableSpace t.pt]

include hm in
/-- Observing the label suffices for sequential implementation. -/
theorem Decoder.sequential (s : Decoder F) (ρ : ProbabilityMeasure t.pt) :
    Followers.SequentialLaw (overPayoff m.pt false) (overPayoff m.pt)
      (physical ht m) (s.joint ht m ρ) 0 := by
  have := compact_metric ht hm
  exact (free_law_iff (measurable_physical ht)).mpr
    ⟨ρ, s.plan ht, (s.plan ht).continuous.measurable, rfl⟩

include hm in
/-- Preservation of the signal colimit suffices for every public
sender game, every tolerance and any finite family of followers. -/
theorem sequential_laws (hp : PreservesColimit F (forget₂ MetCat TopCat))
    {N : Type*} {A : N → Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, BorelSpace (A i)] (u : C(Followers.Actions m.pt A, ℝ))
    (v : N → C(Followers.Actions m.pt A, ℝ))
    (ν : ProbabilityMeasure (Followers.Actions m.pt A)) (ε : ℝ) :
    Followers.SequentialLaw u v (physical ht m) ν ε ↔ Followers.SequentialLaw u v id ν ε := by
  have := compact_metric ht hm
  have := (preserves_iff_iso ht hm).mp hp
  let e : t.pt ≃ₜ m.pt := TopCat.homeoOfIso (asIso (comparison ht m))
  apply exists_congr
  intro μ
  refine and_congr ?_ Iff.rfl
  rw [Followers.sequential_iff u v (measurable_physical ht),
    Followers.sequential_iff u v measurable_id]
  exact PublicModel.reindex measurable_id e.toMeasurableEquiv

local notation "PhysicalLaw" =>
  Followers.SequentialLaw (overPayoff m.pt false) (overPayoff m.pt) id

omit [SeparableSpace t.pt] in
include hm in
/-- A single collision defeats all physical strategies, including
possible replacements for the given plan. -/
theorem Decoder.no_physical (s : Decoder F) {a b : t.pt}
    (he : physical ht m a = physical ht m b) (hne : s.plan ht a ≠ s.plan ht b) :
    ¬ PhysicalLaw (s.joint ht m (pairLaw a b)) 0 := by
  have := compact_metric ht hm
  have hq := measurable_physical ht (m := m)
  have hs := (s.plan ht).continuous.measurable
  intro h
  apply separating_pair hq hs he hne
  rw [realized_ranked hq hs]
  exact ((Followers.sequential_law_iff _ _).mp h).conditionalProduct

omit [SeparableSpace t.pt] [T2Space t.pt] in
include hm in
/-- When the plan gives one answer per fiber, a single
physical strategy works for every sender lottery. -/
theorem Decoder.physical_of_fibers (s : Decoder F)
    (he : ∀ a b, comparison ht m a = comparison ht m b → s.plan ht a = s.plan ht b)
    (ρ : ProbabilityMeasure t.pt) : PhysicalLaw (s.joint ht m ρ) 0 := by
  have := compact_metric ht hm
  obtain ⟨g, hg⟩ := (descends_iff ht hm _).mpr he
  have hq := measurable_physical ht (m := m)
  have hh : (s.plan ht : t.pt → I) = g ∘ physical ht m := funext (fun z ↦ (hg z).symm)
  apply (Followers.sequential_law_iff _ _).mpr
  have hr := ranked_physical hq g.continuous.measurable ρ
  rw [← hh, realized_ranked hq (s.plan ht).continuous.measurable] at hr
  exact hr

omit [SeparableSpace t.pt] in
include hm in
/-- Fair two-point lotteries are a complete test of physical
implementation for any given decoder. -/
theorem Decoder.pairs_iff (s : Decoder F) :
    (∀ a b, PhysicalLaw (s.joint ht m (pairLaw a b)) 0) ↔
      ∀ a b, comparison ht m a = comparison ht m b → s.plan ht a = s.plan ht b := by
  constructor
  · intro hi a b he
    exact by_contra fun hn ↦ s.no_physical ht hm he hn (hi a b)
  exact fun he _ _ ↦ s.physical_of_fibers ht hm he _

omit [SeparableSpace t.pt] in
include hm in
theorem Decoder.all_iff_pairs (s : Decoder F) :
    (∀ ρ, PhysicalLaw (s.joint ht m ρ) 0) ↔
      ∀ a b, PhysicalLaw (s.joint ht m (pairLaw a b)) 0 :=
  ⟨fun h _ _ ↦ h _, fun h ↦ s.physical_of_fibers ht hm ((s.pairs_iff ht hm).mp h)⟩

omit [SeparableSpace t.pt] in
include hm in
/-- The metric precision test and the equilibrium law test agree. -/
theorem Decoder.modulus_iff_sequential [IsFilteredOrEmpty J] (s : Decoder F) :
    MetCat.CommonModulus F s.read ↔ ∀ ρ, PhysicalLaw (s.joint ht m ρ) 0 := by
  rw [s.all_iff_pairs ht hm, s.pairs_iff ht hm, s.modulus_iff_fibers ht hm]

include hm in
/-- Any shape of diagram with a separable compact Hausdorff observation
colimit can be tested using one continuous game and only realized laws. -/
theorem preserves_iff_sequential :
    PreservesColimit F (forget₂ MetCat TopCat) ↔
      ∀ ν, Followers.SequentialLaw (overPayoff m.pt false) (overPayoff m.pt)
        (physical ht m) ν 0 ↔ PhysicalLaw ν 0 := by
  refine ⟨fun hp ν ↦ sequential_laws ht hm hp _ _ ν 0, fun he ↦ ?_⟩
  apply (preserves_iff_injective ht hm).mpr
  intro a b hab
  by_contra hn
  obtain ⟨s, ha, hb⟩ := exists_decoder ht hn
  have hs : s.plan ht a ≠ s.plan ht b := by rw [ha, hb]; exact zero_ne_one
  exact s.no_physical ht hm hab hs ((he _).mp (s.sequential ht hm _))

end MathEconLib.VanishingSignals.Observation
