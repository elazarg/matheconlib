/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.GameComparison

/-!
# Game cocones that compute the physical equilibrium limit

In the continuous costless example, reporting the limiting signal
is equivalent to computing the correct weak limit on every exact
equilibrium. A deterministic sender and two constant replies suffice
to test the converse.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

universe u v w

namespace MathEconLib.VanishingSignals.FullInterval

open MeasureTheory unitInterval Ramp splitSpace IntervalPlay Matching PublicModel PublicGame
open scoped Rescaling.StageBorel MathEconLib.VanishingSignals.Dynamic

set_option synthInstance.maxSize 1024

local instance : CompactSpace K := isCompact_iff_compactSpace.mp Ramp.compact

/-- Physical joint law of a profile at any vertex of the diagram. -/
def gameOutcome {A : PublicGame I IntervalPlay.Profile} (p : A.Profile 0) :
    ProbabilityMeasure Outcome :=
  Followers.realized (markedLaw A.action p.lottery p.plan)

private theorem signal {A : PublicGame I IntervalPlay.Profile} (p : A.Profile 0) :
    (gameOutcome p).map Prod.fst = p.lottery.map A.action := by
  rw [gameOutcome, Followers.realized_signal, markedLaw,
    PublicGame.map_comp measurable_fst (A.measurable.prodMk p.plays.1)]
  rfl

/-- An exact equilibrium concentrated on an arbitrary label. -/
def probe (z : K) : costless.cocone.pt.Profile 0 where
  lottery := diracProba z
  plan := matchAt ∘ fun _ ↦ 0
  plays := matching_plays (measurable_physical _ _) measurable_const _

theorem reports_iff_outcomes (c : Cocone costless.games) :
    costless.ReportsLimit c ↔ ∀ p : costless.cocone.pt.Profile 0,
      gameOutcome (p.transport (costless.gameColimit.desc c)) = costless.outcome p := by
  rw [costless.reportsLimit_iff]
  refine ⟨fun h p ↦ congrArg Followers.realized (h.marked p), fun h z ↦ ?_⟩
  let f := costless.gameColimit.desc c
  have he : gameOutcome ((probe z).transport f) = gameOutcome (probe z) := h (probe z)
  have hs := congrArg (fun μ : ProbabilityMeasure Outcome ↦ μ.map Prod.fst) he
  rw [signal, signal] at hs
  change ((probe z).lottery.map f.send).map c.pt.action = _ at hs
  rw [PublicGame.map_comp c.pt.measurable f.measurable_send] at hs
  have hp := congrArg ProbabilityMeasure.toMeasure hs
  simp only [ProbabilityMeasure.toMeasure_map] at hp
  change (Measure.dirac (z : K)).map _ = (Measure.dirac z).map _ at hp
  have : MeasurableSingletonClass costless.cocone.pt.signals :=
    inferInstanceAs (MeasurableSingletonClass K)
  rw [Measure.map_dirac, Measure.map_dirac] at hp
  exact injective_dirac hp

/-- Write a label-game equilibrium in the actual coordinates of
stage `i`, retaining the response after every sender action. -/
def atScale (p : costless.cocone.pt.Profile 0) (i : ℕ) : (costless.games.obj i).Profile 0 where
  lottery := p.lottery.map (system.code i)
  plan := p.plan ∘ (system.code i).symm
  plays := (plays_reindex (system.code i).toMeasurableEquiv (realization.measurable i)
    p.plays.1).mpr
    (Plays.at_scale p.plays costless_independent (measurable_physical _ _)
      ((realization.measurable i).comp (system.code i).measurable))

theorem atScale_exact (p : costless.cocone.pt.Profile 0) (i : ℕ) :
    Followers.SequentialProfile (utility 0) followers (realization.action i)
      (atScale p i).lottery (atScale p i).plan 0 :=
  costless.stage_profile i _

/-- A game cocone computes every compatible equilibrium limit if
and only if its signal reports are the actual physical limits. -/
theorem reports_iff_limits (c : Cocone costless.games) :
    costless.ReportsLimit c ↔ ∀ p : costless.cocone.pt.Profile 0,
      Tendsto (fun i ↦ gameOutcome (atScale p i)) atTop
        (𝓝 (gameOutcome (p.transport (costless.gameColimit.desc c)))) := by
  rw [reports_iff_outcomes]
  have ht (p : costless.cocone.pt.Profile 0) :
      Tendsto (fun i ↦ gameOutcome (atScale p i)) atTop (𝓝 (costless.outcome p)) :=
    costless.tendsto_outcome p
  exact ⟨fun h p ↦ by rw [h]; exact ht p,
    fun h p ↦ tendsto_nhds_unique (h p) (ht p)⟩

/-- The outcome set is intrinsic among colimits that report the
physical limits, even when their vertices use different coordinates. -/
theorem reported_range (c : Cocone costless.games) (hc : IsColimit c)
    (h : costless.ReportsLimit c) :
    range (gameOutcome (A := c.pt)) =
      {ν | Followers.SequentialLaw (utility 0) followers (physical (0 : I) (1 : I)) ν 0} := by
  rw [← costless.range_outcome]
  have he := (reports_iff_outcomes c).mp h
  let e := (equilibria 0).mapIso (costless.gameColimit.coconePointUniqueUpToIso hc)
  ext ν
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨z, rfl⟩ := e.toEquiv.surjective p
    exact ⟨z, (he z).symm⟩
  rintro ⟨p, rfl⟩
  exact ⟨_, he p⟩

theorem recover_atScale (p : costless.cocone.pt.Profile 0) (i : ℕ) :
    (equilibria 0).map (costless.cocone.ι.app i) (atScale p i) = p := by
  apply PublicGame.Profile.ext
  · change (p.lottery.map (system.code i)).map (system.code i).symm = _
    erw [PublicGame.map_comp (system.code i).symm.measurable (system.code i).measurable,
      (system.code i).symm_comp_self, PublicGame.map_id]
  exact funext fun z ↦ congrArg p.plan ((system.code i).symm_apply_apply z)

theorem atScale_leg (c : Cocone costless.games) (p : costless.cocone.pt.Profile 0) (i : ℕ) :
    (equilibria 0).map (c.ι.app i) (atScale p i) = p.transport (costless.gameColimit.desc c) := by
  erw [← costless.gameColimit.fac c i, Functor.map_comp, ConcreteCategory.comp_apply,
    recover_atScale]
  rfl

theorem atScale_section (p : costless.cocone.pt.Profile 0) :
    atScale p ∈ (costless.games ⋙ equilibria 0).sections := by
  intro i j f
  apply PublicGame.Profile.transport_injective (costless.cocone.ι.app j)
  have e := ConcreteCategory.congr_hom
    (((equilibria 0).mapCocone costless.cocone).w f) (atScale p i)
  exact e.trans ((recover_atScale p i).trans (recover_atScale p j).symm)

/-- A compatible family of stage equilibria is equivalently one
equilibrium on the colimit. The value at stage zero suffices. -/
def sectionEquiv : costless.cocone.pt.Profile 0 ≃ (costless.games ⋙ equilibria 0).sections where
  toFun p := ⟨atScale p, atScale_section p⟩
  invFun s := (equilibria 0).map (costless.cocone.ι.app 0) (s.val 0)
  left_inv p := recover_atScale p 0
  right_inv s := by
    apply Subtype.ext
    funext j
    apply PublicGame.Profile.transport_injective (costless.cocone.ι.app j)
    have he := ConcreteCategory.congr_hom
      (((equilibria 0).mapCocone costless.cocone).w (homOfLE (Nat.zero_le j))) (s.val 0)
    erw [ConcreteCategory.comp_apply, s.property] at he
    exact (recover_atScale _ j).trans he.symm

/-- Direct test on the diagram of exact equilibria. A cocone gives
the correct weak limit of every compatible family, evaluated through
any leg, exactly when it reports the limiting signals. -/
theorem reports_iff_compatible (c : Cocone costless.games) :
    costless.ReportsLimit c ↔ ∀ s : (costless.games ⋙ equilibria 0).sections, ∀ i,
      Tendsto (fun j ↦ gameOutcome (s.val j)) atTop
        (𝓝 (gameOutcome ((equilibria 0).map (c.ι.app i) (s.val i)))) := by
  rw [reports_iff_limits]
  constructor
  · intro h s i
    obtain ⟨p, rfl⟩ := sectionEquiv.surjective s
    change Tendsto (fun j ↦ gameOutcome (atScale p j)) _
      (𝓝 (gameOutcome ((equilibria 0).map (c.ι.app i) (atScale p i))))
    rw [atScale_leg]
    exact h p
  intro h p
  rw [← atScale_leg c p 0]
  exact h (sectionEquiv p) 0

end MathEconLib.VanishingSignals.FullInterval
