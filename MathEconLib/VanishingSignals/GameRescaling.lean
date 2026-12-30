/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.ScalePlay
public import MathEconLib.VanishingSignals.GameCharts
public import MathEconLib.VanishingSignals.LimitInterchange

/-!
# When rescaling signals defines a diagram of games

Uniform approximation of the physical evaluation controls incentives
at all observations. Monotone losses additionally give actual game
arrows along the rescalings. Under that hypothesis the game using the
observation colimit is a categorical colimit in public games.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter MeasureTheory

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v w

open PublicModel PublicGame

namespace Rescaling.Evaluation

open scoped StageBorel

variable {J : Type v} [Preorder J] {K : Type u} [MetricSpace K] [MeasurableSpace K]
    [BorelSpace K]
variable {X : Type u} {C : Type w} [MetricSpace X] [MetricSpace C]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C] [BorelSpace C]
    [CompactSpace X] [CompactSpace C]

variable {S : Rescaling J K} {q : K → X} (R : S.Evaluation q) (G : PublicModel X C)

/-- The game at a particular scale. -/
def stageGame (i : J) : PublicGame X C :=
  ⟨G, MeasCat.of (S.stage i), R.action i, R.measurable i⟩

/-- The game observing all labels, with the limiting physical evaluation. -/
def apex (hq : Measurable q) : PublicGame X C :=
  ⟨G, MeasCat.of K, q, hq⟩

/-- The chart into the stage game. -/
def chart (i : J) : K ≃ᵐ (R.stageGame G i).signals :=
  (S.code i).toMeasurableEquiv

/-- The chart into the observation game. -/
def identity (hq : Measurable q) : K ≃ᵐ (apex G hq).signals :=
  MeasurableEquiv.refl K

/-- At every incumbent profile and deviation, the losses in common
coordinates are weakly decreasing as the signals shrink. -/
structure Decreasing : Prop where
  measurable : Measurable q
  antitone : ∀ ρ s, Measurable s → ∀ a, Antitone (fun i ↦ chartLoss (R.chart G i) ρ s a)

variable {G R}

theorem of_independent (hq : Measurable q) (hg : G.MessageIndependent) :
    R.Decreasing G := by
  refine ⟨hq, fun ρ s hs a i j _ ↦ ?_⟩
  apply le_of_eq
  refine hg _ _ ?_ _ _ rfl
  rw [mark_marginal ((R.stageGame G j).measurable.comp (R.chart G j).measurable) hs,
    mark_marginal ((R.stageGame G i).measurable.comp (R.chart G i).measurable) hs]

namespace Decreasing

variable (h : R.Decreasing G)

/-- The arrows are exactly the forward and reverse changes of scale. -/
def arrow {i j : J} (f : i ⟶ j) : R.stageGame G i ⟶ R.stageGame G j :=
  ofCharts (R.chart G i) (R.chart G j) Subset.rfl
    (fun ρ s hs a ↦ h.antitone ρ s hs a (leOfHom f))

/-- Stage games with the actual physical evaluations. -/
def games : J ⥤ PublicGame X C where
  obj := R.stageGame G
  map := h.arrow
  map_id i := by
    apply hom_ext <;> exact funext (R.chart G i).apply_symm_apply
  map_comp {i j k} f g := by
    apply hom_ext
    · exact funext fun x ↦ (congrArg (R.chart G k)
        ((R.chart G j).symm_apply_apply ((R.chart G i).symm x))).symm
    exact funext fun x ↦ (congrArg (R.chart G i)
      ((R.chart G j).symm_apply_apply ((R.chart G k).symm x))).symm

/-- The game arrow sends the same observation as the original metric arrow. -/
theorem send_eq {i j : J} (f : i ⟶ j) (x : S.stage i) :
    (h.games.map f).send x = S.diagram.map f x := rfl

theorem tendsto_loss (ρ : ProbabilityMeasure K) {s : K → C} (hs : Measurable s) (a : K) :
    Tendsto (fun i ↦ chartLoss (R.chart G i) ρ s a) atTop
      (𝓝 (chartLoss (identity G h.measurable) ρ s a)) :=
  (G.continuous.tendsto (markedLaw q ρ s, q a, s a)).comp
    ((tendsto_markedLaw (fun i ↦ (R.measurable i).comp (S.code i).measurable)
      h.measurable R.converges ρ hs).prodMk_nhds
        ((R.converges.tendsto_at a).prodMk_nhds tendsto_const_nhds))

variable [Nonempty J] [IsDirectedOrder J]

/-- The legs read the surviving label. -/
def leg (i : J) : R.stageGame G i ⟶ apex G h.measurable :=
  ofCharts (R.chart G i) (identity G h.measurable) Subset.rfl
    (fun ρ s hs a ↦ le_of_tendsto (h.tendsto_loss ρ hs a)
      ((eventually_ge_atTop i).mono fun _ hj ↦ h.antitone ρ s hs a hj))

/-- A cocone in which the strategy readout goes against the decoder. -/
def cocone : Cocone h.games where
  pt := apex G h.measurable
  ι := {
    app := h.leg
    naturality := by
      intro i j f
      apply hom_ext
      · exact funext fun x ↦ S.decode_rescale i j x
      exact funext fun a ↦ S.rescale_code j i a }

/-- The signal maps, admissibility and loss calculations giving the
universal property of the limiting game. -/
theorem converging : Converging h.cocone where
  onto i := (S.code i).symm.surjective
  feasible := by
    intro μ hμ
    exact subset_closure (mem_iUnion.mpr ⟨Classical.arbitrary J, hμ⟩)
  limit ρ s hs a := by
    apply (h.tendsto_loss ρ hs a).congr
    exact fun i ↦ (chart_loss (R.chart G i) ρ hs a).symm

/-- The limiting public game has the required categorical universal property. -/
def gameColimit : IsColimit h.cocone := h.converging.isColimit

/-- Forgetting the incentive tests recovers the measurable colimit. -/
theorem preserves_observations : PreservesColimit h.games observations :=
  preservesColimit_of_preserves_colimit_cocone h.gameColimit h.converging.observationsColimit

variable {ε : ℝ}

/-- To attain an apex profile, try its unique reindexing at a single stage. -/
theorem attained_iff (p : h.cocone.pt.Profile ε) :
    Attained h.cocone p ↔ ∃ i, G.Plays (R.action i ∘ S.code i) p.lottery p.plan ε := by
  unfold Attained
  refine exists_congr fun i ↦ ?_
  rw [in_image_iff (Hom.inverse (h.converging.onto i))]
  exact plays_reindex (S.code i).toMeasurableEquiv (R.measurable i) p.plays.1

/-- The compactness estimate gives approximability at every threshold.
The only variation in the reindexed profiles is their physical evaluation. -/
theorem approximable (ε : ℝ) : Approximable h.cocone ε := by
  intro p d
  rw [h.attained_iff]
  let H : PublicModel X C := { G with
    loss := fun μ z ↦ G.loss μ z - ε
    continuous := G.continuous.sub continuous_const }
  have hp : H.Plays q p.lottery p.plan 0 :=
    ⟨p.plays.1, p.plays.2.1, fun a ↦ sub_nonpos.mpr (p.plays.2.2 a)⟩
  obtain ⟨i, hi⟩ := ((plays_iff_limit (fun i ↦ (R.measurable i).comp (S.code i).measurable)
    h.measurable R.converges).mp hp (d.val - ε) (sub_pos.mpr d.property)).exists
  exact ⟨i, hi.1, hi.2.1, fun a ↦ (sub_le_sub_iff_right ε).mp (hi.2.2 a)⟩

/-- If messages have no direct incentive effects, the same profile is
available already at every scale, even with no slack. -/
theorem preserves_of_independent (hg : G.MessageIndependent) (ε : ℝ) :
    PreservesColimit h.games (equilibria ε) := by
  rw [preserves_iff h.gameColimit]
  intro p
  rw [h.attained_iff]
  let i := Classical.arbitrary J
  let f := R.action i ∘ S.code i
  have hm : Measurable f := (R.measurable i).comp (S.code i).measurable
  refine ⟨i, p.plays.1, p.plays.2.1, fun a ↦ ?_⟩
  have he := hg (markedLaw f p.lottery p.plan) (markedLaw q p.lottery p.plan)
    (by erw [mark_marginal hm p.plays.1, mark_marginal h.measurable p.plays.1])
    (f a, p.plan a) (q a, p.plan a) rfl
  exact he.trans_le (p.plays.2.2 a)

end Decreasing

end Rescaling.Evaluation

end MathEconLib.VanishingSignals
