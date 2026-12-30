/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.ForMathlib.Topology.MetricSpace.MeasurablePseudoMetric
public import MathEconLib.VanishingSignals.ColimitDescent

/-!
# Retaining observable events at zero distance

The colimit with both structures has the same pseudometric as in PMet
and the same events as in Meas. Applying Borel only after computing the
pseudometric colimit can lose events. The identity on the underlying set
then has no measurable inverse.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v

namespace Rescaling

variable {J : Type v} [Preorder J] [Nonempty J] [IsDirectedOrder J]
    {K X : Type u} [TopologicalSpace K] [MetricSpace X] {S : Rescaling J K} {q : K → X}

variable (S)

/-- The infimal pseudometric paired with the *original* Borel sets. -/
def observation : MeasPMetCat :=
  @MeasPMetCat.of K (Collapse.limit S.distances S.distances_antitone) (borel K)

/-- All decoders are measurable and nonexpansive for this choice. -/
def observationCocone : Cocone (S.diagram ⋙ MeasPMetCat.ofBorel) where
  pt := S.observation
  ι := {
    app i := ⟨ConcreteCategory.hom (S.pseudoCocone.ι.app i),
      (S.code i).symm.continuous.borel_measurable⟩
    naturality := by
      intro i j f
      refine ConcreteCategory.hom_ext _ _ ?_
      exact S.decode_rescale i j }

/-- The categorical colimit with the independently retained events. -/
def observationColimit : IsColimit S.observationCocone :=
  MeasPMetCat.jointColimit S.pseudoColimit S.measColimit S.setColimit

/-- Forgetting the events preserves this colimit. -/
theorem preserves_distance :
    PreservesColimit (S.diagram ⋙ MeasPMetCat.ofBorel) (forget₂ MeasPMetCat PMetCat) :=
  preservesColimit_of_preserves_colimit_cocone S.observationColimit S.pseudoColimit

/-- Forgetting the pseudometric preserves this colimit too. -/
theorem preserves_events :
    PreservesColimit (S.diagram ⋙ MeasPMetCat.ofBorel) (forget₂ MeasPMetCat MeasCat) :=
  preservesColimit_of_preserves_colimit_cocone S.observationColimit S.measColimit

/-- If the Borel functor on PMet preserves the colimit, the original
Borel sets are measurable at the limiting distance. -/
theorem borel_necessary
    (hp : PreservesColimit (S.diagram ⋙ forget₂ MetCat PMetCat)
      (forget₂ PMetCat TopCat ⋙ Borel)) :
    borel K ≤ borel S.pseudo := by
  have hc := isColimitOfPreserves (forget₂ PMetCat TopCat ⋙ Borel) S.pseudoColimit
  let c := Borel.mapCocone S.topCocone
  let f : S.pseudo → K := hc.desc c
  let i := Classical.arbitrary J
  have he : f = (fun x : S.pseudo ↦ (x : K)) := by
    funext a
    have h : f ((S.code i).symm (S.code i a)) = (S.code i).symm (S.code i a) :=
      ConcreteCategory.congr_hom (hc.fac c i) (S.code i a)
    have e := (S.code i).symm_apply_apply a
    exact (congrArg f e).symm.trans (h.trans e)
  have hm : @Measurable S.pseudo K (borel S.pseudo) (borel K) f :=
    (ConcreteCategory.hom (hc.desc c)).2
  rw [he] at hm
  exact fun _ hs ↦ hm hs

/-- Nothing is lost by taking Borel events after the colimit precisely
when the two σ-algebras coincide. -/
theorem borel_iff :
    PreservesColimit (S.diagram ⋙ forget₂ MetCat PMetCat) (forget₂ PMetCat TopCat ⋙ Borel) ↔
      borel K = borel S.pseudo := by
  constructor
  · intro hp
    let i := Classical.arbitrary J
    have h : @Continuous K S.pseudo _ _ (fun a ↦ a) := by
      let f : S.stage i → S.pseudo := S.pseudoCocone.ι.app i
      have hf : Continuous f := (ConcreteCategory.hom (S.pseudoCocone.ι.app i)).continuous
      have he : (fun a : K ↦ (a : S.pseudo)) = f ∘ S.code i :=
        funext fun a ↦ ((S.code i).symm_apply_apply a).symm
      rw [he]
      exact hf.comp (S.code i).continuous
    exact le_antisymm (S.borel_necessary hp) (fun _ ha ↦ h.borel_measurable ha)
  intro he
  let c := (forget₂ PMetCat TopCat ⋙ Borel).mapCocone S.pseudoCocone
  let e : (Borel.mapCocone S.topCocone).pt ≅ c.pt :=
    { hom := ⟨fun a ↦ a, fun _ ha ↦ he.ge _ ha⟩
      inv := ⟨fun a ↦ a, fun _ ha ↦ he.le _ ha⟩ }
  exact preservesColimit_of_preserves_colimit_cocone S.pseudoColimit
    (S.measColimit.ofIsoColimit (Cocone.ext e (fun _ ↦ rfl)))

variable {S}

/-- Reconstructing events from the limiting pseudometric fails whenever
a pair of distinguishable labels collapses. -/
theorem Projection.borel_not_preserved [T1Space K] (h : S.Projection q) (hn : ¬ Injective q) :
    ¬ PreservesColimit (S.diagram ⋙ forget₂ MetCat PMetCat) (forget₂ PMetCat TopCat ⋙ Borel) :=
  fun hp ↦ (h.borel_lt hn).not_ge (S.borel_necessary hp)

end Rescaling

end MathEconLib.VanishingSignals
