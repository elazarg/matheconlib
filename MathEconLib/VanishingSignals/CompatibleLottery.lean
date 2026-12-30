/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.LimitingDistance
public import MathEconLib.ForMathlib.MeasureTheory.UniformPushforward

/-!
# Consistent lotteries and response plans across scales

The sender pushes a lottery forward, whereas the followers pull a
response plan back. Since the arrows are Borel isomorphisms, compatibility
in both directions amounts to a single lottery and plan on the labels.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v

open MeasureTheory

namespace Rescaling

namespace StageBorel

/-- The ordinary Borel events on each metric stage. -/
scoped instance measurable (M : MetCat) : MeasurableSpace M := borel M

scoped instance borelSpace (M : MetCat) : BorelSpace M := ⟨rfl⟩

end StageBorel

open scoped StageBorel

variable {J : Type v} [Preorder J] {K X : Type u} [MetricSpace K] [MeasurableSpace K]
    [BorelSpace K] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {S : Rescaling J K} {q : K → X}

/-- A family of lotteries is compatible when the arrows send each
lottery to the next one. -/
def Coherent (S : Rescaling J K) (ν : ∀ i, ProbabilityMeasure (S.stage i)) :=
  ∀ i j, i ≤ j → (ν i).map (S.rescale i j) = ν j

theorem coherent_map (S : Rescaling J K) (ρ : ProbabilityMeasure K) :
    S.Coherent (fun i ↦ ρ.map (S.code i)) := by
  intro i j _
  have hm : Measurable (S.rescale i j) :=
    (S.code j).measurable.comp (S.code i).symm.measurable
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hm (S.code i).measurable]
  simp only [comp_def, rescale_code]

variable [Nonempty J] [IsDirectedOrder J] {ν : ∀ i, ProbabilityMeasure (S.stage i)}

omit [Nonempty J] in
theorem Coherent.decoded (hν : S.Coherent ν) (i j : J) :
    (ν i).map (S.code i).symm = (ν j).map (S.code j).symm := by
  have he (a b : J) (hab : a ≤ b) :
      (ν a).map (S.code a).symm = (ν b).map (S.code b).symm := by
    rw [← hν _ _ hab]
    have hm : Measurable (S.rescale a b) :=
      (S.code b).measurable.comp (S.code a).symm.measurable
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (S.code b).symm.measurable hm]
    simp only [comp_def, decode_rescale]
  obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
  exact (he i k hi).trans (he j k hj).symm

/-- A unique lottery on the observation colimit generates the whole
compatible family. -/
theorem Coherent.lottery (hν : S.Coherent ν) :
    ∃! ρ : ProbabilityMeasure K, ∀ i, ν i = ρ.map (S.code i) := by
  let j := Classical.arbitrary J
  refine ⟨(ν j).map (S.code j).symm, fun i ↦ ?_, ?_⟩
  · rw [hν.decoded j i]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (S.code i).measurable (S.code i).symm.measurable]
    simp
  intro ρ h
  rw [h j]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (S.code j).symm.measurable (S.code j).measurable]
  simp

variable {C : Type*} {s : ∀ i, S.stage i → C}

omit [MeasurableSpace K] [BorelSpace K] [Nonempty J] [IsDirectedOrder J] in
theorem compatible_plan (S : Rescaling J K) (g : K → C) :
    S.Compatible (fun i ↦ g ∘ (S.code i).symm) := fun i j _ x ↦ congrArg g (S.decode_rescale i j x)

/-- The response on labels is Borel as soon as it is Borel at one
stage. -/
theorem Compatible.measurable_plan [MeasurableSpace C] (hs : S.Compatible s)
    (hm : ∃ i, Measurable (s i)) :
    ∃ g : K → C, Measurable g ∧ s = fun i ↦ g ∘ (S.code i).symm := by
  obtain ⟨g, he, _⟩ := hs.plan
  obtain ⟨i, hi⟩ := hm
  have e : g = s i ∘ S.code i := funext fun a ↦ by simp [he]
  exact ⟨g, e ▸ hi.comp (S.code i).measurable, funext fun j ↦ funext (he j)⟩

end Rescaling

end MathEconLib.VanishingSignals
