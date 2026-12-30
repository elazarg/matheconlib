/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module
public import Mathlib.Probability.Independence.Basic

/-!
# A common output of independent draws is constant

Each player may process a draw separately. Almost sure agreement
forces both outputs to be constant almost surely.
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Function

namespace ProbabilityTheory

variable {A T : Type*} [MeasurableSpace A] [MeasurableSpace T] {ν : Measure T}
    {f g : T → A}

/-- An almost surely shared observable of independent samples is constant. -/
theorem IndepFun.constant_of_agreement [MeasurableEq A] [IsProbabilityMeasure ν]
    (hi : IndepFun f g ν) (hf : Measurable f) (hg : Measurable g) (he : f =ᵐ[ν] g) :
    ∃ a, f =ᵐ[ν] fun _ ↦ a := by
  have h : ∀ᵐ z ∂(ν.map f).prod (ν.map g), z.1 = z.2 := by
    rw [← hi.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
    exact ae_map_iff (hf.prodMk hg).aemeasurable (measurableSet_eq_fun
      measurable_fst measurable_snd) |>.mpr he
  have : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  obtain ⟨a, ha⟩ := (Measure.ae_ae_of_ae_prod h).exists
  exact ⟨a, he.trans ((ae_of_ae_map hg.aemeasurable ha).mono fun t ht ↦ Eq.symm ht)⟩

end ProbabilityTheory
