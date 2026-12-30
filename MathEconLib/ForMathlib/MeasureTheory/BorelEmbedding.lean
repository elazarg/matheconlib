/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Embeddings of standard Borel spaces

An injection of the underlying sets guarantees an embedding in the
measurable category, possibly different from the given injection.
-/

@[expose] public section

open Function

namespace MeasureTheory

variable {A B : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    [MeasurableSpace B] [StandardBorelSpace B]

/-- Every standard Borel space embeds in an uncountable one. -/
theorem exists_measurableEmbedding_of_not_countable (hB : ¬ Countable B) :
    ∃ f : A → B, MeasurableEmbedding f := by
  cases isEmpty_or_nonempty A with
  | inl h => exact ⟨isEmptyElim, (measurable_of_countable _).measurableEmbedding
      (fun x ↦ isEmptyElim x)⟩
  | inr h =>
    obtain ⟨a⟩ := h
    have hb : Nonempty B := not_isEmpty_iff.mp (fun _ ↦ hB inferInstance)
    obtain ⟨b⟩ := hb
    have h : ¬ Countable (A × B) := by
      intro hc
      exact hB (show Injective (fun y : B ↦ (a, y)) from
        fun _ _ e ↦ congrArg Prod.snd e).countable
    let e := PolishSpace.measurableEquivOfNotCountable h hB
    exact ⟨e ∘ (fun x ↦ (x, b)), e.measurableEmbedding.comp
      (measurable_prodMk_right.measurableEmbedding (fun _ _ h ↦ congrArg Prod.fst h))⟩

/-- Cardinal comparison suffices to transfer from an arbitrary injection
to a Borel injection with measurable image. -/
theorem exists_measurableEmbedding_of_embedding (e : A ↪ B) :
    ∃ f : A → B, MeasurableEmbedding f := by
  by_cases h : Countable B
  · have := e.countable
    exact ⟨e, (measurable_of_countable e).measurableEmbedding e.injective⟩
  exact exists_measurableEmbedding_of_not_countable h

end MeasureTheory
