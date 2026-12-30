/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Gluing two spaces at a point

The arms meet at one seam. A plan on the resulting signal space
amounts to a plan on each arm that agrees at the seam.
-/

@[expose] public section

open MeasureTheory Set Function unitInterval

namespace MathEconLib.VanishingSignals

variable {X R Z : Type*}

/-- Replace one point of the physical space with a pointed label space. -/
def splitSpace (x : X) (r : R) : Set (X × R) := {z | z.1 = x ∨ z.2 = r}

namespace splitSpace

variable (x : X) (r : R)

/-- The original space, meeting the new fiber at its distinguished label. -/
def base (y : X) : splitSpace x r := ⟨(y, r), Or.inr rfl⟩

/-- The new labels at the distinguished physical point. -/
def fiber (t : R) : splitSpace x r := ⟨(x, t), Or.inl rfl⟩

/-- Forget the label. -/
def physical (z : splitSpace x r) := z.val.1

theorem onto : Surjective (physical x r) := fun y ↦ ⟨base x r y, rfl⟩

theorem casesOnArm (z : splitSpace x r) :
    (∃ t, z = fiber x r t) ∨ ∃ y, z = base x r y := by
  rcases z with ⟨⟨y, t⟩, (h | h)⟩
  · exact Or.inl ⟨t, Subtype.ext (Prod.ext h rfl)⟩
  · exact Or.inr ⟨y, Subtype.ext (Prod.ext rfl h)⟩

/-- A plan descends exactly when it cannot distinguish the new labels. -/
theorem descends (s : splitSpace x r → Z) :
    (∃ d, s = d ∘ physical x r) ↔ ∀ t, s (fiber x r t) = s (fiber x r r) := by
  constructor
  · rintro ⟨d, rfl⟩ t
    rfl
  · intro h
    refine ⟨s ∘ base x r, funext fun z ↦ ?_⟩
    rcases casesOnArm x r z with ⟨t, rfl⟩ | ⟨y, rfl⟩
    · exact h t
    · rfl

variable [MeasurableSpace X] [MeasurableSpace R] [MeasurableSpace Z]

lemma measurable_base : Measurable (base x r) :=
  (measurable_id.prodMk measurable_const).subtype_mk

lemma measurable_fiber : Measurable (fiber x r) :=
  (measurable_const.prodMk measurable_id).subtype_mk

lemma measurable_physical : Measurable (physical x r) := measurable_subtype_coe.fst

/-- Taking the codomain to be a graph gives the pullback of
plans. Equations over the physical space follow by checking both arms. -/
theorem pushout [MeasurableSingletonClass X] {a : X → Z} {b : R → Z}
    (ha : Measurable a) (hb : Measurable b) (h : a x = b r) :
    ∃! s : splitSpace x r → Z, Measurable s ∧ s ∘ base x r = a ∧ s ∘ fiber x r = b := by
  classical
  let s : splitSpace x r → Z := fun z ↦ if z.val.1 = x then b z.val.2 else a z.val.1
  have hs : Measurable s := Measurable.ite
    (measurable_subtype_coe.fst (measurableSet_singleton x))
    (hb.comp measurable_subtype_coe.snd) (ha.comp measurable_subtype_coe.fst)
  have h₁ : s ∘ base x r = a := by
    funext y
    by_cases hy : y = x <;> simp [s, base, hy, h]
  have h₂ : s ∘ fiber x r = b := by funext t; simp [s, fiber]
  refine ⟨s, ⟨hs, h₁, h₂⟩, fun g hg ↦ funext fun z ↦ ?_⟩
  rcases casesOnArm x r z with ⟨t, rfl⟩ | ⟨y, rfl⟩
  · exact congrFun (hg.2.2.trans h₂.symm) t
  · exact congrFun (hg.2.1.trans h₁.symm) y

end splitSpace

end MathEconLib.VanishingSignals
