/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module


public import MathEconLib.VanishingSignals.MeasurableColimit
public import MathEconLib.VanishingSignals.ShrinkingInterval

/-!
# Which events survive the zero pseudometric?

For the very same intervals and arrows, keeping the Borel events
through the colimit allows every Borel test of the rank. Rebuilding
events from the limiting pseudometric allows only trivial tests.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits unitInterval

namespace MathEconLib.VanishingSignals.ShrinkingInterval

/-- The Borel events of the limiting pseudometric are just the
empty set and the entire space. -/
theorem trivial_borel : borel system.pseudo = ⊥ := by
  exact projection.borel_eq.trans (MeasurableSpace.comap_const ())

/-- The colimit with separate measurable structure has the original
interval events. Every leg sends a physical signal to its rank. -/
theorem observable_rank :
    Nonempty (IsColimit system.observationCocone) ∧
    (∀ n (x : Signal n), system.observationCocone.ι.app n x = decode n x) ∧
    PreservesColimit (system.diagram ⋙ MeasPMetCat.ofBorel) (forget₂ MeasPMetCat MeasCat) ∧
    ¬ PreservesColimit (system.diagram ⋙ forget₂ MetCat PMetCat)
      (forget₂ PMetCat TopCat ⋙ Borel) :=
  ⟨⟨system.observationColimit⟩, fun _ _ ↦ rfl, system.preserves_events,
    projection.borel_not_preserved fun h ↦
      zero_ne_one (h (a₁ := (0 : I)) (a₂ := 1) rfl)⟩

end MathEconLib.VanishingSignals.ShrinkingInterval
