/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.GameColimit
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# The exact comparison map for equilibrium formation

For any filtered diagram of public games and any cocone, the colimit
of the equilibrium sets is the subset of the apex profiles attained
at some stage. The canonical comparison is always injective. This
uses full profiles, without quotienting plans by almost sure equality.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter MeasureTheory

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v w

namespace PublicGame

variable {X : Type u} {C : Type w} [MetricSpace X] [MetricSpace C]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C] [BorelSpace C]
    [CompactSpace X] [CompactSpace C]

variable {J : Type v} [Category* J] {D : J ⥤ PublicGame X C} (c : Cocone D)
    {ε δ : ℝ}

/-- The profile, including its whole response plan, comes from one stage. -/
def Attained (p : c.pt.Profile ε) : Prop :=
  ∃ i, ∃ q : (D.obj i).Profile ε, q.transport (c.ι.app i) = p

theorem Attained.relax {c : Cocone D} {p : c.pt.Profile ε} (hp : Attained c p)
    (h : ε ≤ δ) : Attained c (p.relax h) := by
  obtain ⟨i, q, rfl⟩ := hp
  exact ⟨i, q.relax h, rfl⟩

/-- The colimit of the stage equilibrium sets in common coordinates. -/
def attainedCocone (ε : ℝ) : Cocone (D ⋙ equilibria ε) where
  pt := {p : c.pt.Profile ε // Attained c p}
  ι := {
    app i := ↾(fun q ↦ ⟨q.transport (c.ι.app i), i, q, rfl⟩)
    naturality := by
      intro i j f
      apply ConcreteCategory.hom_ext
      intro q
      apply Subtype.ext
      change ((equilibria ε).map (c.ι.app j)) (((equilibria ε).map (D.map f)) q) =
        ((equilibria ε).map (c.ι.app i)) q
      exact ConcreteCategory.congr_hom ((equilibria ε).mapCocone c |>.w f) q }

/-- The comparison is the inclusion into the profiles at the apex. -/
def comparison (ε : ℝ) : (attainedCocone c ε).pt ⟶ c.pt.Profile ε :=
  ↾(fun p ↦ p.val)

theorem comparison_injective (ε : ℝ) : Injective (comparison c ε) :=
  fun _ _ h ↦ Subtype.ext h

variable [IsFilteredOrEmpty J]

/-- The explicit colimit of the diagram of equilibrium sets. -/
def attainedColimit (ε : ℝ) : IsColimit (attainedCocone c ε) := by
  apply Types.FilteredColimit.isColimitOf'
  · rintro ⟨p, i, q, rfl⟩
    exact ⟨i, q, rfl⟩
  intro i p q e
  have he : p = q := Profile.transport_injective (c.ι.app i)
    (congrArg (fun z : (attainedCocone c ε).pt ↦ z.val) e)
  exact ⟨i, 𝟙 i, congrArg _ he⟩

theorem comparison_eq (ε : ℝ) :
    (attainedColimit c ε).desc ((equilibria ε).mapCocone c) = comparison c ε := by
  apply (attainedColimit c ε).hom_ext
  intro i
  rw [(attainedColimit c ε).fac]
  rfl

variable {c}

/-- Exact criterion for the equilibrium functor to preserve this colimit. -/
theorem preserves_iff (hc : IsColimit c) (ε : ℝ) :
    PreservesColimit D (equilibria ε) ↔ ∀ p : c.pt.Profile ε, Attained c p := by
  constructor
  · intro h p
    have h' := isColimitOfPreserves (equilibria ε) hc
    exact Types.jointly_surjective_of_isColimit h' p
  intro h
  apply preservesColimit_of_preserves_colimit_cocone hc
  apply Types.FilteredColimit.isColimitOf'
  · intro p
    obtain ⟨i, q, e⟩ := h p
    exact ⟨i, q, e.symm⟩
  intro i p q e
  exact ⟨i, 𝟙 i, congrArg _ (Profile.transport_injective (c.ι.app i) e)⟩

end PublicGame

end MathEconLib.VanishingSignals
