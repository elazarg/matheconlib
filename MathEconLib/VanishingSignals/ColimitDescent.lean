/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.MetricColimit
public import MathEconLib.ForMathlib.MeasureTheory.CompactSelection

/-!
# Which plans survive the metric quotient?

For a compact space of labels a continuous plan descends continuously
exactly when it is constant on the collapsed fibers. The analogous
measurable result uses a Borel section. Taking only the Borel sets of
the limiting pseudometric imposes the same loss of information.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v

open MeasureTheory

namespace Rescaling

variable {J : Type v} [Preorder J] [Nonempty J] [IsDirectedOrder J]
    {K X : Type u} [TopologicalSpace K] [MetricSpace X] {S : Rescaling J K} {q : K → X}

namespace Projection

variable (h : S.Projection q)

include h

/-- Exact criterion for the forgetful functor to preserve this colimit,
without compactness. -/
theorem preserves_iff :
    PreservesColimit S.diagram (forget₂ MetCat TopCat) ↔ IsHomeomorph q := by
  let c := (forget₂ MetCat TopCat).mapCocone h.metricCocone
  constructor
  · intro hp
    have hc := isColimitOfPreserves (forget₂ MetCat TopCat) h.metricColimit
    let e : K ≃ₜ X := TopCat.homeoOfIso (S.topColimit.coconePointUniqueUpToIso hc)
    have he : (e : K → X) = q := funext h.comparison
    exact he ▸ e.isHomeomorph
  intro hq
  let e : S.topCocone.pt ≅ c.pt := TopCat.isoOfHomeo (IsHomeomorph.homeomorph q hq)
  have hi : S.topColimit.desc c = e.hom := by
    apply ConcreteCategory.hom_ext
    exact h.comparison
  have : IsIso (S.topColimit.desc c) := hi.symm ▸ e.isIso_hom
  exact preservesColimit_of_preserves_colimit_cocone h.metricColimit
    (S.topColimit.ofPointIso (t := c))

/-- On compact labels the only obstruction is identifying distinct points. -/
theorem preserves_iff_injective [CompactSpace K] :
    PreservesColimit S.diagram (forget₂ MetCat TopCat) ↔ Injective q := by
  rw [h.preserves_iff]
  refine ⟨fun hi ↦ hi.bijective.injective, fun hi ↦ ?_⟩
  exact (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q ⟨hi, h.onto⟩)
    h.continuous).isHomeomorph

/-- A continuous plan passes to the physical colimit precisely when it
agrees across every pair of indistinguishable physical limits. -/
theorem continuous_descent [CompactSpace K] {Y : Type*} [TopologicalSpace Y]
    {s : K → Y} (hs : Continuous s) :
    (∃ g : X → Y, Continuous g ∧ s = g ∘ q) ↔ ∀ a b, q a = q b → s a = s b := by
  constructor
  · rintro ⟨g, _, rfl⟩ a b he
    exact congrArg g he
  intro he
  let g := s ∘ surjInv h.onto
  have e : s = g ∘ q := funext fun a ↦ he a _ (rightInverse_surjInv h.onto (q a)).symm
  exact ⟨g, (h.continuous.isClosedMap.isQuotientMap h.continuous h.onto).continuous_iff.mpr
    (e ▸ hs), e⟩

/-- All Borel events of the limiting pseudometric are pulled back from
physical observations. -/
theorem borel_eq : borel S.pseudo = (borel X).comap q := by
  have hi : Isometry (fun a : S.pseudo ↦ q a) :=
    Isometry.of_dist_eq fun a b ↦ (h.physical a b).symm
  exact (congrArg (@borel S.pseudo) hi.isUniformInducing.isInducing.eq_induced).trans
    (borel_comap (f := fun a : S.pseudo ↦ q a))

/-- Physical Borel observations are strictly coarser whenever two labels
coalesce. This is why a separate measurable structure matters. -/
theorem borel_lt [T1Space K] (hn : ¬ Injective q) : borel S.pseudo < borel K := by
  rw [h.borel_eq]
  refine lt_of_le_not_ge h.continuous.borel_measurable.comap_le ?_
  intro he
  apply hn
  intro a b hab
  have ha : @MeasurableSet K (borel K) {a} := by
    borelize K
    exact isClosed_singleton.measurableSet
  obtain ⟨D, _, e⟩ := MeasurableSpace.measurableSet_comap.mp (he _ ha)
  change q ⁻¹' D = ({a} : Set K) at e
  have h₁ : q a ∈ D := show a ∈ q ⁻¹' D by rw [e]; exact mem_singleton _
  have h₂ : b ∈ q ⁻¹' D := show q b ∈ D by rwa [← hab]
  rw [e] at h₂
  exact (mem_singleton_iff.mp h₂).symm

end Projection

variable {L : Type u} [MetricSpace L] [CompactSpace L] [MeasurableSpace L] [BorelSpace L]
    {Z : Rescaling J L} {p : L → X} [MeasurableSpace X] [BorelSpace X]

/-- For fixed Borel observations, a plan that is constant on fibers
descends measurably. No regularity is needed of the plan's codomain. -/
theorem Projection.measurable_descent (h : Z.Projection p)
    {Y : Type*} [MeasurableSpace Y] {s : L → Y} (hs : Measurable s) :
    (∃ g : X → Y, Measurable g ∧ s = g ∘ p) ↔ ∀ a b, p a = p b → s a = s b := by
  constructor
  · rintro ⟨g, _, rfl⟩ a b he
    exact congrArg g he
  intro he
  obtain ⟨r, hr, er⟩ := exists_measurable_section_of_compact h.continuous h.onto
  exact ⟨s ∘ r, hs.comp hr, funext fun a ↦ he a _ (er (p a)).symm⟩

end Rescaling

end MathEconLib.VanishingSignals
