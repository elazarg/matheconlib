/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.ObservationComparison
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.UrysohnsLemma

/-!
# A vanishing pair detects failure of colimit preservation

The two signals start at one stage. A compatible continuous
decoder distinguishes them after every transport. A single arrow
can bring them as close as desired. Both properties are necessary
and sufficient for a filtered diagram with compact Hausdorff
topological colimit.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

universe u v w

namespace MathEconLib.VanishingSignals.Observation

open unitInterval

variable {J : Type v} [Category.{w} J] {F : J ⥤ MetCat.{u}} {m : Cocone F}
    {t : Cocone (F ⋙ forget₂ MetCat TopCat)}

/-- A cocone of continuous responses with values in the unit interval.
The universe lift only puts the action space in the signals' universe. -/
abbrev Decoder (F : J ⥤ MetCat.{u}) :=
  F ⋙ forget₂ MetCat TopCat ⟶ (Functor.const J).obj (TopCat.of (ULift.{u} I))

/-- The response to a single signal. -/
def Decoder.read (s : Decoder F) (i : J) (a : F.obj i) : I := (s.app i a).down

theorem Decoder.continuous (s : Decoder F) (i : J) : Continuous (s.read i) :=
  continuous_uliftDown.comp (s.app i).hom.continuous

theorem Decoder.compatible (s : Decoder F) {i j : J} (f : i ⟶ j) (a : F.obj i) :
    s.read j (F.map f a) = s.read i a :=
  congrArg ULift.down (ConcreteCategory.congr_hom (s.naturality f) a)

/-- A single pair of distinct outputs survives at arbitrarily small
physical distances. The definition uses only the stage diagram. -/
def VanishingPair (F : J ⥤ MetCat.{u}) :=
  ∃ (s : Decoder F) (i : J) (a b : F.obj i),
    s.read i a = 0 ∧ s.read i b = 1 ∧
    ∀ ε : ℝ, 0 < ε → ∃ (j : J) (f : i ⟶ j), dist (F.map f a) (F.map f b) < ε

variable (ht : IsColimit t) (hm : IsColimit m)

/-- The decoder factors uniquely through the observable colimit. -/
def Decoder.plan (s : Decoder F) (ht : IsColimit t) : C(t.pt, I) :=
  let c : Cocone (F ⋙ forget₂ MetCat TopCat) := ⟨_, s⟩
  ⟨fun z ↦ (ht.desc c z).down, continuous_uliftDown.comp (ht.desc c).hom.continuous⟩

theorem Decoder.plan_leg (s : Decoder F) (ht : IsColimit t) (i : J) (a : F.obj i) :
    s.plan ht (t.ι.app i a) = s.read i a :=
  congrArg ULift.down (ConcreteCategory.congr_hom (ht.fac ⟨_, s⟩ i) a)

/-- Pull a response back along every topological leg. -/
def responses (t : Cocone (F ⋙ forget₂ MetCat TopCat)) (g : C(t.pt, I)) : Decoder F :=
  let f : t.pt ⟶ TopCat.of (ULift.{u} I) :=
    TopCat.ofHom ⟨ULift.up ∘ g, continuous_uliftUp.comp g.continuous⟩
  t.ι ≫ (Functor.const J).map f

theorem responses_read (g : C(t.pt, I)) (i : J) (a : F.obj i) :
    (responses t g).read i a = g (t.ι.app i a) := rfl

/-- The contravariant universal property, on the actual space of
compatible interval-valued responses. -/
def decoderEquiv (ht : IsColimit t) : Decoder F ≃ C(t.pt, I) where
  toFun s := s.plan ht
  invFun := responses t
  left_inv := by
    intro s
    apply NatTrans.ext
    funext i
    refine ConcreteCategory.hom_ext (X := TopCat.of (F.obj i))
      (Y := TopCat.of (ULift.{u} I)) _ _ fun a ↦ ?_
    exact ULift.ext (s.plan_leg ht i a)
  right_inv := by
    intro g
    ext z
    obtain ⟨i, a, rfl⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (forget TopCat) ht) z
    exact congrArg Subtype.val ((responses t g).plan_leg ht i a)

variable [IsFilteredOrEmpty J]

include ht hm in
theorem VanishingPair.collision (h : VanishingPair F) :
    ∃ (s : Decoder F) (i : J) (a b : F.obj i),
      s.read i a = 0 ∧ s.read i b = 1 ∧
      m.ι.app i a = m.ι.app i b ∧ t.ι.app i a ≠ t.ι.app i b := by
  obtain ⟨s, i, a, b, ha, hb, hc⟩ := h
  refine ⟨s, i, a, b, ha, hb, (MetCat.colimit_eq_iff hm a b).mpr hc, fun he ↦ ?_⟩
  apply zero_ne_one (α := I)
  rw [← ha, ← hb, ← s.plan_leg ht, ← s.plan_leg ht, he]

include ht hm in
theorem VanishingPair.not_preserved (h : VanishingPair F) :
    ¬ PreservesColimit F (forget₂ MetCat TopCat) := by
  intro hp
  obtain ⟨_, i, a, b, _, _, he, hn⟩ := h.collision ht hm
  have := (preserves_iff_iso ht hm).mp hp
  apply hn
  apply (TopCat.homeoOfIso (asIso (comparison ht m))).injective
  exact (comparison_leg ht m i a).trans (he.trans (comparison_leg ht m i b).symm)

include hm in
/-- A decoder fits through the comparison exactly when a single
precision at each accuracy suffices for all stages. -/
theorem Decoder.modulus_iff [CompactSpace m.pt] (s : Decoder F) :
    MetCat.CommonModulus F s.read ↔
      ∃ g : C(m.pt, I), ∀ a, g (comparison ht m a) = s.plan ht a := by
  rw [← MetCat.uniform_descent_iff hm s.read s.compatible]
  constructor
  · rintro ⟨g, hg, he⟩
    refine ⟨⟨g, hg.continuous⟩, fun a ↦ ?_⟩
    obtain ⟨i, x, rfl⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (forget TopCat) ht) a
    exact (congrArg g (comparison_leg ht m i x)).trans
      ((he i x).trans (s.plan_leg ht i x).symm)
  rintro ⟨g, hg⟩
  refine ⟨g, CompactSpace.uniformContinuous_of_continuous g.continuous, fun i a ↦ ?_⟩
  rw [← comparison_leg ht, hg, s.plan_leg]

variable [CompactSpace t.pt]

include hm in
theorem Decoder.modulus_iff_fibers (s : Decoder F) :
    MetCat.CommonModulus F s.read ↔
      ∀ a b, comparison ht m a = comparison ht m b → s.plan ht a = s.plan ht b := by
  have := compact_metric ht hm
  exact (s.modulus_iff ht hm).trans (descends_iff ht hm _)

variable [T2Space t.pt]

omit [IsFilteredOrEmpty J] in
/-- Distinct observable labels can be separated by a continuous
decoder, simultaneously at all stages. -/
theorem exists_decoder {x y : t.pt} (hne : x ≠ y) :
    ∃ s : Decoder F, s.plan ht x = 0 ∧ s.plan ht y = 1 := by
  obtain ⟨g, hx, hy, hI⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_singleton isClosed_singleton (disjoint_singleton.mpr hne)
  let s : C(t.pt, I) := ⟨fun z ↦ ⟨g z, hI z⟩, g.continuous.subtype_mk _⟩
  have he : (responses t s).plan ht = s := (decoderEquiv ht).apply_symm_apply s
  refine ⟨responses t s, ?_⟩
  rw [he]
  exact ⟨Subtype.ext (hx (mem_singleton _)), Subtype.ext (hy (mem_singleton _))⟩

include ht hm in
/-- A stagewise characterization of failure of preservation. The two
signals need never occur together at an earlier stage. -/
theorem vanishingPair_iff :
    VanishingPair F ↔ ¬ PreservesColimit F (forget₂ MetCat TopCat) := by
  refine ⟨fun h ↦ h.not_preserved ht hm, fun hn ↦ ?_⟩
  rw [preserves_iff_injective ht hm, Injective] at hn
  push Not at hn
  obtain ⟨x, y, he, hne⟩ := hn
  obtain ⟨s, hx, hy⟩ := exists_decoder ht hne
  obtain ⟨i, a, b, ha, hb⟩ : ∃ (i : J) (a b : F.obj i),
      t.ι.app i a = x ∧ t.ι.app i b = y :=
    Types.FilteredColimit.jointly_surjective_of_isColimit₂
      (isColimitOfPreserves (forget TopCat) ht) x y
  refine ⟨s, i, a, b, ?_, ?_, (MetCat.colimit_eq_iff hm a b).mp ?_⟩
  · rw [← s.plan_leg ht, ha, hx]
  · rw [← s.plan_leg ht, hb, hy]
  rw [← comparison_leg ht m i a, ← comparison_leg ht m i b, ha, hb]
  exact he

end MathEconLib.VanishingSignals.Observation
