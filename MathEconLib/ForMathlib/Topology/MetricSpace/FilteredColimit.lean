/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.ForMathlib.Topology.MetricSpace.Nonexpanding
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Cones
public import Mathlib.CategoryTheory.Limits.IsLimit

/-!
# Distances in arbitrary filtered colimits of metric spaces

An infimum of distances at common later stages defines a family
of nonexpansive real-valued functions. The universal property
shows that these compute actual distances in the colimit.
Postcomposition equalizes any parallel pair of transport maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Function Set Topology

universe u v w

namespace MetCat

/-- Every point of a metric colimit is attained by a structure map.
Use the subspace of attained points as a second cocone. -/
theorem exists_rep {J : Type v} [Category.{w} J] {F : J ⥤ MetCat.{u}} {m : Cocone F}
    (hm : IsColimit m) (x : m.pt) :
    ∃ (i : J) (a : F.obj i), m.ι.app i a = x := by
  let R : Set m.pt := {y | ∃ (i : J) (a : F.obj i), m.ι.app i a = y}
  let f (i : J) : NonexpandingMap (F.obj i) R :=
    ⟨fun a ↦ ⟨m.ι.app i a, i, a, rfl⟩, (ConcreteCategory.hom (m.ι.app i)).dist_le⟩
  let c : Cocone F := {
    pt := MetCat.of R
    ι := {
      app := f
      naturality := by
        intro i j g
        refine ConcreteCategory.hom_ext (X := F.obj i) (Y := MetCat.of R) _ _ fun a ↦ ?_
        exact Subtype.ext (ConcreteCategory.congr_hom (m.w g) a) } }
  let e : c.pt ⟶ m.pt := (⟨Subtype.val, fun _ _ ↦ le_rfl⟩ : NonexpandingMap R m.pt)
  have he : hm.desc c ≫ e = 𝟙 m.pt := by
    apply hm.hom_ext
    intro i
    rw [← Category.assoc, hm.fac, Category.comp_id]
    rfl
  have hy : (hm.desc c x : R).val = x := ConcreteCategory.congr_hom he x
  exact hy ▸ (hm.desc c x : R).property

variable {J : Type v} [Category.{w} J] [IsFilteredOrEmpty J] (F : J ⥤ MetCat.{u})
    {i k l : J}

/-- All distances after sending both signals to a common stage. -/
def distances (a : F.obj i) (b : F.obj k) : Set ℝ :=
  {d | ∃ (j : J) (f : i ⟶ j) (g : k ⟶ j), dist (F.map f a) (F.map g b) = d}

theorem distances_nonempty (a : F.obj i) (b : F.obj k) :
    (distances F a b).Nonempty :=
  ⟨_, IsFiltered.max i k, IsFiltered.leftToMax _ _, IsFiltered.rightToMax _ _, rfl⟩

omit [IsFilteredOrEmpty J] in
theorem distances_bddBelow (a : F.obj i) (b : F.obj k) :
    BddBelow (distances F a b) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨_, _, _, rfl⟩
  exact dist_nonneg

/-- Infimum over all common stages of a pair of signals. -/
def laterDistance (a : F.obj i) (b : F.obj k) := sInf (distances F a b)

omit [IsFilteredOrEmpty J] in
theorem laterDistance_le (a : F.obj i) (b : F.obj k) (f : i ⟶ l) (g : k ⟶ l) :
    laterDistance F a b ≤ dist (F.map f a) (F.map g b) :=
  csInf_le (distances_bddBelow F a b) ⟨_, f, g, rfl⟩

theorem le_laterDistance (a : F.obj i) (b : F.obj k) {d : ℝ}
    (h : ∀ (l : J) (f : i ⟶ l) (g : k ⟶ l), d ≤ dist (F.map f a) (F.map g b)) :
    d ≤ laterDistance F a b := by
  apply le_csInf (distances_nonempty F a b)
  rintro _ ⟨j, f, g, rfl⟩
  exact h j f g

theorem laterDistance_nonneg (a : F.obj i) (b : F.obj k) : 0 ≤ laterDistance F a b :=
  le_laterDistance F a b fun _ _ _ ↦ dist_nonneg

theorem laterDistance_self (a : F.obj i) : laterDistance F a a = 0 :=
  le_antisymm ((laterDistance_le F a a (𝟙 i) (𝟙 i)).trans_eq (dist_self _))
    (laterDistance_nonneg F a a)

omit [IsFilteredOrEmpty J] in
private theorem transport {j : J} (f : i ⟶ j) (g : j ⟶ k) (a : F.obj i) :
    F.map (f ≫ g) a = F.map g (F.map f a) :=
  ConcreteCategory.congr_hom (F.map_comp f g) a

/-- Restricting the choices of later stage along any one arrow leaves
the infimum unchanged. -/
theorem laterDistance_map (a : F.obj i) (b : F.obj k) (g : k ⟶ l) :
    laterDistance F a (F.map g b) = laterDistance F a b := by
  apply le_antisymm
  · apply le_laterDistance
    intro j u v
    obtain ⟨p, r, s, he⟩ := IsFiltered.span g v
    have hl := laterDistance_le F a (F.map g b) (u ≫ s) r
    rw [← transport, he, transport, transport] at hl
    exact hl.trans ((ConcreteCategory.hom (F.map s)).dist_le _ _)
  apply le_laterDistance
  intro j u v
  simpa only [transport] using laterDistance_le F a b u (g ≫ v)

private theorem laterDistance_sub (a : F.obj i) (b c : F.obj k) :
    laterDistance F a b - laterDistance F a c ≤ dist b c := by
  rw [sub_le_comm]
  apply le_laterDistance
  intro j u v
  have h₁ := laterDistance_le F a b u v
  have h₂ := dist_triangle (F.map u a) (F.map v c) (F.map v b)
  have h₃ := (ConcreteCategory.hom (F.map v)).dist_le c b
  exact sub_le_iff_le_add.mpr
    (h₁.trans (h₂.trans (add_le_add le_rfl (h₃.trans_eq (dist_comm _ _)))))

/-- Distance from a chosen signal, as a cocone of real-valued tests. -/
def distanceCocone (a : F.obj i) : Cocone F where
  pt := MetCat.of (ULift.{u} ℝ)
  ι := {
    app j := (⟨fun b ↦ ULift.up (laterDistance F a b), fun b c ↦ by
      rw [ULift.dist_eq, Real.dist_eq, abs_sub_le_iff]
      exact ⟨laterDistance_sub F a b c, (laterDistance_sub F a c b).trans_eq (dist_comm _ _)⟩⟩ :
      NonexpandingMap (F.obj j) (ULift.{u} ℝ))
    naturality := by
      intro j k f
      refine ConcreteCategory.hom_ext (X := F.obj j) (Y := MetCat.of (ULift.{u} ℝ))
        _ _ fun b ↦ ?_
      exact congrArg ULift.up (laterDistance_map F a b f) }

variable {F} {m : Cocone F} (hm : IsColimit m)

include hm

/-- The actual distance in the colimit equals the infimum over the
spans from the stages of the two signals to later stages. -/
theorem colimit_dist (a : F.obj i) (b : F.obj k) :
    dist (m.ι.app i a) (m.ι.app k b) = laterDistance F a b := by
  apply le_antisymm
  · apply le_laterDistance
    intro j f g
    have h₁ : m.ι.app j (F.map f a) = m.ι.app i a := ConcreteCategory.congr_hom (m.w f) a
    have h₂ : m.ι.app j (F.map g b) = m.ι.app k b := ConcreteCategory.congr_hom (m.w g) b
    rw [← h₁, ← h₂]
    exact (ConcreteCategory.hom (m.ι.app j)).dist_le _ _
  let c := distanceCocone F a
  have he {j : J} (x : F.obj j) :
      (ConcreteCategory.hom (hm.desc c)).toFun (m.ι.app j x) =
        (ULift.up (laterDistance F a x) : ULift.{u} ℝ) :=
    ConcreteCategory.congr_hom (hm.fac c j) x
  have h := (ConcreteCategory.hom (hm.desc c)).dist_le (m.ι.app i a) (m.ι.app k b)
  rw [he, he, laterDistance_self] at h
  change dist (0 : ℝ) (laterDistance F a b) ≤ _ at h
  simpa only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (laterDistance_nonneg F a b)] using h

/-- For two signals at the same stage the transports can use a
single common arrow, even in a category with parallel arrows. -/
theorem colimit_dist_lt_iff (a b : F.obj i) (ε : ℝ) :
    dist (m.ι.app i a) (m.ι.app i b) < ε ↔
      ∃ (j : J) (f : i ⟶ j), dist (F.map f a) (F.map f b) < ε := by
  rw [colimit_dist hm, laterDistance, csInf_lt_iff (distances_bddBelow F a b)
    (distances_nonempty F a b)]
  constructor
  · rintro ⟨_, ⟨j, f, g, rfl⟩, h⟩
    let d := IsFiltered.coeqHom f g
    refine ⟨_, f ≫ d, ?_⟩
    have he : f ≫ d = g ≫ d := IsFiltered.coeq_condition f g
    calc
      dist (F.map (f ≫ d) a) (F.map (f ≫ d) b) =
          dist (F.map d (F.map f a)) (F.map d (F.map g b)) := by
            rw [transport F f d a, he, transport]
      _ ≤ dist (F.map f a) (F.map g b) := (ConcreteCategory.hom (F.map d)).dist_le _ _
      _ < ε := h
  rintro ⟨j, f, h⟩
  exact ⟨_, ⟨j, f, f, rfl⟩, h⟩

/-- Exactly the pairs that can be brought arbitrarily close are
identified by the metric colimit. -/
theorem colimit_eq_iff (a b : F.obj i) :
    m.ι.app i a = m.ι.app i b ↔
      ∀ ε : ℝ, 0 < ε → ∃ (j : J) (f : i ⟶ j), dist (F.map f a) (F.map f b) < ε := by
  simp_rw [← colimit_dist_lt_iff hm]
  refine ⟨fun h ε hε ↦ by rwa [h, dist_self], fun h ↦ by_contra fun hn ↦ ?_⟩
  exact lt_irrefl _ (h _ (dist_pos.mpr hn))

variable {A : Type*} [MetricSpace A]

omit hm in
/-- A single accuracy bound works at every object of the diagram. -/
def CommonModulus (F : J ⥤ MetCat.{u}) (r : ∀ i, F.obj i → A) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ i (a b : F.obj i), dist a b < δ → dist (r i a) (r i b) < ε

/-- A compatible family into any metric space factors through the
metric colimit by a uniformly continuous map exactly when it has
a common modulus. The colimit legs need not be embeddings. -/
theorem uniform_descent_iff (r : ∀ i, F.obj i → A)
    (hr : ∀ {i j} (f : i ⟶ j) (a : F.obj i), r j (F.map f a) = r i a) :
    (∃ g : m.pt → A, UniformContinuous g ∧ ∀ i a, g (m.ι.app i a) = r i a) ↔
      CommonModulus F r := by
  constructor
  · rintro ⟨g, hg, he⟩ ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp hg ε hε
    refine ⟨δ, hδ, fun i a b h ↦ ?_⟩
    rw [← he, ← he]
    exact hd (((ConcreteCategory.hom (m.ι.app i)).dist_le a b).trans_lt h)
  intro h
  have bound (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
      ∀ i k (a : F.obj i) (b : F.obj k),
        dist (m.ι.app i a) (m.ι.app k b) < δ → dist (r i a) (r k b) < ε := by
    obtain ⟨δ, hδ, hd⟩ := h ε hε
    refine ⟨δ, hδ, fun i k a b hab ↦ ?_⟩
    rw [colimit_dist hm, laterDistance,
      csInf_lt_iff (distances_bddBelow F a b) (distances_nonempty F a b)] at hab
    obtain ⟨_, ⟨j, f, g, rfl⟩, hfg⟩ := hab
    rw [← hr f a, ← hr g b]
    exact hd _ _ _ hfg
  choose i a ha using exists_rep hm
  refine ⟨fun x ↦ r (i x) (a x), Metric.uniformContinuous_iff.mpr ?_, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, hd⟩ := bound ε hε
    exact ⟨δ, hδ, fun {x y} hxy ↦ hd _ _ _ _ (by rwa [ha, ha])⟩
  intro k b
  by_contra hn
  obtain ⟨δ, hδ, hd⟩ := bound _ (dist_pos.mpr hn)
  exact lt_irrefl _ (hd _ _ _ _ (by rw [ha, dist_self]; exact hδ))

end MetCat
