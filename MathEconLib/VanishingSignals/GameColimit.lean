/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.PublicGame
public import MathEconLib.VanishingSignals.Rescaling

/-!
# Directed colimits of public games

Suppose a cocone renames signals bijectively, admits no new feasible
marginals beyond the closure of the union and has the pointwise limit
of the losses at all profiles. Then it is a colimit in public games.
The maps need not be isomorphisms of games. Forgetting incentives
preserves the colimit as a diagram of measurable observations.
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

variable {A B F : PublicGame X C} {f : A ⟶ B}

namespace Hom

theorem inverse (h : Surjective f.send) : LeftInverse f.send f.read := by
  intro b
  obtain ⟨a, rfl⟩ := h b
  exact congrArg f.send (f.recover a)

theorem cancel {g k : B ⟶ F} (h : Surjective f.send) (he : f ≫ g = f ≫ k) : g = k := by
  refine hom_ext (funext ?_) (funext fun y ↦ (inverse h).injective ?_)
  · rintro x
    obtain ⟨a, rfl⟩ := h x
    exact congrArg (fun p : A ⟶ F ↦ p.send a) he
  exact congrArg (fun p : A ⟶ F ↦ p.read y) he

theorem observation_isIso (h : Surjective f.send) : IsIso (observations.map f) := by
  refine ⟨⟨⟨f.read, f.measurable_read⟩, ?_, ?_⟩⟩
  · exact Subtype.ext (funext f.recover)
  · exact Subtype.ext (funext (inverse h))

end Hom

variable {J : Type v} [Preorder J] {D : J ⥤ PublicGame X C} (c : Cocone D)

/-- The tests pulled to the common coordinates of the cocone point. -/
def stageLoss (ρ : ProbabilityMeasure c.pt.signals) (s : c.pt.signals → C)
    (a : c.pt.signals) (i : J) : ℝ :=
  (D.obj i).loss (ρ.map (c.ι.app i).read) (s ∘ (c.ι.app i).send) ((c.ι.app i).read a)

/-- Sufficient conditions for a colimit, stated without quantifying
over rival cocones. Pointwise convergence is enough here. -/
structure Converging : Prop where
  onto : ∀ i, Surjective (c.ι.app i).send
  feasible : c.pt.model.feasible ⊆ closure (⋃ i, (D.obj i).model.feasible)
  limit : ∀ ρ s, Measurable s → ∀ a, Tendsto (stageLoss c ρ s a) atTop (𝓝 (c.pt.loss ρ s a))

namespace Converging

variable {c} (h : Converging c) (d : Cocone D)

/-- Forward component common to all stages, in apex coordinates. -/
def forward (i : J) := (d.ι.app i).send ∘ (c.ι.app i).read

/-- Readout in apex coordinates. -/
def readout (i : J) := (c.ι.app i).send ∘ (d.ι.app i).read

lemma fac_send (i : J) :
    forward (c := c) d i ∘ (c.ι.app i).send = (d.ι.app i).send := by
  simp only [forward, comp_assoc, (c.ι.app i).recover.id, comp_id]

lemma fac_read (i : J) :
    (c.ι.app i).read ∘ readout (c := c) d i = (d.ι.app i).read := by
  simp only [readout, ← comp_assoc, (c.ι.app i).recover.id, id_comp]

include h

lemma same_of_le {i j : J} (hij : i ≤ j) :
    forward (c := c) d i = forward (c := c) d j ∧
      readout (c := c) d i = readout (c := c) d j := by
  let e := homOfLE hij
  constructor
  · have he : forward (c := c) d i ∘ (c.ι.app i).send =
        forward (c := c) d j ∘ (c.ι.app i).send := by
      rw [fac_send, ← c.w e, ← d.w e, comp_send, comp_send, ← comp_assoc, fac_send]
    funext x
    obtain ⟨y, rfl⟩ := h.onto i x
    exact congrFun he y
  have he : (c.ι.app i).read ∘ readout (c := c) d i =
      (c.ι.app i).read ∘ readout (c := c) d j := by
    rw [fac_read, ← c.w e, ← d.w e, comp_read, comp_read, comp_assoc, fac_read]
  exact funext fun y ↦ (Hom.inverse (h.onto i)).injective (congrFun he y)

variable [IsDirectedOrder J]

lemma same (i j : J) : forward (c := c) d i = forward (c := c) d j ∧
    readout (c := c) d i = readout (c := c) d j := by
  obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
  obtain ⟨hs, hr⟩ := h.same_of_le d hi
  obtain ⟨ht, hy⟩ := h.same_of_le d hj
  exact ⟨hs.trans ht.symm, hr.trans hy.symm⟩

variable [Nonempty J]

/-- The common factor controls all deviations by passing to the limit. -/
lemma bound (i : J) (ρ : ProbabilityMeasure c.pt.signals) {s : c.pt.signals → C}
    (hs : Measurable s) (y : d.pt.signals) :
    d.pt.loss (ρ.map (forward (c := c) d i)) (s ∘ readout (c := c) d i) y ≤
      c.pt.loss ρ s (readout (c := c) d i y) := by
  apply ge_of_tendsto (h.limit ρ s hs _)
  refine Eventually.of_forall fun j ↦ ?_
  rw [(h.same d i j).1, (h.same d i j).2]
  change _ ≤ (D.obj j).loss _ _ (((c.ι.app j).read ∘ readout (c := c) d j) y)
  rw [fac_read, forward, ← map_comp (d.ι.app j).measurable_send (c.ι.app j).measurable_read]
  exact (d.ι.app j).bound _ _ (hs.comp (c.ι.app j).measurable_send) _

/-- The unique morphism to a rival cocone. Its two components do not
depend on which stage supplies the coordinates. -/
def desc (i : J) : c.pt ⟶ d.pt where
  send := forward (c := c) d i
  read := readout (c := c) d i
  measurable_send := (d.ι.app i).measurable_send.comp (c.ι.app i).measurable_read
  measurable_read := (c.ι.app i).measurable_send.comp (d.ι.app i).measurable_read
  recover := (d.ι.app i).recover.comp (Hom.inverse (h.onto i))
  feasible := h.feasible.trans
    (closure_minimal (iUnion_subset fun j ↦ (d.ι.app j).feasible) d.pt.model.closed)
  bound _ _ := h.bound d i _

theorem fac (i j : J) : c.ι.app j ≫ h.desc d i = d.ι.app j := by
  apply hom_ext
  · change forward (c := c) d i ∘ (c.ι.app j).send = _
    rw [(h.same d i j).1, fac_send]
  change (c.ι.app j).read ∘ readout (c := c) d i = _
  rw [(h.same d i j).2, fac_read]

/-- The colimit in the category of games. -/
def isColimit : IsColimit c where
  desc d := h.desc d (Classical.arbitrary J)
  fac d j := h.fac d _ j
  uniq d _ hm := Hom.cancel (h.onto (Classical.arbitrary J))
    ((hm _).trans (h.fac d _ _).symm)

/-- The same colimit after forgetting incentives. -/
def observationsColimit : IsColimit (observations.mapCocone c) :=
  Rescaling.isoCocone _ (fun i ↦ Hom.observation_isIso (h.onto i))

end Converging

end PublicGame

end MathEconLib.VanishingSignals
