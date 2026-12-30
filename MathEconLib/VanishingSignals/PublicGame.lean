/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.FixedPlay
public import Mathlib.MeasureTheory.Category.MeasCat
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Public games and their equilibrium functors

An arrow sends every source signal to a target signal and reads back
a source signal from *every* target signal. The readout is a left
inverse. The target can therefore have more deviations, including new
labels of a physical point. At every profile, the loss from each target
test is bounded by its readout's source loss. Both the model and the
physical evaluation can change along an arrow.

The induced profile map pushes lotteries forward and pulls plans back
along the readout. It is injective and works at every regret threshold.
-/

@[expose] public section

open CategoryTheory Function Set Topology Filter MeasureTheory

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v w

open PublicModel

/-- A public game with a specified space of observable choices. -/
structure PublicGame (X : Type u) (C : Type w) [MetricSpace X] [MetricSpace C]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C] [BorelSpace C]
    [CompactSpace X] [CompactSpace C] where
  /-- The incentive tests and marginal restriction. -/
  model : PublicModel X C
  /-- Sender choices observed by all followers. -/
  signals : MeasCat.{u}
  /-- Physical evaluation of a choice. -/
  action : signals → X
  measurable : Measurable action

namespace PublicGame

variable {X : Type u} {C : Type w} [MetricSpace X] [MetricSpace C]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C] [BorelSpace C]
    [CompactSpace X] [CompactSpace C]

variable {A B D : PublicGame X C}

/-- Loss at one possible choice for an arbitrary incumbent profile. -/
def loss (A : PublicGame X C) (ρ : ProbabilityMeasure A.signals) (s : A.signals → C)
    (y : A.signals) := A.model.loss (markedLaw A.action ρ s) (A.action y, s y)

/-- A change of game controlling all deviation losses pointwise. -/
structure Hom (A B : PublicGame X C) where
  /-- Transport a sender choice. -/
  send : A.signals → B.signals
  /-- Read any possible target choice as a source choice. -/
  read : B.signals → A.signals
  measurable_send : Measurable send
  measurable_read : Measurable read
  recover : LeftInverse read send
  feasible : A.model.feasible ⊆ B.model.feasible
  bound : ∀ (ρ : ProbabilityMeasure A.signals) (s : A.signals → C),
     Measurable s → ∀ y, B.loss (ρ.map send) (s ∘ read) y ≤ A.loss ρ s (read y)

theorem map_id {Y : Type*} [MeasurableSpace Y] (ρ : ProbabilityMeasure Y) :
    ρ.map id = ρ := ProbabilityMeasure.toMeasure_injective
  ((ProbabilityMeasure.toMeasure_map _).trans Measure.map_id)

theorem map_comp {Y Z T : Type*} [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace T]
    {f : Y → Z} {g : Z → T} (hg : Measurable g) (hf : Measurable f) (ρ : ProbabilityMeasure Y) :
    (ρ.map f).map g = ρ.map (g ∘ f) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hg hf]

/-- Composition combines the two pointwise estimates at the transported profile. -/
def Hom.comp (f : Hom A B) (g : Hom B D) : Hom A D where
  send := g.send ∘ f.send
  read := f.read ∘ g.read
  measurable_send := g.measurable_send.comp f.measurable_send
  measurable_read := f.measurable_read.comp g.measurable_read
  recover := g.recover.comp f.recover
  feasible := f.feasible.trans g.feasible
  bound ρ s hs y := by
    rw [← map_comp g.measurable_send f.measurable_send]
    exact (g.bound _ _ (hs.comp f.measurable_read) y).trans (f.bound ρ s hs (g.read y))

instance : Category (PublicGame X C) where
  Hom := Hom
  id A := ⟨id, id, measurable_id, measurable_id, fun _ ↦ rfl, Subset.rfl, fun ρ s _ y ↦ by
    rw [map_id]; exact le_rfl⟩
  comp := Hom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext] theorem hom_ext {f g : A ⟶ B} (hs : f.send = g.send) (hr : f.read = g.read) : f = g := by
  cases f
  cases g
  congr

@[simp] theorem comp_send (f : A ⟶ B) (g : B ⟶ D) : (f ≫ g).send = g.send ∘ f.send := rfl

@[simp] theorem comp_read (f : A ⟶ B) (g : B ⟶ D) : (f ≫ g).read = f.read ∘ g.read := rfl

@[simp] theorem id_send (A : PublicGame X C) : (𝟙 A : A ⟶ A).send = id := rfl

@[simp] theorem id_read (A : PublicGame X C) : (𝟙 A : A ⟶ A).read = id := rfl

/-- The underlying diagram of observable signals. -/
def observations : PublicGame X C ⥤ MeasCat.{u} where
  obj A := A.signals
  map f := ⟨f.send, f.measurable_send⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Both parts of the strategy profile are retained, including the
values of the plan at unused observations. -/
@[ext] structure Profile (A : PublicGame X C) (ε : ℝ) where
  /-- Distribution of signals chosen by the sender. -/
  lottery : ProbabilityMeasure A.signals
  /-- Continuation at every signal. -/
  plan : A.signals → C
  plays : A.model.Plays A.action lottery plan ε

variable {ε δ : ℝ}

namespace Profile

/-- Push forward the lottery and pull back the continuation. -/
def transport (p : A.Profile ε) (f : A ⟶ B) : B.Profile ε where
  lottery := p.lottery.map f.send
  plan := p.plan ∘ f.read
  plays := by
    refine ⟨p.plays.1.comp f.measurable_read, f.feasible ?_, fun y ↦
      (f.bound _ _ p.plays.1 y).trans (p.plays.2.2 _)⟩
    rw [map_comp (p.plays.1.comp f.measurable_read) f.measurable_send, comp_assoc,
      f.recover.id, comp_id]
    exact p.plays.2.1

theorem transport_injective (f : A ⟶ B) :
    Injective (fun p : A.Profile ε ↦ p.transport f) := by
  intro p q he
  apply Profile.ext
  · have h : (p.lottery.map f.send).map f.read = (q.lottery.map f.send).map f.read :=
      congrArg (fun z : B.Profile ε ↦ z.lottery.map f.read) he
    simpa only [map_comp f.measurable_read f.measurable_send, f.recover.id, map_id] using h
  funext a
  have h : p.plan (f.read (f.send a)) = q.plan (f.read (f.send a)) :=
    congrArg (fun z : B.Profile ε ↦ z.plan (f.send a)) he
  rwa [f.recover a] at h

/-- Forget precision in the incentive inequalities. -/
def relax (p : A.Profile ε) (h : ε ≤ δ) : A.Profile δ :=
  ⟨p.lottery, p.plan, p.plays.1, p.plays.2.1, fun a ↦ (p.plays.2.2 a).trans h⟩

end Profile

/-- Equilibrium formation as a functor, for each fixed error tolerance. -/
def equilibria (ε : ℝ) : PublicGame X C ⥤ Type (max u w) where
  obj A := A.Profile ε
  map f := ↾(fun p ↦ p.transport f)
  map_id A := by
    apply ConcreteCategory.hom_ext
    intro p
    exact Profile.ext (map_id p.lottery) rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro p
    exact Profile.ext (map_comp g.measurable_send f.measurable_send p.lottery).symm rfl

/-- Relaxation of the regret bound is natural in the game. -/
def relaxation (h : ε ≤ δ) :
    equilibria (X := X) (C := C) ε ⟶ equilibria δ where
  app _ := ↾(fun p ↦ p.relax h)
  naturality _ _ _ := rfl

end PublicGame

end MathEconLib.VanishingSignals
