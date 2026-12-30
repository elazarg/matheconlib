/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.ColimitDescent
public import MathEconLib.VanishingSignals.ShrinkingInterval

/-!
# Precision and descent of strategies across scales

A compatible family of strategies on varying metric spaces has a
uniformly continuous physical implementation exactly when the strategies
have a common modulus of continuity. Having it eventually for each
accuracy is already enough. The proof also works for mixed responses
in any compatible metric on the response space.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v

namespace Rescaling

variable {J : Type v} [Preorder J] [Nonempty J] [IsDirectedOrder J]
    {K X : Type u} [TopologicalSpace K] [MetricSpace X] {S : Rescaling J K} {q : K → X}

variable {Y : Type*} [MetricSpace Y]

/-- A strategy at every scale can be computed from a single continuous
response to the physical outcome alone. -/
def Physical (S : Rescaling J K) (q : K → X) (f : ∀ i, S.stage i → Y) :=
  ∃ g : X → Y, Continuous g ∧ ∀ i a, f i (S.code i a) = g (q a)

/-- One tolerance for all signals at sufficiently late scales. -/
def CommonModulus (S : Rescaling J K) (f : ∀ i, S.stage i → Y) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ i in atTop, ∀ x y, dist x y < δ → dist (f i x) (f i y) < ε

variable {f : ∀ i, S.stage i → Y}

/-- A compatible family with a common modulus can distinguish labels only
to the extent allowed by their limiting distance. -/
theorem Compatible.uniform_descent (hf : S.Compatible f) (h : S.Projection q)
    (hm : S.CommonModulus f) :
    ∃ g : X → Y, UniformContinuous g ∧ ∀ i a, f i (S.code i a) = g (q a) := by
  obtain ⟨s, hs, _⟩ := hf.plan
  have he (i : J) (a : K) : f i (S.code i a) = s a :=
    (hs i _).trans (congrArg s ((S.code i).symm_apply_apply a))
  have hb (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
      ∀ a b, dist (q a) (q b) < δ → dist (s a) (s b) < ε := by
    obtain ⟨δ, hδ, hm'⟩ := hm ε hε
    refine ⟨δ, hδ, fun a b hab ↦ ?_⟩
    obtain ⟨i, hi, hij⟩ := (hm'.and ((h.converges a b).eventually (gt_mem_nhds hab))).exists
    rw [← he i a, ← he i b]
    exact hi _ _ hij
  let r := surjInv h.onto
  have hr : RightInverse r q := rightInverse_surjInv h.onto
  refine ⟨s ∘ r, Metric.uniformContinuous_iff.mpr ?_, fun i a ↦ (he i a).trans ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, hh⟩ := hb ε hε
    exact ⟨δ, hδ, fun {x y} hxy ↦ hh (r x) (r y) (by rwa [hr x, hr y])⟩
  by_contra hn
  obtain ⟨δ, hδ, hh⟩ := hb _ (dist_pos.mpr hn)
  exact lt_irrefl _ (hh a (r (q a)) (by rw [hr _, dist_self]; exact hδ))

theorem commonModulus_of_uniform (h : S.Projection q) {g : X → Y}
    (hg : UniformContinuous g) (he : ∀ i a, f i (S.code i a) = g (q a)) :
    S.CommonModulus f := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp hg ε hε
  refine ⟨δ, hδ, Eventually.of_forall fun i x y hxy ↦ ?_⟩
  obtain ⟨a, rfl⟩ := (S.code i).surjective x
  obtain ⟨b, rfl⟩ := (S.code i).surjective y
  rw [he, he]
  exact hd ((h.bound _ _ _).trans_lt hxy)

/-- The resolution requirement for compatible plans is exact on compact
physical spaces. -/
theorem Compatible.physical_iff [CompactSpace X] (hf : S.Compatible f) (h : S.Projection q) :
    S.Physical q f ↔ S.CommonModulus f := by
  constructor
  · rintro ⟨g, hg, he⟩
    exact commonModulus_of_uniform h (CompactSpace.uniformContinuous_of_continuous hg) he
  intro hm
  obtain ⟨g, hg, he⟩ := hf.uniform_descent h hm
  exact ⟨g, hg.continuous, he⟩

/-- A family of literal decoders has one common modulus precisely when
physical observations suffice to recover the label uniformly. -/
theorem Projection.decoder_iff {L : Type u} [MetricSpace L] {D : Rescaling J L}
    {p : L → X} [CompactSpace X] [CompactSpace L] (hp : D.Projection p) :
    D.CommonModulus (fun i ↦ (D.code i).symm) ↔
      PreservesColimit D.diagram (forget₂ MetCat TopCat) := by
  have hf : D.Compatible (fun i ↦ (D.code i).symm) := fun i j _ ↦ D.decode_rescale i j
  rw [← hf.physical_iff hp, hp.preserves_iff_injective]
  constructor
  · rintro ⟨g, _, hg⟩ a b e
    let i := Classical.arbitrary J
    simpa using (hg i a).trans ((congrArg g e).trans (hg i b).symm)
  intro hi
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective p ⟨hi, hp.onto⟩)
    hp.continuous
  exact ⟨e.symm, e.symm.continuous, fun i a ↦
    ((D.code i).symm_apply_apply a).trans (e.symm_apply_apply a).symm⟩

end Rescaling

/-- A modulus uniform in the scale is impossible for the rank decoders. -/
theorem ShrinkingInterval.no_common_modulus :
    ¬ ShrinkingInterval.system.CommonModulus (fun i ↦ ShrinkingInterval.decode i) :=
  mt ShrinkingInterval.projection.decoder_iff.mp ShrinkingInterval.not_preserved

end MathEconLib.VanishingSignals
