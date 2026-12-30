/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.Rescaling
public import MathEconLib.VanishingSignals.Collapse

/-!
# Physical projection of a rescaling diagram

All limiting distances are read from the physical projection. We do not
assume a rate, a common linear structure, or compactness. The map from
the topological colimit to physical space is automatically continuous.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v

namespace Rescaling

variable {J : Type v} [Preorder J] [Nonempty J] [IsDirectedOrder J]
    {K X : Type u} [TopologicalSpace K] [MetricSpace X] {S : Rescaling J K} {q : K → X}

/-- A surjection presenting exactly the distances seen in the limit. -/
structure Projection (S : Rescaling J K) (q : K → X) : Prop where
  onto : Surjective q
  converges : ∀ a b, Tendsto (fun i ↦ dist (S.code i a) (S.code i b)) atTop
    (𝓝 (dist (q a) (q b)))

/-- The stage metric in label coordinates. -/
@[instance_reducible] def distances (S : Rescaling J K) (i : J) : PseudoMetricSpace K :=
  PseudoMetricSpace.induced (S.code i) inferInstance

omit [Nonempty J] [IsDirectedOrder J] in
lemma distances_antitone (S : Rescaling J K) (a b : K) :
    Antitone fun i ↦ Collapse.gap (S.distances i) a b := S.decreasing a b

/-- A strategy or test which agrees at every scale. -/
def Compatible (S : Rescaling J K) {Y : Type*} (f : ∀ i, S.stage i → Y) :=
  ∀ i j, i ≤ j → ∀ x, f j (S.rescale i j x) = f i x

omit [Nonempty J] in
/-- A compatible family is determined by a single plan on labels. -/
theorem Compatible.same {Y : Type*} {f : ∀ i, S.stage i → Y} (hf : S.Compatible f)
    (i j : J) (a : K) : f i (S.code i a) = f j (S.code j a) := by
  obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
  have he := hf i k hi (S.code i a)
  have he' := hf j k hj (S.code j a)
  rw [S.rescale_code] at he he'
  exact he.symm.trans he'

theorem Compatible.plan {Y : Type*} {f : ∀ i, S.stage i → Y} (hf : S.Compatible f) :
    ∃! g : K → Y, ∀ i x, f i x = g ((S.code i).symm x) := by
  let j := Classical.arbitrary J
  refine ⟨fun a ↦ f j (S.code j a), fun i x ↦ ?_, ?_⟩
  · simpa only [Homeomorph.apply_symm_apply] using hf.same i j ((S.code i).symm x)
  intro g hg
  funext a
  simpa only [Homeomorph.symm_apply_apply] using (hg j (S.code j a)).symm

/-- The label set equipped with the limiting pseudometric. -/
def pseudo (S : Rescaling J K) : PMetCat :=
  @PMetCat.of K (Collapse.limit S.distances S.distances_antitone)

namespace Projection

variable (h : S.Projection q)

include h

theorem bound (i : J) (a b : K) : dist (q a) (q b) ≤ dist (S.code i a) (S.code i b) :=
  le_of_tendsto (h.converges a b) (eventually_ge_atTop i |>.mono fun _ hj ↦ S.decreasing a b hj)

theorem physical (a b : K) :
    Collapse.gap (Collapse.limit S.distances S.distances_antitone) a b = dist (q a) (q b) :=
  tendsto_nhds_unique (Collapse.convergence S.distances S.distances_antitone a b)
    (h.converges a b)

theorem continuous : Continuous q := by
  let i := Classical.arbitrary J
  let g : NonexpandingMap (S.stage i) X := ⟨q ∘ (S.code i).symm, fun x y ↦ by
    simpa only [comp_apply, Homeomorph.apply_symm_apply] using
      h.bound i ((S.code i).symm x) ((S.code i).symm y)⟩
  exact (g.continuous.comp (S.code i).continuous).congr fun a ↦
    congrArg q ((S.code i).symm_apply_apply a)

/-- Any nonexpansive compatible family satisfies the limiting bound on
the common labels, even if the target has distinct points at distance zero. -/
theorem compatible_bound {Y : Type*} [PseudoMetricSpace Y] {f : ∀ i, S.stage i → Y}
    (hf : S.Compatible f) (hd : ∀ i x y, dist (f i x) (f i y) ≤ dist x y)
    (j : J) (a b : K) :
    dist (f j (S.code j a)) (f j (S.code j b)) ≤ dist (q a) (q b) := by
  apply ge_of_tendsto' (h.converges a b)
  intro i
  rw [hf.same j i a, hf.same j i b]
  exact hd _ _ _

/-- The metric quotient of the pseudometric colimit is canonically isometric
to the physical space, with the quotient map given by `q`. -/
def quotient (h : S.Projection q) : SeparationQuotient S.pseudo ≃ᵢ X :=
  NonexpandingMap.quotientEquiv (X := S.pseudo) q h.onto (fun a b ↦ (h.physical a b).symm)

theorem quotient_mk (a : S.pseudo) : h.quotient (SeparationQuotient.mk a) = q a := rfl

end Projection

end Rescaling

end MathEconLib.VanishingSignals
