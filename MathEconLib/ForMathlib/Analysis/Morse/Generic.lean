/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Morse Generic

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

noncomputable section
namespace MathEconLib.Morse
open Filter Set Topology MeasureTheory TopologicalSpace
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- For a generic target, any point in its fiber has small neighborhoods
whose images contain a neighborhood of the target. Avoid the frontiers
of images of a countable family of compact neighborhoods. -/
theorem generic_image {X : Type} [MetricSpace X] [ProperSpace X] [SecondCountableTopology X]
    {Z : Set X} (hz : IsClosed Z) {F : X → E} (hf : Continuous F) :
    ∀ᶠ p in residual E, ∀ x ∈ Z, F x = p → ∀ A ∈ 𝓝 x, F '' (Z ∩ A) ∈ 𝓝 p := by
  obtain ⟨B, hc, _, hb⟩ := exists_countable_basis X
  have he : ∀ᶠ p in residual E, ∀ b ∈ B, IsCompact (closure b) →
      p ∉ frontier (F '' (Z ∩ closure b)) := by
    refine (eventually_countable_ball hc).mpr fun b _ => ?_
    by_cases h : IsCompact (closure b)
    · have hcl := ((h.inter_left hz).image hf).isClosed
      have hm := (isClosed_frontier.isNowhereDense_iff.mpr (interior_frontier hcl)).isMeagre
      exact Eventually.mono (show ∀ᶠ p in residual E, p ∉ _ from hm) fun _ hp _ => hp
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [he] with p hp
  intro x hx hfx A ha
  obtain ⟨b, ⟨hxb, hbB⟩, hs⟩ := (hb.nhds_basis_closure x).mem_iff.mp
    (inter_mem ha (Metric.closedBall_mem_nhds x (show (0 : ℝ) < 1 from zero_lt_one)))
  have hb' : IsCompact (closure b) :=
    (isCompact_closedBall x 1).of_isClosed_subset isClosed_closure (hs.trans inter_subset_right)
  have ht : p ∈ F '' (Z ∩ closure b) := ⟨x, ⟨hx, subset_closure hxb⟩, hfx⟩
  have hm := (mem_interior_iff_notMem_frontier ht).mpr (hp b hbB hb')
  exact mem_of_superset (mem_interior_iff_mem_nhds.mp hm)
    (image_mono (inter_subset_inter Subset.rfl (hs.trans inter_subset_left)))

private theorem generic_avoid [MeasurableSpace E] [BorelSpace E]
    {Z : Set E} (hz : IsClosed Z) {F : E → E} (hf : Continuous F)
    (hzero : (Measure.addHaar : Measure E) (F '' Z) = 0) :
    ∀ᶠ p in residual E, ∀ x ∈ Z, F x ≠ p := by
  filter_upwards [generic_image hz hf] with p hp
  intro x hx hfx
  have hn := hp x hx hfx univ univ_mem
  rw [inter_univ] at hn
  have hi := mem_interior_iff_mem_nhds.mpr hn
  exact isOpen_interior.measure_ne_zero Measure.addHaar ⟨p, hi⟩
    (measure_mono_null interior_subset hzero)

theorem generic_regular {F : E → E} (hf : ContDiff ℝ 1 F) :
    ∀ᶠ p in residual E, ∀ x, F x = p → (fderiv ℝ F x).det ≠ 0 := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let Z := {x | (fderiv ℝ F x).det = 0}
  have hz : IsClosed Z :=
    isClosed_eq (ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv one_ne_zero))
      continuous_const
  have hzero : (Measure.addHaar : Measure E) (F '' Z) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero Measure.addHaar
      (f' := fderiv ℝ F)
      (fun x _ => (hf.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
      (fun _ hx => hx)
  filter_upwards [generic_avoid hz hf.continuous hzero] with p hp
  exact fun x h hx => hp x hx h

private theorem inverse_exists {F : E → E} (hf : ContDiff ℝ 1 F)
    {x : E} (hx : (fderiv ℝ F x).det ≠ 0) :
    ∃ B : E → E, (∀ᶠ z in 𝓝 x, B (F z) = z) ∧
      ∀ (J : E → ℝ) (L : E →L[ℝ] ℝ),
      HasFDerivAt J (L.comp (fderiv ℝ F x)) x → HasFDerivAt (J ∘ B) L (F x) := by
  let e := (fderiv ℝ F x).toContinuousLinearEquivOfDetNeZero hx
  have he : (e : E →L[ℝ] E) = fderiv ℝ F x :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ hx
  have hd : HasFDerivAt F (e : E →L[ℝ] E) x := by
    rw [he]
    exact (hf.differentiable one_ne_zero x).hasFDerivAt
  have h := hf.contDiffAt.hasStrictFDerivAt hd one_ne_zero
  let B := h.localInverse F e x
  refine ⟨B, h.eventually_left_inverse, ?_⟩
  intro J L hJ
  have hJ' : HasFDerivAt J (L.comp (e : E →L[ℝ] E)) (B (F x)) := by
    rw [show B (F x) = x from h.localInverse_apply_image, he]
    exact hJ
  have hc := hJ'.comp (F x) h.to_localInverse.hasFDerivAt
  have hL : (L.comp (e : E →L[ℝ] E)).comp (e.symm : E →L[ℝ] E) = L := by
    ext z
    simp
  rw [hL] at hc
  exact hc

theorem finite_regular_fiber {F : E → E} (hf : ContDiff ℝ 1 F)
    {p : E} (hp : ∀ x, F x = p → (fderiv ℝ F x).det ≠ 0)
    {K : Set E} (hk : IsCompact K) : (K ∩ {x | F x = p}).Finite := by
  apply (hk.inter_right (isClosed_eq hf.continuous continuous_const)).finite
  apply IsDiscrete.of_nhdsWithin
  intro x hx
  obtain ⟨B, hb, _⟩ := inverse_exists hf (hp x hx.2)
  have he : B p = x := (congrArg B hx.2.symm).trans hb.self_of_nhds
  apply le_pure_iff.mpr
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hb] with z hz hz'
  exact hz'.symm.trans ((congrArg B hz.2).trans he)

theorem generic_no_boundary {F : E → E} (hf : ContDiff ℝ 1 F)
    {Z : Set E} (hz : IsClosed Z) (hem : interior Z = ∅) :
    ∀ᶠ p in residual E, ∀ x ∈ Z, F x ≠ p := by
  filter_upwards [generic_image hz hf.continuous, generic_regular hf] with p hp hr
  intro x hx hfx
  obtain ⟨B, hb, _⟩ := inverse_exists hf (hr x hfx)
  have he := hp x hx hfx {z | B (F z) = z} hb
  rw [← hfx] at he
  have hl := (hf.continuous.continuousAt (x := x)).preimage_mem_nhds he
  have hm : Z ∈ 𝓝 x := by
    filter_upwards [hb, hl] with z hz' h
    obtain ⟨y, ⟨hy, hy'⟩, heq⟩ := h
    have eq : z = y := hz'.symm.trans ((congrArg B heq.symm).trans hy')
    exact eq.symm ▸ hy
  exact Set.notMem_empty x (hem ▸ (mem_interior_iff_mem_nhds.mpr hm))

/-- If two regular inverse branches have equal heights at a generic parameter,
the corresponding derivatives of the heights agree. This handles coincidences
between different maps and between distinct branches of the same map. -/
theorem generic_coincidence {F G : E → E} (hf : ContDiff ℝ 1 F) (hg : ContDiff ℝ 1 G)
    {J K : E → ℝ} {L M : E → E →L[ℝ] ℝ}
    (hj : ∀ x, HasFDerivAt J ((L x).comp (fderiv ℝ F x)) x)
    (hk : ∀ y, HasFDerivAt K ((M y).comp (fderiv ℝ G y)) y) :
    ∀ᶠ p in residual E, ∀ x y, F x = p → G y = p → J x = K y → L x = M y := by
  let Z : Set (E × E) := {z | F z.1 = G z.2} ∩ {z | J z.1 = K z.2}
  have hjc : Continuous J := continuous_iff_continuousAt.mpr fun x => (hj x).continuousAt
  have hkc : Continuous K := continuous_iff_continuousAt.mpr fun x => (hk x).continuousAt
  have hz : IsClosed Z :=
    (isClosed_eq (hf.continuous.comp continuous_fst) (hg.continuous.comp continuous_snd)).inter
      (isClosed_eq (hjc.comp continuous_fst) (hkc.comp continuous_snd))
  filter_upwards [generic_regular hf, generic_regular hg,
    generic_image hz (hf.continuous.comp continuous_fst)] with p hr hs hp
  intro x y hx hy he
  obtain ⟨B, hb, hb'⟩ := inverse_exists hf (hr x hx)
  obtain ⟨C, hc, hc'⟩ := inverse_exists hg (hs y hy)
  have hJ := hb' J (L x) (hj x)
  have hK := hc' K (M y) (hk y)
  rw [hx] at hJ
  rw [hy] at hK
  have hi := hp (x, y) ⟨hx.trans hy.symm, he⟩ hx
    ({z | B (F z) = z} ×ˢ {z | C (G z) = z}) (prod_mem_nhds hb hc)
  apply hJ.unique
  apply hK.congr_of_eventuallyEq
  filter_upwards [hi] with q hq
  obtain ⟨⟨a,b⟩, ⟨⟨hfg, hjk⟩, hab, hbc⟩, hqa⟩ := hq
  change F a = q at hqa
  change F a = G b at hfg
  change B (F a) = a at hab
  change C (G b) = b at hbc
  change J (B q) = K (C q)
  rw [← hqa, hab, hfg, hbc]
  exact hjk

end MathEconLib.Morse
