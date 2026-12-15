/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Heinz formula in finite dimensions

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

/-! Finite-dimensional Heinz formula for products. The domain need not be a single
coordinate space. Any smooth density vanishing outside the half-unit
ball is allowed. This permits tensor products of the original bumps. -/
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff
noncomputable section
namespace MathEconLib.BrouwerDegree.Heinz

/-- Smooth test density used in the integral formula for degree. -/
structure Density (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Value of the test density. -/
  val : E → ℝ
  smooth : ContDiff ℝ ∞ val
  vanishes : ∀ {y}, 1 / 2 ≤ ‖y‖ → val y = 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (φ : Density E)
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Integral of the pulled back density weighted by the signed Jacobian. -/
def J (F : E → E) (Ω : Set E) : ℝ :=
  ∫ x in Ω, φ.val (F x) * (fderiv ℝ F x).det

section Forms
omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
variable (E) in
/-- Volume form in the chosen finite basis. -/
def vol : E [⋀^Fin (Module.finrank ℝ E)]→L[ℝ] ℝ :=
  { (Module.finBasis ℝ E).det with
    cont := by
      change Continuous (⇑(Module.finBasis ℝ E).det)
      rw [show ⇑(Module.finBasis ℝ E).det = fun v =>
          Matrix.det ((Module.finBasis ℝ E).toMatrix v) from
        funext (Module.Basis.det_apply _)]
      refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
      exact ((Module.finBasis ℝ E).coord i).continuous_of_finiteDimensional.comp
        (continuous_apply j) }

lemma vol_apply (v : Fin (Module.finrank ℝ E) → E) :
    vol E v = (Module.finBasis ℝ E).det v := rfl

lemma vol_comp (L : E →L[ℝ] E) :
    vol E (fun k => L (Module.finBasis ℝ E k)) = L.det := by
  have h := (Module.finBasis ℝ E).det_comp (L : E →ₗ[ℝ] E) (Module.finBasis ℝ E)
  rw [Module.Basis.det_self, mul_one] at h
  exact h

lemma form_succ_eq_zero (α : E [⋀^Fin (Module.finrank ℝ E + 1)]→L[ℝ] ℝ) : α = 0 := by
  ext v
  apply α.toAlternatingMap.map_linearDependent
  intro hv
  have := hv.fintype_card_le_finrank
  simp at this

/-- The `n`-form `φ · vol` on `ℝⁿ`. -/
def omega (y : E) : E [⋀^Fin (Module.finrank ℝ E)]→L[ℝ] ℝ := φ.val y • vol E

/-- The pullback `H^*(φ · vol)`, an `n`-form on `ℝ × ℝⁿ`. -/
def beta (H : ℝ × E → E) (q : ℝ × E) :
    (ℝ × E) [⋀^Fin (Module.finrank ℝ E)]→L[ℝ] ℝ :=
  (omega φ (H q)).compContinuousLinearMap (fderiv ℝ H q)

open Classical in
/-- `beta` cut off to `0` outside `ℝ × Ω`. -/
def betaC (H : ℝ × E → E) (Ω : Set E) (q : ℝ × E) :
    (ℝ × E) [⋀^Fin (Module.finrank ℝ E)]→L[ℝ] ℝ :=
  if q.2 ∈ Ω then beta φ H q else 0

variable {H : ℝ × E → E} {Ω : Set E}

lemma beta_apply (q : ℝ × E) (u : Fin (Module.finrank ℝ E) → ℝ × E) :
    beta φ H q u = φ.val (H q) * vol E (fun i => fderiv ℝ H q (u i)) := by
  simp [beta, omega, Function.comp_def]

lemma contDiff_beta_apply (hH : ContDiff ℝ ∞ H) (u : Fin (Module.finrank ℝ E) → ℝ × E) :
    ContDiff ℝ ∞ (fun q => beta φ H q u) := by
  simp_rw [beta_apply]
  refine (φ.smooth.comp hH).mul ?_
  exact (vol E).toContinuousMultilinearMap.contDiff.comp
    (contDiff_pi.2 fun i => (hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

lemma differentiable_beta (hH : ContDiff ℝ ∞ H) : Differentiable ℝ (beta φ H) := by
  intro q
  have h1 : DifferentiableAt ℝ (fun q => omega φ (H q)) q :=
    (((φ.smooth.differentiable (by simp)).comp (hH.differentiable (by simp))).smul_const
      (vol E)) q
  have h2 : DifferentiableAt ℝ (fderiv ℝ H) q :=
    (hH.fderiv_right (m := ∞) (by simp)).differentiable (by simp) q
  exact (h1.hasFDerivAt.continuousAlternatingMapCompContinuousLinearMap
    h2.hasFDerivAt).differentiableAt

lemma beta_eq_zero {q : ℝ × E} (hq : 1 / 2 ≤ ‖H q‖) : beta φ H q = 0 := by
  ext u; simp [beta, omega, φ.vanishes hq]

lemma betaC_eventually (hH : ContDiff ℝ ∞ H) (hΩ : IsOpen Ω)
    (hfr : ∀ t, ∀ x ∈ frontier Ω, 1 ≤ ‖H (t, x)‖) (q : ℝ × E) :
    betaC φ H Ω =ᶠ[𝓝 q] beta φ H ∨ betaC φ H Ω =ᶠ[𝓝 q] 0 := by
  by_cases hq : q.2 ∈ closure Ω
  · left
    by_cases hq' : q.2 ∈ Ω
    · filter_upwards [(hΩ.preimage continuous_snd).mem_nhds hq'] with p hp
      simp [betaC, show p.2 ∈ Ω from hp]
    · have hf : q.2 ∈ frontier Ω := by rw [frontier, hΩ.interior_eq]; exact ⟨hq, hq'⟩
      have h1 := hfr q.1 q.2 hf
      have hU : IsOpen {p : ℝ × E | 1 / 2 < ‖H p‖} :=
        isOpen_lt continuous_const hH.continuous.norm
      filter_upwards [hU.mem_nhds (show 1 / 2 < ‖H q‖ by linarith)] with p hp
      have : beta φ H p = 0 := beta_eq_zero φ (le_of_lt hp)
      simp [betaC, this]
  · right
    filter_upwards [(isClosed_closure.isOpen_compl.preimage continuous_snd).mem_nhds hq] with p hp
    have : p.2 ∉ Ω := fun h => hp (subset_closure h)
    simp [betaC, this]

lemma contDiff_betaC_apply (hH : ContDiff ℝ ∞ H) (hΩ : IsOpen Ω)
    (hfr : ∀ t, ∀ x ∈ frontier Ω, 1 ≤ ‖H (t, x)‖) (u : Fin (Module.finrank ℝ E) → ℝ × E) :
    ContDiff ℝ ∞ (fun q => betaC φ H Ω q u) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  rcases betaC_eventually φ hH hΩ hfr q with h | h
  · exact (contDiff_beta_apply φ hH u).contDiffAt.congr_of_eventuallyEq
      (h.mono fun p hp => by simp [hp])
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (h.mono fun p hp => by simp [hp])

lemma differentiable_betaC (hH : ContDiff ℝ ∞ H) (hΩ : IsOpen Ω)
    (hfr : ∀ t, ∀ x ∈ frontier Ω, 1 ≤ ‖H (t, x)‖) : Differentiable ℝ (betaC φ H Ω) := by
  intro q
  rcases betaC_eventually φ hH hΩ hfr q with h | h
  · exact (differentiable_beta φ hH q).congr_of_eventuallyEq h
  · exact (differentiableAt_const _).congr_of_eventuallyEq h

omit [FiniteDimensional ℝ E] in
lemma extDeriv_zero' (q : ℝ × E) :
    extDeriv (0 : ℝ × E → (ℝ × E) [⋀^Fin (Module.finrank ℝ E)]→L[ℝ] ℝ) q = 0 := by
  have := extDeriv_smul (x := q) (0 : ℝ) (0 : ℝ × E → (ℝ × E) [⋀^Fin (Module.finrank ℝ E)]→L[ℝ] ℝ)
  simpa using this

lemma extDeriv_betaC (hH : ContDiff ℝ ∞ H) (hΩ : IsOpen Ω)
    (hfr : ∀ t, ∀ x ∈ frontier Ω, 1 ≤ ‖H (t, x)‖) (q : ℝ × E) :
    extDeriv (betaC φ H Ω) q = 0 := by
  rcases betaC_eventually φ hH hΩ hfr q with h | h
  · rw [h.extDeriv_eq]
    have hω : DifferentiableAt ℝ (omega φ) (H q) :=
      ((φ.smooth.differentiable (by simp)).smul_const (vol E)) (H q)
    change extDeriv (fun q => (omega φ (H q)).compContinuousLinearMap (fderiv ℝ H q)) q = 0
    rw [extDeriv_pullback hω hH.contDiffAt (r := ∞) (by simp),
      form_succ_eq_zero (extDeriv (omega φ) (H q))]
    ext u; simp
  · rw [h.extDeriv_eq, extDeriv_zero']

variable (E) in
/-- The time direction and the chosen basis on the product space. -/
def tv : Fin (Module.finrank ℝ E + 1) → ℝ × E :=
  Fin.cons ((1 : ℝ), (0 : E)) (fun k => ((0 : ℝ), Module.finBasis ℝ E k))

@[simp] lemma tv_zero : tv E 0 = ((1 : ℝ), 0) := rfl

@[simp] lemma tv_succ (k : Fin (Module.finrank ℝ E)) :
  tv E k.succ = ((0 : ℝ), Module.finBasis ℝ E k) := rfl

lemma removeNth_zero_tv : Fin.removeNth 0 (tv E) = fun k => ((0 : ℝ), Module.finBasis ℝ E k) := by
  rw [Fin.removeNth_zero]; rfl

lemma key_identity (hH : ContDiff ℝ ∞ H) (hΩ : IsOpen Ω)
    (hfr : ∀ t, ∀ x ∈ frontier Ω, 1 ≤ ‖H (t, x)‖) (q : ℝ × E) :
    fderiv ℝ (fun p => betaC φ H Ω p (fun k => ((0 : ℝ), Module.finBasis ℝ E k))) q ((1 : ℝ), 0) =
      -∑ k : Fin (Module.finrank ℝ E), (-1 : ℝ) ^ (k.val + 1) *
        fderiv ℝ (fun p => betaC φ H Ω p (k.succ.removeNth (tv E))) q
          ((0 : ℝ), Module.finBasis ℝ E k) := by
  have h := extDeriv_apply (differentiable_betaC φ hH hΩ hfr q) (tv E)
  rw [extDeriv_betaC φ hH hΩ hfr q, Fin.sum_univ_succ] at h
  simp only [removeNth_zero_tv, tv_zero,
    tv_succ, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, zsmul_eq_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

omit [FiniteDimensional ℝ E] in
lemma fderiv_slice {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ × E → G} {t : ℝ} {x : E} (hf : DifferentiableAt ℝ f (t, x)) :
    fderiv ℝ (fun y => f (t, y)) x = (fderiv ℝ f (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ _) :=
  (hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv

end Forms
variable {H : ℝ × E → E} {Ω : Set E}

lemma integral_fderiv_eq_zero {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (v : E) :
    Integrable (fun x => fderiv ℝ u x v) ∧ ∫ x, fderiv ℝ u x v = 0 := by
  have hi : Integrable (fun x => fderiv ℝ u x v) :=
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  refine ⟨hi, ?_⟩
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ => (1 : ℝ)) (g := u) (v := v) (by simp) (by simpa using hi)
    (by simpa using hu.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => differentiableAt_const _) (fun x _ => hu.differentiable one_ne_zero x)
  simpa using this

omit [Measure.IsAddHaarMeasure (volume : Measure E)] in
lemma slice_eq_J (hH : ContDiff ℝ ∞ H) (hΩ : IsOpen Ω) (t : ℝ) :
    ∫ x, betaC φ H Ω (t, x) (fun k => ((0 : ℝ), Module.finBasis ℝ E k)) =
      J φ (fun x => H (t, x)) Ω := by
  rw [J, ← integral_indicator hΩ.measurableSet]
  congr 1
  ext x
  by_cases hx : x ∈ Ω
  · rw [indicator_of_mem hx, fderiv_slice ((hH.differentiable (by simp)) _), ← vol_comp]
    simp [betaC, hx, beta_apply]
  · simp [betaC, hx]

theorem J_homotopy_aux (hH : ContDiff ℝ ∞ H) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hfr : ∀ t, ∀ x ∈ frontier Ω, 1 ≤ ‖H (t, x)‖) :
    J φ (fun x => H (0, x)) Ω = J φ (fun x => H (1, x)) Ω := by
  obtain ⟨g, hg_def⟩ : ∃ g : ℝ × E → ℝ,
      g = fun p => betaC φ H Ω p (fun k => ((0 : ℝ), Module.finBasis ℝ E k)) := ⟨_, rfl⟩
  have hg : ContDiff ℝ ∞ g := hg_def ▸ contDiff_betaC_apply φ hH hΩ hfr _
  have hz : ∀ (u : Fin (Module.finrank ℝ E) → ℝ × E) (p : ℝ × E), p.2 ∉ Ω →
      betaC φ H Ω p u = 0 := by
    intro u p hp; simp [betaC, hp]
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  have hK : IsCompact (closure Ω) := hb.isCompact_closure
  have hz' : ∀ p : ℝ × E, p.2 ∉ closure Ω → fderiv ℝ g p = 0 := by
    intro p hp
    have : g =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(isClosed_closure.isOpen_compl.preimage continuous_snd).mem_nhds hp]
        with p' hp'
      rw [hg_def]
      exact hz _ p' (fun h => hp' (subset_closure h))
    rw [this.fderiv_eq]; simp
  have hslice : ∀ t : ℝ, Continuous fun x : E => (t, x) :=
    fun t => continuous_const.prodMk continuous_id
  have hF'c : Continuous fun p : ℝ × E => fderiv ℝ g p ((1 : ℝ), 0) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hderiv : ∀ t, HasDerivAt (fun s => ∫ x, g (s, x)) 0 t := by
    intro t
    obtain ⟨C, hC⟩ :=
      ((isCompact_closedBall t 1).prod hK).exists_bound_of_continuousOn hF'c.continuousOn
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun s x => g (s, x)) (F' := fun s x => fderiv ℝ g (s, x) ((1 : ℝ), 0))
        (x₀ := t) (bound := (closure Ω).indicator fun _ => C)
      (ball_mem_nhds t one_pos)
      (Eventually.of_forall fun s => (hg.continuous.comp (hslice s)).aestronglyMeasurable)
      ((hg.continuous.comp (hslice t)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hK fun x hx => by
          rw [hg_def]; exact hz _ _ fun h => hx (subset_closure h)))
      (hF'c.comp (hslice t)).aestronglyMeasurable
      (Eventually.of_forall fun x s hs => by
        by_cases hx : x ∈ closure Ω
        · rw [indicator_of_mem hx]
          exact hC (s, x) ⟨ball_subset_closedBall hs, hx⟩
        · rw [indicator_of_notMem hx]
          simp [hz' (s, x) hx])
      ((continuousOn_const.integrableOn_compact hK).integrable_indicator
        isClosed_closure.measurableSet)
      (Eventually.of_forall fun x s _ => by
        have := ((hg.differentiable (by simp)) (s, x)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
        exact this)
    convert h.2 using 1
    have hint : ∀ x, fderiv ℝ g (t, x) ((1 : ℝ), 0) =
        -∑ k : Fin (Module.finrank ℝ E), (-1 : ℝ) ^ (k.val + 1) *
        fderiv ℝ (fun y => betaC φ H Ω (t, y) (k.succ.removeNth (tv E))) x
          (Module.finBasis ℝ E k) := by
      intro x
      rw [hg_def, key_identity φ hH hΩ hfr (t, x)]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [fderiv_slice ((contDiff_betaC_apply φ hH hΩ hfr _).differentiable (by simp) _)]
      rfl
    have hu : ∀ k : Fin (Module.finrank ℝ E), Integrable (fun x =>
          fderiv ℝ (fun y => betaC φ H Ω (t, y) (k.succ.removeNth (tv E))) x
            (Module.finBasis ℝ E k)) ∧
        ∫ x, fderiv ℝ (fun y => betaC φ H Ω (t, y) (k.succ.removeNth (tv E))) x
          (Module.finBasis ℝ E k)
          = 0 := fun k =>
      integral_fderiv_eq_zero
        (((contDiff_betaC_apply φ hH hΩ hfr _).comp
          (contDiff_const.prodMk contDiff_id)).of_le (by simp))
        (HasCompactSupport.intro hK fun x hx => hz _ _ fun h => hx (subset_closure h)) _
    simp_rw [hint]
    rw [integral_neg, integral_finsetSum _ fun k _ => (hu k).1.const_mul _]
    simp [integral_const_mul, (hu _).2]
  have hconst := is_const_of_deriv_eq_zero (f := fun s => ∫ x, g (s, x))
    (fun t => (hderiv t).differentiableAt) (fun t => (hderiv t).deriv) 0 1
  rw [← slice_eq_J φ hH hΩ 0, ← slice_eq_J φ hH hΩ 1]
  rw [hg_def] at hconst
  exact hconst

/-- **Smooth homotopy invariance** of Heinz's integral. -/
theorem J_homotopy {H : ℝ × E → E} (hH : ContDiff ℝ ∞ H)
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hfr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, 1 ≤ ‖H (t, x)‖) :
    J φ (fun x => H (0, x)) Ω = J φ (fun x => H (1, x)) Ω := by
  have hH' : ContDiff ℝ ∞ (fun p : ℝ × E => H (Real.smoothTransition p.1, p.2)) :=
    hH.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have h := J_homotopy_aux φ hH' hΩ hb fun t x hx =>
    hfr _ ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩ x hx
  simpa [Real.smoothTransition.zero, Real.smoothTransition.one] using h

end MathEconLib.BrouwerDegree.Heinz
