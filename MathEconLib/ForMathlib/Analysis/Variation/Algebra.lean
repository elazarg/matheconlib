/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.CalculusImports
public import MathEconLib.ForMathlib.Analysis.FiniteDimensionalImports

/-!
# Derivations on fields of germs

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open Polynomial Filter TrivSqZeroExt
open scoped Filter
noncomputable section
namespace MathEconLib.Variation
set_option maxHeartbeats 800000 in
-- Constructing the scalar tower through the fraction field requires extra elaboration time.
private theorem smooth_of_embed (A K : Type) [CommRing A] [IsDomain A] [CharZero A]
    [Field K] [Algebra A K] (h : Function.Injective (algebraMap A K)) :
    Algebra.FormallySmooth A K := by
  let : Algebra (FractionRing A) K :=
    (IsFractionRing.lift (K := FractionRing A) h).toAlgebra
  let : IsScalarTower A (FractionRing A) K :=
    IsScalarTower.of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap h a).symm
  have : Algebra.FormallySmooth A (FractionRing A) :=
    .of_isLocalization (nonZeroDivisors A)
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' (FractionRing A) K
  have := hx.isAlgebraic_field
  have : Algebra.FormallySmooth (FractionRing A) K :=
    .of_algebraicIndependent_of_isSeparable hx.1
  exact .comp A (FractionRing A) K

private theorem liftDual {A K : Type} [CommRing A] [IsDomain A] [CharZero A] [Field K]
    (e : A →+* K) (he : Function.Injective e) (j : A →+* DualNumber K)
    (hj : ∀ a, (j a).fst = e a) :
    ∃ l : K →+* DualNumber K, (∀ x, (l x).fst = x) ∧ (∀ a, l (e a) = j a) := by
  let : Algebra A K := e.toAlgebra
  let : Algebra A (DualNumber K) := j.toAlgebra
  have : Algebra.FormallySmooth A K := smooth_of_embed A K he
  let p : DualNumber K →ₐ[A] K :=
    { (fstHom K K K).toRingHom with commutes' := hj }
  have hp : Function.Surjective p := fun x => ⟨inl x, rfl⟩
  have hn : IsNilpotent (RingHom.ker p) := ⟨2, kerIdeal_sq K K⟩
  let l := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A K) p hp hn
  exact ⟨l.toRingHom, Algebra.FormallySmooth.liftOfSurjective_apply _ p hp hn, l.commutes⟩

/-- The outer variable is time and the inner variable is the payoff. -/
def specialize {K : Type} [CommRing K] (k : ℝ →+* K) (t y : K) :
    ℝ[X][X] →+* K := eval₂RingHom (eval₂RingHom k y) t

@[simp] theorem specialize_X {K : Type} [CommRing K] (k : ℝ →+* K) (t y : K) :
    specialize k t y X = t := by simp [specialize]

@[simp] theorem specialize_CX {K : Type} [CommRing K] (k : ℝ →+* K) (t y : K) :
    specialize k t y (C X) = y := by simp [specialize]

@[simp] theorem specialize_CC {K : Type} [CommRing K] (k : ℝ →+* K) (t y : K) (r : ℝ) :
    specialize k t y (C (C r)) = k r := by simp [specialize]

theorem specialize_comp {K L : Type} [CommRing K] [CommRing L] (k : ℝ →+* K)
    (t y : K) (g : K →+* L) :
    g.comp (specialize k t y) = specialize (g.comp k) (g t) (g y) := by
  apply Polynomial.ringHom_ext
  · have h : (g.comp (specialize k t y)).comp C =
        (specialize (g.comp k) (g t) (g y)).comp C := by
      apply Polynomial.ringHom_ext <;> simp
    exact fun a => DFunLike.congr_fun h a
  · simp

theorem derivation_of_injective {K : Type} [Field K] (k : ℝ →+* K) (t y : K)
    (hinj : Function.Injective (specialize k t y)) :
    ∃ D : K →+ K, (∀ a b, D (a * b) = a * D b + D a * b) ∧
      (∀ r, D (k r) = 0) ∧ D t = 0 ∧ D y = 1 := by
  let j := specialize ((inlHom K K).comp k) (inl t) ((inl y + inr 1) : DualNumber K)
  have hj : ∀ a, (j a).fst = specialize k t y a := by
    intro a
    have h := DFunLike.congr_fun (specialize_comp ((inlHom K K).comp k)
      (inl t) ((inl y + inr 1) : DualNumber K) (fstHom K K K).toRingHom) a
    have hc : ((fstHom K K K).toRingHom.comp ((inlHom K K).comp k)) = k := rfl
    have hy : (fstHom K K K).toRingHom ((inl y + inr 1) : DualNumber K) = y := by simp
    rw [hy, hc] at h
    exact h
  obtain ⟨l, hl, hle⟩ := liftDual _ hinj j hj
  let D : K →+ K :=
    { toFun := fun x => (l x).snd
      map_zero' := by simp
      map_add' := by simp }
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro a b
    change (l (a * b)).snd = _
    rw [map_mul, DualNumber.snd_mul, hl, hl]
    rfl
  · intro r
    change (l (k r)).snd = _
    rw [← specialize_CC k t y r, hle]
    unfold j
    rw [specialize_CC]
    simp
  · change (l t).snd = _
    rw [← specialize_X k t y, hle]
    unfold j
    rw [specialize_X]
    simp
  · change (l y).snd = _
    rw [← specialize_CX k t y, hle]
    unfold j
    rw [specialize_CX]
    simp

/-- Real functions modulo equality along the ultrafilter. -/
abbrev FieldAt {α : Type} (u : Ultrafilter α) := Germ (u : Filter α) ℝ

/-- Send a function to its germ. -/
def point {α : Type} (u : Ultrafilter α) : (α → ℝ) →+* FieldAt u := Germ.coeRingHom _

/-- Embed real constants into the field of germs. -/
def scalar {α : Type} (u : Ultrafilter α) : ℝ →+* FieldAt u :=
  (point u).comp (RingHom.pi fun _ => RingHom.id ℝ)

theorem scalar_apply {α : Type} (u : Ultrafilter α) (x : ℝ) :
    scalar u x = point u (fun _ => x) := rfl

theorem point_eq {α : Type} (u : Ultrafilter α) {f g : α → ℝ} :
    point u f = point u g ↔ ∀ᶠ i in (u : Filter α), f i = g i := Germ.coe_eq

theorem point_spec {α : Type} (u : Ultrafilter α) (t y : α → ℝ) (P : ℝ[X][X]) :
    specialize (scalar u) (point u t) (point u y) P =
      point u (fun i => specialize (RingHom.id ℝ) (t i) (y i) P) := by
  let c : ℝ →+* (α → ℝ) := RingHom.pi fun _ => RingHom.id ℝ
  have hp : specialize c t y P = fun i => specialize (RingHom.id ℝ) (t i) (y i) P :=
    funext fun i => DFunLike.congr_fun (specialize_comp c t y (Pi.evalRingHom _ i)) P
  rw [← hp]
  exact (DFunLike.congr_fun (specialize_comp c t y (point u)) P).symm

/-- A graph with no common polynomial equation has a generic point over the reals. -/
theorem generic_of_no_equation {α : Type} [Nonempty α] (t y : α → ℝ)
    (h : ∀ P : ℝ[X][X], P ≠ 0 → ∃ i, specialize (RingHom.id ℝ) (t i) (y i) P ≠ 0) :
    ∃ u : Ultrafilter α, Function.Injective
      (specialize (scalar u) (point u t) (point u y)) := by
  let f (p : {p : ℝ[X][X] // p ≠ 0}) :=
    𝓟 {i | specialize (RingHom.id ℝ) (t i) (y i) p.val ≠ 0}
  have d : Directed (· ≥ ·) f := by
    intro p q
    refine ⟨⟨p.val * q.val, mul_ne_zero p.property q.property⟩, ?_, ?_⟩ <;>
      apply principal_mono.mpr <;> intro i hi <;>
      simp only [Set.mem_ofPred_eq, map_mul, ne_eq, mul_eq_zero, not_or] at hi ⊢
    · exact hi.1
    · exact hi.2
  have hf : (⨅ p, f p).NeBot :=
    iInf_neBot_of_directed d fun p => principal_neBot_iff.mpr (h p.val p.property)
  let u := Ultrafilter.of (⨅ p, f p)
  refine ⟨u, (injective_iff_map_eq_zero _).mpr ?_⟩
  intro P hP
  by_contra hn
  have hu : (u : Filter α) ≤ f ⟨P, hn⟩ := (Ultrafilter.of_le _).trans (iInf_le _ _)
  have he : ∀ᶠ i in (u : Filter α), specialize (RingHom.id ℝ) (t i) (y i) P ≠ 0 :=
    le_principal_iff.mp hu
  rw [point_spec, ← map_zero (point u)] at hP
  obtain ⟨i, hi, hi'⟩ := (he.and ((point_eq u).mp hP)).exists
  exact hi hi'

/-- Algebraic rigidity at arbitrary ultrafilters forces a single polynomial equation. -/
theorem polynomial_of_rigidity {α : Type} [Nonempty α] (t y : α → ℝ)
    (h : ∀ (u : Ultrafilter α) (D : FieldAt u →+ FieldAt u),
      (∀ a b, D (a * b) = a * D b + D a * b) → (∀ r, D (scalar u r) = 0) →
      D (point u t) = 0 → D (point u y) ≠ 1) :
    ∃ P : ℝ[X][X], P ≠ 0 ∧ ∀ i, specialize (RingHom.id ℝ) (t i) (y i) P = 0 := by
  by_contra! h'
  obtain ⟨u, hu⟩ := generic_of_no_equation t y h'
  obtain ⟨D, hm, hr, ht, hy⟩ := derivation_of_injective _ _ _ hu
  exact h u D hm hr ht hy

end MathEconLib.Variation
