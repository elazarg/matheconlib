/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.Variation.Algebra

/-!
# Bounded variation from a bound on crossings

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

noncomputable section
namespace MathEconLib.Variation
open Polynomial Filter MeasureTheory Set
open scoped ENNReal

private theorem eval_spec (t y : ℝ) (P : ℝ[X][X]) :
    specialize (RingHom.id ℝ) t y P = eval t (P.map (evalRingHom y)) := by
  have he : eval₂RingHom (RingHom.id ℝ) y = evalRingHom y :=
    RingHom.ext fun _ => eval₂_id
  rw [specialize, he]
  exact eval₂_eq_eval_map _

open Classical in
private theorem crossings {f : ℝ → ℝ} (hc : ContinuousOn f (Ioi 0))
    {P : ℝ[X][X]} (hr : ∀ t, 0 < t → specialize (RingHom.id ℝ) t (f t) P = 0)
    {u : ℕ → ℝ} (hm : Monotone u) (hp : ∀ i, 0 < u i) (n : ℕ)
    (y : ℝ) (hy : P.map (evalRingHom y) ≠ 0) :
    ((Finset.range n).filter (fun i => y ∈ uIoo (f (u i)) (f (u (i+1))))).card ≤
      P.natDegree := by
  have ht (i : ℕ) (hi : y ∈ uIoo (f (u i)) (f (u (i+1)))) :
      ∃ t, t ∈ Ioo (u i) (u (i+1)) ∧ f t = y := by
    have hc' : ContinuousOn f (Icc (u i) (u (i+1))) :=
      hc.mono fun _ hx => (hp i).trans_le hx.1
    rcases le_total (f (u i)) (f (u (i+1))) with he | he
    · rw [uIoo_of_le he] at hi
      exact intermediate_value_Ioo (hm i.le_succ) hc' hi
    · rw [uIoo_of_ge he] at hi
      exact intermediate_value_Ioo' (hm i.le_succ) hc' hi
  choose! t ht using ht
  let R := P.map (evalRingHom y)
  refine le_trans (b := R.roots.toFinset.card) ?_
    ((Multiset.toFinset_card_le _).trans ((card_roots' R).trans natDegree_map_le))
  apply Finset.card_le_card_of_injOn t
  · intro i hi
    obtain ⟨hit, hity⟩ := ht i (Finset.mem_filter.mp hi).2
    have hz := hr (t i) ((hp i).trans hit.1)
    rw [hity, eval_spec] at hz
    exact Multiset.mem_toFinset.mpr ((mem_roots hy).mpr hz)
  · intro i hi j hj hij
    obtain ⟨h₁, h₂⟩ := (ht i (Finset.mem_filter.mp hi).2).1
    obtain ⟨h₃, h₄⟩ := (ht j (Finset.mem_filter.mp hj).2).1
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim ((h₂.trans_le (hm h) |>.trans h₃).ne hij)
    · exact h
    · exact False.elim ((h₄.trans_le (hm h) |>.trans h₁).ne hij.symm)

private theorem ae_nonzero {P : ℝ[X][X]} (hp : P ≠ 0) :
    ∀ᵐ y : ℝ, P.map (evalRingHom y) ≠ 0 := by
  apply ae_iff.mpr
  refine measure_mono_null (t := (P.leadingCoeff.roots.toFinset : Set ℝ)) ?_
    ((Finset.finite_toSet _).measure_zero volume)
  intro y hy
  have hz : P.map (evalRingHom y) = 0 := by simpa using hy
  have ht := congrArg (fun q : ℝ[X] => q.coeff P.natDegree) hz
  simp only [coeff_map, coeff_zero] at ht
  exact Multiset.mem_toFinset.mpr ((mem_roots (leadingCoeff_ne_zero.mpr hp)).mpr ht)

/-- Almost every level is attained at most `P.natDegree` times. Integrating
the number of crossings bounds the variation on the entire positive half-line. -/
theorem boundedVariation_of_polynomial {f : ℝ → ℝ} (hc : ContinuousOn f (Ioi 0))
    {B : ℝ} (hb : ∀ t, 0 < t → |f t| ≤ B)
    {P : ℝ[X][X]} (hp : P ≠ 0)
    (hr : ∀ t, 0 < t → specialize (RingHom.id ℝ) t (f t) P = 0) :
    BoundedVariationOn f (Ioi 0) := by
  let k := (P.natDegree : ℝ≥0∞)
  let J := Icc (-B) B
  have hfin : k * volume J ≠ ∞ := by
    apply ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    rw [show J = _ from rfl, Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  suffices eVariationOn f (Ioi 0) ≤ k * volume J from
    ne_of_lt (this.trans_lt (lt_top_iff_ne_top.mpr hfin))
  apply iSup_le
  rintro ⟨n, u, hm, hu⟩
  let T (i : ℕ) := uIoo (f (u i)) (f (u (i+1)))
  let W (i : ℕ) : ℝ → ℝ≥0∞ := (T i).indicator 1
  have ht (i : ℕ) : MeasurableSet (T i) := measurableSet_Ioo
  have hw (i : ℕ) : ∫⁻ y, W i y = edist (f (u (i+1))) (f (u i)) := by
    rw [lintegral_indicator_one (ht i), Real.volume_uIoo, edist_dist, Real.dist_eq]
  have hw' (i : ℕ) : Measurable (W i) := measurable_const.indicator (ht i)
  have hj : MeasurableSet J := measurableSet_Icc
  change (∑ i ∈ Finset.range n, edist (f (u (i+1))) (f (u i))) ≤ _
  simp_rw [← hw]
  rw [← lintegral_finsetSum _ (fun i _ => hw' i), ← setLIntegral_const,
    ← lintegral_indicator hj]
  apply lintegral_mono_ae
  filter_upwards [ae_nonzero hp] with y hy
  by_cases h : y ∈ J
  · rw [indicator_of_mem h]
    change (∑ i ∈ Finset.range n, (T i).indicator (1 : ℝ → ℝ≥0∞) y) ≤ k
    simp only [Set.indicator, Pi.one_apply, Finset.sum_boole]
    exact Nat.cast_le.mpr (crossings hc hr hm hu n y hy)
  · rw [indicator_of_notMem h]
    have hn (i : ℕ) : y ∉ T i := by
      have hb' (j : ℕ) : f (u j) ∈ J := abs_le.mp (hb _ (hu j))
      exact fun hi => h ((uIcc_subset_Icc (hb' i) (hb' (i+1))) (Ioo_subset_Icc_self hi))
    simp [W, hn]

end MathEconLib.Variation
