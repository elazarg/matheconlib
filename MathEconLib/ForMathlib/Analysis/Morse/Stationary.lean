/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.Morse.Descent
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Tactic.Linarith

/-!
# Morse Stationary

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

noncomputable section
namespace MathEconLib.Morse
open Filter Set Topology
open scoped ContDiff
variable {I S : Type} [Fintype I] [DecidableEq I]
local notation "E" => I → ℝ
variable {V : (I → ℝ) → ℝ} {lo hi x y d : I → ℝ} {a : ℝ} {C D T : Set (I → ℝ)}
variable {W : S → (I → ℝ) → ℝ} {l u : S → I → ℝ} {s : S}

/-- Tangent space to the smallest face containing the point. -/
def Tangent (lo hi x v : E) : Prop := ∀ j, j ∉ free lo hi x → v j = 0

omit [DecidableEq I] in
theorem Tangent.feasible (hd : Tangent lo hi x d) : Feasible lo hi x d := by
  intro j
  constructor
  · intro h
    exact (hd j (fun hj => (mem_free.mp hj).1.ne h.symm)).ge
  · intro h
    exact (hd j (fun hj => (mem_free.mp hj).2.ne h)).le

omit [DecidableEq I] in
theorem Tangent.neg (hd : Tangent lo hi x d) : Tangent lo hi x (-d) :=
  fun i hi' => by simp [hd i hi']

private theorem tangent_unit {i : I} (hi' : i ∈ free lo hi x) :
    Tangent lo hi x (Pi.single i 1) :=
  fun j hj => Pi.single_eq_of_ne (show j ≠ i by rintro rfl; exact hj hi') _

theorem Stationary.critical (hs : Stationary V lo hi x) (hx : x ∈ Icc lo hi) :
    x ∈ points V lo hi (free lo hi x) (top hi x) := by
  refine ⟨hx, fixed_endpoint hx, ?_⟩
  intro i hi'
  have ht := tangent_unit hi'
  exact le_antisymm (by simpa using hs _ ht.neg.feasible) (hs _ ht.feasible)

theorem Generic.tangent (hg : Generic W l u)
    (hx : x ∈ Icc (l s) (u s)) (hs : Stationary (W s) (l s) (u s) x)
    (hf : Feasible (l s) (u s) x d) (he : fderiv ℝ (W s) x d ≤ 0) :
    Tangent (l s) (u s) x d := by
  have hn (i : I) (_ : i ∈ Finset.univ) : 0 ≤ fderiv ℝ (W s) x (Pi.single i 1) * d i := by
    have hh : Feasible (l s) (u s) x (d i • (Pi.single i 1 : E)) := by
      intro j
      by_cases hj : j = i
      · subst j
        simpa using hf i
      · simp [Pi.single_eq_of_ne hj]
    simpa [mul_comm] using hs _ hh
  intro i hi'
  rw [expand] at he
  have hh := le_antisymm ((Finset.single_le_sum hn (Finset.mem_univ i)).trans he)
    (hn i (Finset.mem_univ i))
  exact (mul_eq_zero.mp hh).resolve_left (hg.normal_ne (hs.critical hx) hi')

theorem positive_bend (hv : ContDiff ℝ ∞ V)
    (hr : Nondegenerate V (free lo hi x) x)
    (hn : ∀ v, Tangent lo hi x v → 0 ≤ Bend V x v)
    (hd : Tangent lo hi x d) (hne : d ≠ 0) : 0 < Bend V x d := by
  by_contra! h
  have h0 := le_antisymm h (hn d hd)
  apply hne
  refine hr d hd ?_
  intro j hj
  let e : E := Pi.single j 1
  let A := fderiv ℝ (fderiv ℝ V) x
  have he : Tangent lo hi x e := tangent_unit hj
  have hx' (t : ℝ) : Tangent lo hi x (d + t • e) := by
    intro k hk
    simp [hd k hk, he k hk]
  have hs : A e d = A d e :=
    (hv.contDiffAt.isSymmSndFDerivAt (by simp)).eq e d
  let f : ℝ → ℝ := fun t => A (d + t • e) (d + t • e)
  have hl : IsLocalMin f 0 := by
    apply Eventually.of_forall
    intro t
    change A (d + (0 : ℝ) • e) (d + (0 : ℝ) • e) ≤ _
    rw [zero_smul, add_zero, show A d d = 0 from h0]
    exact hn _ (hx' t)
  have he' : HasDerivAt (fun t : ℝ => d + t • e) e 0 := line_derivative e d 0
  have hd' := (A.hasFDerivAt.comp_hasDerivAt 0 he').clm_apply he'
  have hz := hl.hasDerivAt_eq_zero hd'
  simp only [Function.comp_apply, zero_smul, add_zero, hs] at hz
  change A d e = 0
  linarith only [hz]

omit [DecidableEq I] [Fintype I] in
theorem feasible_closed (lo hi x : E) : IsClosed {d | Feasible lo hi x d} := by
  have he : {d | Feasible lo hi x d} =
      ⋂ j, (⋂ (_ : x j = lo j), {d : E | 0 ≤ d j}) ∩
        (⋂ (_ : x j = hi j), {d : E | d j ≤ 0}) := by
    ext d
    simp [Feasible]
  rw [he]
  refine isClosed_iInter fun j => IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply _)
  · exact isClosed_iInter fun _ => isClosed_le (continuous_apply _) continuous_const

omit [DecidableEq I] in
private theorem uniform_positive (hv : ContDiff ℝ ∞ V)
    (h : ∀ d : E, Feasible lo hi x d → d ≠ 0 →
      0 < fderiv ℝ V x d ∨ 0 < Bend V x d) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball x r, ∀ w ∈ Metric.ball x r,
      ∀ d, Feasible lo hi x d → ‖d‖ = 1 → 0 < fderiv ℝ V z d ∨ 0 < Bend V w d := by
  let K := Metric.sphere (0 : E) 1 ∩ {d | Feasible lo hi x d}
  have hk : IsCompact K := (isCompact_sphere _ _).inter_right (feasible_closed _ _ _)
  let U : Set (((E) × (E)) × (E)) :=
    {q | 0 < fderiv ℝ V q.1.1 q.2} ∪ {q | 0 < Bend V q.1.2 q.2}
  have hu : IsOpen U := by
    apply IsOpen.union
    · have h₁ : Continuous (fun q : ((E) × (E)) × (E) => q.1.1) :=
        continuous_fst.comp continuous_fst
      exact isOpen_lt continuous_const
        (((gradient_smooth hv).continuous.comp h₁).clm_apply continuous_snd)
    · have h₂ : Continuous (fun q : ((E) × (E)) × (E) => (q.1.2,q.2)) :=
        (continuous_snd.comp continuous_fst).prodMk continuous_snd
      have h₃ := (continuous_bend hv).comp h₂
      simp only [Function.comp_def] at h₃
      exact isOpen_lt continuous_const h₃
  have hs : ({(x, x)} : Set ((E) × (E))) ×ˢ K ⊆ U := by
    rintro ⟨⟨z,w⟩, d⟩ ⟨he,hd,hf⟩
    change (z, w) = (x, x) at he
    cases he
    have nd : d ≠ 0 := by
      intro h0
      subst d
      simp at hd
    exact h d hf nd
  obtain ⟨A, B, ha, _, hz, hb, hi'⟩ := generalized_tube_lemma isCompact_singleton hk hu hs
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (ha.mem_nhds (hz (mem_singleton _)))
  refine ⟨r, hr, ?_⟩
  intro z hz' w hw' d hf hd
  refine hi' (a := ((z,w),d)) ⟨hball ?_, hb ⟨?_, hf⟩⟩
  · simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using And.intro hz' hw'
  · simpa using hd

omit [DecidableEq I] in
theorem strict_minimum (hv : ContDiff ℝ ∞ V) (hs : Stationary V lo hi x)
    (h : ∀ d : E, Feasible lo hi x d → d ≠ 0 →
      0 < fderiv ℝ V x d ∨ 0 < Bend V x d) :
    ∀ᶠ y in 𝓝 x, y ∈ Icc lo hi → y ≠ x → V x < V y := by
  obtain ⟨r, hr, hh⟩ := uniform_positive hv h
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  intro hy' hn
  let d := NormedSpace.normalize (y - x)
  let b := ‖y - x‖
  have hb : 0 < b := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hbr : b < r := by simpa [Metric.mem_ball, dist_eq_norm, b] using hy
  have hd : ‖d‖ = 1 := NormedSpace.norm_normalize (sub_ne_zero.mpr hn)
  have he : x + b • d = y := by simp [d, b, NormedSpace.norm_smul_normalize]
  have hf : Feasible lo hi x d := by
    intro i
    change (x i = lo i → 0 ≤ b⁻¹ * (y i - x i)) ∧ (x i = hi i → b⁻¹ * (y i - x i) ≤ 0)
    constructor
    · intro he'
      rw [he']
      exact mul_nonneg (inv_nonneg.mpr hb.le) (sub_nonneg.mpr (hy'.1 _))
    · intro he'
      rw [he']
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hb.le) (sub_nonpos.mpr (hy'.2 _))
  have hx' (t : ℝ) (ht : t ∈ Ioo 0 b) : x + t • d ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hd, mul_one,
      Real.norm_eq_abs, abs_of_pos ht.1]
    exact ht.2.trans hbr
  obtain ⟨t, ht, h₁⟩ := line_mean (hv.differentiable (by simp)) x d hb
  obtain ⟨u, hu, h₂⟩ := slope_mean hv x d ht.1
  have hpos : 0 < fderiv ℝ V (x + t • d) d := by
    rcases hh _ (hx' t ht) _ (hx' u ⟨hu.1, hu.2.trans ht.2⟩) d hf hd with hp | hp
    · exact hp
    rw [h₂, lt_div_iff₀ ht.1, zero_mul, sub_pos] at hp
    exact (hs d hf).trans_lt hp
  rwa [h₁, he, lt_div_iff₀ hb, zero_mul, sub_pos] at hpos

theorem Generic.birth_or_negative (hg : Generic W l u) (hv : ContDiff ℝ ∞ (W s))
    (hx : x ∈ Icc (l s) (u s)) (hs : Stationary (W s) (l s) (u s) x) :
    (∀ᶠ y in 𝓝 x, y ∈ Icc (l s) (u s) → y ≠ x → W s x < W s y) ∨
      ∃ d, Tangent (l s) (u s) x d ∧ Bend (W s) x d < 0 := by
  by_cases hn : ∀ v, Tangent (l s) (u s) x v → 0 ≤ Bend (W s) x v
  · left
    refine strict_minimum hv hs fun v hf hv' => ?_
    rcases lt_or_ge 0 (fderiv ℝ (W s) x v) with hp | hp
    · exact .inl hp
    exact .inr (positive_bend hv (hg.regular s _ _ x (hs.critical hx)) hn
      (hg.tangent hx hs hf hp) hv')
  right
  push Not at hn
  exact hn

end MathEconLib.Morse
