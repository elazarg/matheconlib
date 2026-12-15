/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.FiniteDimensionalImports

/-!
# Exit Ratio

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

/-! Nested tests §6 and signed lift §1. At a fixed transition kernel,
the rectangular support condition gives a uniform ratio in neighborhoods
of an entire compact family. No lower bound on new action masses is used. -/
noncomputable section
namespace MathEconLib.Probability.ExitRatio
open Filter Topology Finset
variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)]
/-- One array of weights for each coordinate. -/
abbrev Marginals (A : I → Type) := ∀ i, A i → ℝ
/-- Simultaneous choice of one value for every coordinate. -/
abbrev Corner (A : I → Type) := ∀ i, A i

/-- All entries of the marginal arrays lie in the unit interval. -/
def InBox (y : Marginals A) : Prop := ∀ i a, 0 ≤ y i a ∧ y i a ≤ 1

/-- Product weight of a joint outcome. -/
def mass (y : Marginals A) (q : Corner A) : ℝ := ∏ i, y i (q i)

/-- Sum of values weighted by the product masses. -/
def prob (f : Corner A → ℝ) (y : Marginals A) : ℝ := ∑ q, mass y q * f q

/-- If q reaches a removed state, its support enlargement must contain
a corner that reaches the exterior. -/
def Rectangle (f g : Corner A → ℝ) (x : Marginals A) : Prop :=
  ∀ q, 0 < f q → ∃ d, 0 < g d ∧ ∀ i, d i = q i ∨ 0 < x i (d i)

variable {f g : Corner A → ℝ} {x : Marginals A}

theorem prob_nonneg (hg : ∀ q, 0 ≤ g q) {y : Marginals A} (hy : InBox y) :
    0 ≤ prob g y :=
  sum_nonneg fun d _ => mul_nonneg (prod_nonneg fun i _ => (hy i (d i)).1) (hg d)

theorem one_corner (hg : ∀ q, 0 ≤ g q) (h : Rectangle f g x) (q : Corner A) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ᶠ y in 𝓝 x, InBox y → mass y q * f q ≤ k * prob g y := by
  classical
  by_cases pos : 0 < f q
  · obtain ⟨d, gd, hd⟩ := h q pos
    let u : Marginals A → I → ℝ := fun y i => if d i = q i then 1 else y i (d i)
    let w : Marginals A → ℝ := fun y => (∏ i, u y i) * g d
    have ux (i : I) : 0 < u x i := by
      unfold u
      split
      · exact zero_lt_one
      · next neq => exact (hd i).resolve_left neq
    have pw : 0 < w x := mul_pos (prod_pos fun i _ => ux i) gd
    have cu (i : I) : Continuous (fun y => u y i) := by
      by_cases eq : d i = q i
      · simp only [u, ite_eq_left eq]
        exact continuous_const
      · simp only [u, ite_eq_right eq]
        exact (continuous_apply (d i)).comp (continuous_apply i)
    have cw : Continuous w :=
      (continuous_finsetProd _ fun i _ => cu i).mul continuous_const
    have half := half_pos pw
    refine ⟨f q / (w x / 2), (div_pos pos half).le, ?_⟩
    filter_upwards [cw.continuousAt.eventually (lt_mem_nhds (half_lt_self pw))] with y yp
    intro hy
    have mpos : 0 ≤ mass y q := prod_nonneg fun i _ => (hy i (q i)).1
    have lower : mass y q * w y ≤ prob g y := by
      unfold w mass
      rw [← mul_assoc, ← prod_mul_distrib]
      apply le_trans _ (single_le_sum (f := fun b => mass y b * g b)
        (fun b _ => mul_nonneg (prod_nonneg fun i _ => (hy i (b i)).1) (hg b)) (mem_univ d))
      apply mul_le_mul_of_nonneg_right _ gd.le
      apply prod_le_prod₀
      · intro i _
        apply mul_nonneg (hy i (q i)).1
        unfold u
        split
        · exact zero_le_one
        · exact (hy i (d i)).1
      · intro i _
        unfold u
        split
        · next eq => simp [eq]
        · exact mul_le_of_le_one_left (hy i (d i)).1 (hy i (q i)).2
    have scale := (mul_le_mul_of_nonneg_left (le_of_lt yp) mpos).trans lower
    rw [div_mul_eq_mul_div, le_div_iff₀ half, mul_comm (mass y q), mul_assoc]
    exact mul_le_mul_of_nonneg_left scale pos.le
  · refine ⟨0, le_rfl, Eventually.of_forall fun y hy => ?_⟩
    rw [zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (prod_nonneg fun i _ => (hy i (q i)).1)
      (le_of_not_gt pos)

theorem local_ratio (hg : ∀ q, 0 ≤ g q) (h : Rectangle f g x) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ᶠ y in 𝓝 x, InBox y → prob f y ≤ k * prob g y := by
  choose k pk ok using one_corner hg h
  refine ⟨∑ q, k q, sum_nonneg fun q _ => pk q, ?_⟩
  filter_upwards [eventually_all.mpr ok] with y hk
  intro hy
  rw [sum_mul]
  exact sum_le_sum fun q _ => hk q hy

theorem uniform_ratio {C : Set (Marginals A)} (hc : IsCompact C)
    (hg : ∀ q, 0 ≤ g q) (rect : ∀ x ∈ C, Rectangle f g x) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ x ∈ C, ∀ᶠ y in 𝓝 x, InBox y → prob f y ≤ k * prob g y := by
  let ok (k : ℝ) (x : Marginals A) := ∀ᶠ y in 𝓝 x, InBox y → prob f y ≤ k * prob g y
  have inc {k l : ℝ} {z : Marginals A} (kl : k ≤ l) (h : ok k z) : ok l z := by
    exact h.mono fun y hy box => (hy box).trans
      (mul_le_mul_of_nonneg_right kl (prob_nonneg hg box))
  refine hc.induction_on (p := fun s => ∃ k : ℝ, 0 ≤ k ∧ ∀ x ∈ s, ok k x)
    ⟨0, le_rfl, by simp⟩ ?_ ?_ ?_
  · rintro s t sub ⟨k, pk, ht⟩
    exact ⟨k, pk, fun z hz => ht z (sub hz)⟩
  · rintro s t ⟨k, pk, hs⟩ ⟨l, _, ht⟩
    refine ⟨max k l, pk.trans (le_max_left _ _), ?_⟩
    rintro z (h | h)
    · exact inc (le_max_left _ _) (hs z h)
    · exact inc (le_max_right _ _) (ht z h)
  · intro z hz
    obtain ⟨k, pk, near⟩ := local_ratio hg (rect z hz)
    obtain ⟨U, sub, op, mem⟩ := mem_nhds_iff.mp near
    exact ⟨U, mem_nhdsWithin_of_mem_nhds (op.mem_nhds mem), k, pk,
      fun y hy => mem_of_superset (op.mem_nhds hy) sub⟩

theorem cancel_rare {K p q scale : ℝ} (pos : 0 < scale)
    (h : scale * p ≤ K * (scale * q)) : p ≤ K * q := by
  rw [mul_left_comm] at h
  exact le_of_mul_le_mul_left h pos

/-- p is sibling mass and q is exterior mass. The estimate is unnormalized
so it also applies when the exit probability is zero. -/
theorem conditional_gap {K δ ω p q : ℝ} (hk : 0 ≤ K) (hd : 0 < δ)
    (hq : 0 ≤ q) (ratio : p ≤ K * q) (small : K * ω ≤ δ / 2)
    (hw : 0 ≤ ω) :
    δ / (2 * (1 + K)) * (p + q) ≤ δ * q - ω * p := by
  have total : p + q ≤ (1 + K) * q := by linarith
  have over : ω * p ≤ δ / 2 * q := by
    calc
      _ ≤ ω * (K * q) := mul_le_mul_of_nonneg_left ratio hw
      _ = K * ω * q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right small hq
  have pos : 0 < 2 * (1 + K) := by positivity
  calc
    _ ≤ δ / (2 * (1 + K)) * ((1 + K) * q) :=
      mul_le_mul_of_nonneg_left total (div_pos hd pos).le
    _ = δ / 2 * q := by
      rw [← mul_assoc, div_mul_eq_mul_div]
      exact congrArg (· * q) ((div_eq_div_iff pos.ne' (by norm_num : (2 : ℝ) ≠ 0)).mpr (by ring))
    _ ≤ _ := by linarith

end MathEconLib.Probability.ExitRatio
