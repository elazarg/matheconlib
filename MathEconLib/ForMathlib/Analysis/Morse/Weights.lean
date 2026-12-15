/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.Morse.Contact

/-!
# Morse Weights

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

/-! The retained contact rows are positive parts of the partial
derivatives, with the owner diagonal inherited from the seed. -/
noncomputable section
namespace MathEconLib.Morse
open Filter Set Topology
open scoped ContDiff
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "E" => I → ℝ
variable {V : (I → ℝ) → ℝ} {lo hi x α R seed : I → ℝ} {i j : I}

/-- Positive parts of the coordinate derivatives. -/
def seedWeights (V : (E) → ℝ) (x : E) (j : I) := max 0 (partialAt V x j)

/-- Derivative weights with the distinguished coordinate supplied by the seed. -/
def weights (V : (E) → ℝ) (x : E) (i : I) (seed : E) (j : I) :=
  if j = i then seed i else seedWeights V x j

omit [Fintype I] in
theorem seedWeights_nonneg (V : (E) → ℝ) (x : E) (j : I) : 0 ≤ seedWeights V x j :=
  le_max_left _ _

omit [Fintype I] in
@[simp] theorem weights_self (V : (E) → ℝ) (x : E) (i : I) (seed : E) :
    weights V x i seed i = seed i := by simp [weights]

omit [Fintype I] in
theorem weights_nonneg (V : (E) → ℝ) (x : E) (i : I) (h : 0 ≤ seed i) (j : I) :
    0 ≤ weights V x i seed j := by
  by_cases hj : j = i
  · subst j
    simpa
  simpa [weights,hj] using seedWeights_nonneg V x j

omit [Fintype I] in
theorem Stationary.up (h : Stationary V lo hi x) (hj : x j < hi j) :
    0 ≤ partialAt V x j := by
  apply h
  intro k
  by_cases hk : k = j
  · subst k
    simp [hj.ne]
  simp [Pi.single_eq_of_ne hk]

omit [Fintype I] in
theorem Stationary.down (h : Stationary V lo hi x) (hj : lo j < x j) :
    partialAt V x j ≤ 0 := by
  have hf : Feasible lo hi x (-Pi.single j 1) := by
    intro k
    by_cases hk : k = j
    · subst k
      simp [hj.ne']
    simp [Pi.single_eq_of_ne hk]
  simpa [partialAt] using h _ hf

omit [Fintype I] in
theorem Stationary.seed_zero (h : Stationary V lo hi x) (hj : lo j < x j) :
    seedWeights V x j = 0 := max_eq_left (h.down hj)

omit [Fintype I] in
theorem Facing.weight_zero (h : Facing V lo hi i x) (hji : j ≠ i) (hj : lo j < x j)
    (seed : E) : weights V x i seed j = 0 := by
  simpa only [weights,seedWeights,hji,↓reduceIte] using max_eq_left (h.down j hj)

omit [DecidableEq I] [Fintype I] in
private theorem retain {a b d l r u : ℝ} (hl : l ≤ a) (ha : a ≤ b) (hb : b ≤ u) (hr : r ≤ u)
    (hu : b < u → 0 ≤ d) (hd : l < b → d ≤ 0) :
    max 0 d * (r - a) ≤ d * (r - b) := by
  rcases lt_trichotomy d 0 with hn | hz | hp
  · have eq : b = u := hb.eq_or_lt.resolve_right (fun h => hn.not_ge (hu h))
    rw [max_eq_left hn.le,zero_mul,eq]
    exact mul_nonneg_of_nonpos_of_nonpos hn.le (sub_nonpos.mpr hr)
  · simp [hz]
  have eq : a = b := ha.eq_or_lt.resolve_right (fun h => hp.not_ge (hd (hl.trans_lt h)))
  rw [max_eq_right hp.le,eq]

theorem Stationary.seed_le_deriv (h : Stationary V lo hi x) (hx : x ≤ hi)
    (hl : lo ≤ α) (ha : α ≤ x) (hr : R ≤ hi) :
    ∑ j, seedWeights V x j * (R j - α j) ≤ fderiv ℝ V x (R-x) := by
  rw [expand]
  exact Finset.sum_le_sum fun j _ =>
    retain (hl j) (ha j) (hx j) (hr j) (fun h' => h.up h') (fun h' => h.down h')

/-- The diagonal is immaterial for an indifferent change. All discarded
upper-face contributions have nonnegative sign. -/
theorem Facing.weights_le_deriv (h : Facing V lo hi i x) (hl : lo ≤ α)
    (ha : α ≤ x) (hr : R ≤ hi) (hx : x i = α i) (he : R i = α i) (seed : E) :
    ∑ j, weights V x i seed j * (R j - α j) ≤ fderiv ℝ V x (R-x) := by
  rw [expand]
  refine Finset.sum_le_sum (fun j _ => ?_)
  by_cases hj : j = i
  · subst j
    simp [hx,he]
  rw [weights, ite_eq_right hj]
  exact retain (hl j) (ha j) (h.box.2 j) (hr j) (h.up j hj) (h.down j)

theorem Facing.nonnegative (h : Facing V lo hi i x) (hr : R ≤ hi)
    (he : R i = x i) (hl : ∀ j, j ≠ i → x j = lo j → x j ≤ R j) :
    0 ≤ fderiv ℝ V x (R-x) := by
  refine le_trans ?_ (h.weights_le_deriv h.box.1 le_rfl hr rfl he 0)
  apply Finset.sum_nonneg
  intro j _
  by_cases hj : j = i
  · subst j
    simp
  rcases (h.box.1 j).eq_or_lt with he | hlt
  · exact mul_nonneg (weights_nonneg (seed := 0) V x i le_rfl j) (sub_nonneg.mpr (hl j hj he.symm))
  rw [h.weight_zero hj hlt,zero_mul]

omit [Fintype I] in
theorem seedWeights_congr {F : (I → ℝ) → ℝ} (h : V =ᶠ[𝓝 x] F) :
    seedWeights V x = seedWeights F x := by
  ext j
  simp only [seedWeights,partialAt,h.fderiv_eq (𝕜 := ℝ)]

omit [Fintype I] in
theorem weights_congr {F : (I → ℝ) → ℝ} (h : V =ᶠ[𝓝 x] F) (i : I) (seed : E) :
    weights V x i seed = weights F x i seed := by
  ext j
  simp only [weights,seedWeights_congr h]

theorem continuous_partialAt (hv : ContDiff ℝ ∞ V) (j : I) :
    Continuous (fun x => partialAt V x j) :=
  (gradient_smooth hv).continuous.clm_apply continuous_const

theorem continuous_seedWeights (hv : ContDiff ℝ ∞ V) : Continuous (seedWeights V) :=
  continuous_pi fun j => continuous_const.max (continuous_partialAt hv j)

theorem continuous_weights (hv : ContDiff ℝ ∞ V) (i : I) (seed : E) :
    Continuous (fun x => weights V x i seed) := by
  refine continuous_pi fun j => ?_
  by_cases hj : j = i
  · subst j
    simp only [weights_self]
    exact continuous_const
  simp only [weights,hj,↓reduceIte]
  exact (continuous_apply j).comp (continuous_seedWeights hv)

variable {T : Type*} {f : Filter T} [NeBot f] {z : T → I → ℝ}

/-- The sign conditions persist at first contact, even if a free
coordinate converges to a new active face. -/
theorem facing_limit (hv : ContDiff ℝ ∞ V) (hz : Tendsto z f (𝓝 x))
    (h : ∀ᶠ n in f, Facing V lo hi i (z n)) : Facing V lo hi i x := by
  have hd (j : I) : Tendsto (fun n => partialAt V (z n) j) f (𝓝 (partialAt V x j)) :=
    ((continuous_partialAt hv j).tendsto x).comp hz
  have hx := tendsto_pi_nhds.mp hz
  refine ⟨isClosed_Icc.mem_of_tendsto hz (h.mono fun _ h' => h'.box),
    le_of_tendsto (hd i) (h.mono fun _ h' => h'.owner),?_,?_⟩
  · intro j hj hu
    apply ge_of_tendsto (hd j)
    filter_upwards [h, (hx j).eventually (eventually_lt_nhds hu)] with n hn hn'
    exact hn.up j hj hn'
  intro j hl
  apply le_of_tendsto (hd j)
  filter_upwards [h, (hx j).eventually (eventually_gt_nhds hl)] with n hn hn'
  exact hn.down j hn'

/-- Simultaneous new lower contacts do not contribute off-diagonal
weights to each other's incoming tests. -/
theorem incoming_zero (hv : ContDiff ℝ ∞ V) (hz : Tendsto z f (𝓝 x))
    (h : ∀ᶠ n in f, Facing V lo hi i (z n)) (hj : j ≠ i)
    (hl : ∀ᶠ n in f, lo j < z n j) (seed : E) : weights V x i seed j = 0 := by
  have hc : Continuous (fun y => weights V y i seed j) :=
    (continuous_apply j).comp (continuous_weights hv i seed)
  refine tendsto_nhds_unique ((hc.tendsto x).comp hz) (tendsto_const_nhds.congr' ?_)
  filter_upwards [h,hl] with n hn hn'
  exact (hn.weight_zero hj hn' seed).symm

end MathEconLib.Morse
