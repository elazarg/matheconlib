/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Basic

/-!
# Independent strategies and the discounted punishment value

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Discounted

/-! Independent mixtures at a single state. Player i's marginal may be
left in the product when optimizing over the opponents: replacing it
with a pure action makes the payoff independent of its initial value. -/
section
open Finset Topology
variable {I S : Type} [Fintype I] [DecidableEq I]
variable (A : S → I → Type) [∀ s i, Fintype (A s i)]

/-- Independent mixed actions for the current stage. -/
abbrev Mix (s : S) := ∀ j, Law (A s j)

variable {A} {s : S}

/-- Product distribution of the mixed actions. -/
def joint (y : Mix A s) : Law (Joint A s) :=
  FinDist.productD y

theorem joint_mass (y : Mix A s) (a : Joint A s) :
    (joint y).mass a = ∏ j, (y j).mass (a j) := rfl

theorem joint_profile (σ : Profile A) (h : History A) (u : S) :
    joint (A := A) (s := u) (fun j => σ j h u) = productLaw σ h u := rfl

/-- Joint distribution after replacing one player's action by a pure choice. -/
def play (i : I) (y : Mix A s) (d : A s i) : Law (Joint A s) :=
  joint (Function.update y i (pointMass d))

theorem play_congr (i : I) {y z : Mix A s} (h : ∀ j, j ≠ i → y j = z j) (d : A s i) :
    play i y d = play i z d := by
  apply congrArg joint
  funext j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj, h j hj]

open Classical in
theorem play_mass (i : I) (y : Mix A s) (d : A s i) (a : Joint A s) :
    (play i y d).mass a =
      (if a i = d then 1 else 0) * ∏ j ∈ univ.erase i, (y j).mass (a j) :=
  productD_update_mass i y d a

/-- Conditional independence gives a mixture of pure responses, even for
zero-probability actions. -/
theorem disintegrate (i : I) (y : Mix A s) (f : Joint A s → ℝ) :
    (joint y).mean f = (y i).mean fun d => (play i y d).mean f :=
  mean_productD_replace i (x := y) (y := y) (fun _ _ => rfl) f

theorem mixed_le (i : I) {y z : Mix A s} (h : ∀ j, j ≠ i → z j = y j)
    {f : Joint A s → ℝ} {M : ℝ} (hb : ∀ d, (play i y d).mean f ≤ M) :
    (joint z).mean f ≤ M := by
  rw [disintegrate i]
  refine le_trans ?_ ((z i).const M).le
  refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ ((z i).pos d)
  change (play i z d).mean f ≤ M
  rw [play_congr i h d]
  exact hb d

theorem continuous_joint_mean (f : Joint A s → ℝ) :
    Continuous (fun y : Mix A s => (joint y).mean f) :=
  cont_product_mean continuous_id continuous_const

theorem continuous_play_mean (i : I) (f : Joint A s → ℝ) (d : A s i) :
    Continuous (fun y : Mix A s => (play i y d).mean f) :=
  (continuous_joint_mean f).comp (continuous_id.update i continuous_const)
end

/-! Weighted exits §1. The minimizing coalition randomizes independently.
Both the minimum over products and each maximum over pure actions are
attained. We construct the discounted fixed points, characterize them by
the pure-action inequalities, and pass their recursion to the limit. -/
section
open Filter Finset Topology
variable {I S : Type} [Fintype I] [DecidableEq I]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {s : S}

/-- Two separate quantifier orders. Opponents choose a product law before
the player responds, and a response can depend on that law. -/
def Row (i : I) (f : Joint A s → ℝ) (x : ℝ) : Prop :=
  (∃ y : Mix A s, ∀ d, (play i y d).mean f ≤ x) ∧
  (∀ y : Mix A s, ∃ d, x ≤ (play i y d).mean f)

theorem Row.le {i : I} {f : Joint A s → ℝ} {x y : ℝ}
    (hx : Row i f x) (hy : Row i f y) : x ≤ y := by
  obtain ⟨z, hz⟩ := hy.1
  obtain ⟨d, hd⟩ := hx.2 z
  exact hd.trans (hz d)

theorem Row.cap {i : I} {f : Joint A s → ℝ} {x : ℝ} (h : Row i f x) :
    ∃ y : Mix A s, ∀ z : Mix A s, (∀ j, j ≠ i → z j = y j) → (joint z).mean f ≤ x := by
  obtain ⟨y, hy⟩ := h.1
  exact ⟨y, fun _ hz => mixed_le i hz hy⟩

variable [∀ s i, Nonempty (A s i)]

/-- Best expected payoff from a unilateral pure action. -/
def best (i : I) (f : Joint A s → ℝ) (y : Mix A s) : ℝ :=
  univ.sup' univ_nonempty fun d => (play i y d).mean f

theorem continuous_best (i : I) (f : Joint A s → ℝ) :
    Continuous (best i f) :=
  Continuous.finset_sup'_apply (f := fun d y => (play i y d).mean f) univ_nonempty
    (fun d _ => continuous_play_mean i f d)

/-- Value against a minimizing profile of independently mixing opponents. -/
def minmax (i : I) (f : Joint A s → ℝ) : ℝ := sInf (Set.range (best i f))

theorem minmax_row (i : I) (f : Joint A s → ℝ) : Row i f (minmax i f) := by
  let z : Mix A s := fun j => pointMass (Classical.choice (inferInstance : Nonempty (A s j)))
  obtain ⟨x, hx⟩ := (isCompact_range (continuous_best i f)).exists_isLeast
    ⟨best i f z, z, rfl⟩
  rw [minmax, hx.csInf_eq]
  obtain ⟨y, rfl⟩ := hx.1
  refine ⟨⟨y, fun d => le_sup' (fun d => (play i y d).mean f) (mem_univ d)⟩, ?_⟩
  intro w
  obtain ⟨d, _, hd⟩ := exists_mem_eq_sup' univ_nonempty (fun d => (play i w d).mean f)
  exact ⟨d, (hx.2 (show best i f w ∈ Set.range (best i f) from ⟨w, rfl⟩)).trans_eq hd⟩

theorem row_iff (i : I) (f : Joint A s → ℝ) (x : ℝ) :
    Row i f x ↔ minmax i f = x := by
  refine ⟨fun h => le_antisymm ((minmax_row i f).le h) (h.le (minmax_row i f)), ?_⟩
  rintro rfl
  exact minmax_row i f

theorem minmax_bound (i : I) {f : Joint A s → ℝ} {M : ℝ} (h : ∀ a, |f a| ≤ M) :
    |minmax i f| ≤ M := by
  obtain ⟨y, hy⟩ := (minmax_row i f).1
  obtain ⟨d, hd⟩ := (minmax_row i f).2 y
  rw [le_antisymm hd (hy d)]
  exact Law.bound _ h

private theorem minmax_sub_le (i : I) {f g : Joint A s → ℝ} {M : ℝ}
    (h : ∀ a, |f a - g a| ≤ M) : minmax i f - minmax i g ≤ M := by
  obtain ⟨y, hy⟩ := (minmax_row i g).1
  obtain ⟨d, hd⟩ := (minmax_row i f).2 y
  exact (sub_le_sub hd (hy d)).trans (le_of_abs_le (mean_dist _ h))

theorem minmax_dist (i : I) {f g : Joint A s → ℝ} {M : ℝ}
    (h : ∀ a, |f a - g a| ≤ M) : |minmax i f - minmax i g| ≤ M :=
  abs_sub_le_iff.mpr ⟨minmax_sub_le i h,
    minmax_sub_le i (fun a => (abs_sub_comm _ _).trans_le (h a))⟩

theorem minmax_lipschitz (i : I) :
    LipschitzWith 1 (fun f : Joint A s → ℝ => minmax i f) := by
  refine LipschitzWith.of_dist_le_mul fun f g => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  exact minmax_dist i (fun a => (Real.dist_eq _ _).symm.trans_le (dist_le_pi_dist f g a))

variable [Fintype S] (G : Game A) (i : I)

/-- Unnormalized return conditional on the pure joint action. -/
def payoff (γ : ℝ) (w : S → ℝ) (s : S) (a : Joint A s) : ℝ :=
  γ * G.reward s a i + (G.move s a).mean w

/-- One-step discounted minmax operator. -/
def bellman (γ : ℝ) (w : S → ℝ) (s : S) :=
  minmax i (payoff G i γ w s) / (1 + γ)

theorem bellman_contracts {γ : ℝ} (hγ : 0 < γ) :
    ContractingWith (NNReal.mk (1 / (1 + γ)) (by positivity)) (bellman G i γ) := by
  have hp : 0 < 1 + γ := by positivity
  refine ⟨NNReal.coe_lt_one.mp ?_, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
  · rw [NNReal.coe_mk, div_lt_iff₀ hp]
    linarith
  rw [NNReal.coe_mk, div_mul_eq_mul_div, one_mul]
  refine (dist_pi_le_iff (div_nonneg dist_nonneg hp.le)).mpr fun s => ?_
  rw [Real.dist_eq, bellman, bellman, ← sub_div, abs_div, abs_of_pos hp]
  refine div_le_div_of_nonneg_right (minmax_dist i ?_) hp.le
  intro a
  rw [payoff, payoff, add_sub_add_left_eq_sub]
  exact mean_dist _ (fun t => (Real.dist_eq _ _).symm.trans_le (dist_le_pi_dist v w t))

/-- The extension to nonpositive parameters is immaterial for right limits. -/
def value (γ : ℝ) : S → ℝ :=
  if h : 0 < γ then (bellman_contracts G i h).fixedPoint _ else 0

theorem fixed {γ : ℝ} (hγ : 0 < γ) :
    bellman G i γ (value G i γ) = value G i γ := by
  rw [value, dite_eq_left hγ]
  exact (bellman_contracts G i hγ).fixedPoint_isFixedPt

theorem value_row {γ : ℝ} (hγ : 0 < γ) (s : S) :
    Row i (payoff G i γ (value G i γ) s) ((1 + γ) * value G i γ s) := by
  rw [row_iff, mul_comm]
  exact (div_eq_iff (by positivity : 1 + γ ≠ 0)).mp (congrFun (fixed G i hγ) s)

/-- The reward bound also bounds the discounted fixed point. -/
theorem value_bound {γ : ℝ} (hγ : 0 < γ) (s : S) :
    |value G i γ s| ≤ G.B := by
  let w := value G i γ
  obtain ⟨u, _, hu⟩ := exists_max_image univ (fun t => |w t|) ⟨s, mem_univ s⟩
  apply (hu s (mem_univ _)).trans
  have eq : minmax i (payoff G i γ w u) = (1 + γ) * w u :=
    (row_iff _ _ _).mp (value_row G i hγ u)
  have bd : (1 + γ) * |w u| ≤ γ * G.B + |w u| := by
    rw [← abs_of_pos (show 0 < 1 + γ by positivity), ← abs_mul, ← eq]
    refine minmax_bound i fun a => (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hγ]
      exact mul_le_mul_of_nonneg_left (G.bounded u a i) hγ.le
    · exact Law.bound _ fun t => hu t (mem_univ _)
  exact le_of_mul_le_mul_left (by linarith only [bd] : γ * |w u| ≤ γ * G.B) hγ

theorem bellman_tendsto {α : Type} {l : Filter α} {γ : α → ℝ} {w : α → S → ℝ}
    {c : ℝ} {v : S → ℝ} (hc : 0 ≤ c) (hγ : Tendsto γ l (𝓝 c)) (hw : Tendsto w l (𝓝 v)) :
    Tendsto (fun a => bellman G i (γ a) (w a)) l (𝓝 (bellman G i c v)) := by
  refine tendsto_pi_nhds.mpr fun s => Tendsto.div ?_ (hγ.const_add 1) (by positivity)
  have hp : Tendsto (fun a => payoff G i (γ a) (w a) s) l (𝓝 (payoff G i c v s)) :=
    tendsto_pi_nhds.mpr fun z => (hγ.mul_const _).add
      (tendsto_finsetSum _ fun t _ => (tendsto_pi_nhds.mp hw t).const_mul _)
  exact ((minmax_lipschitz i).continuous.tendsto _).comp hp

/-- The Bellman residual at a fixed value tends to zero as the parameter
approaches the original one. The contraction estimate controls the distance
to the new fixed point by this residual divided by the contraction gap. -/
theorem continuousAt_value {γ : ℝ} (hγ : 0 < γ) :
    ContinuousAt (value G i) γ := by
  let v := value G i γ
  have hp : 1 + γ ≠ 0 := by positivity
  have h := bellman_tendsto G i hγ.le (tendsto_id (x := 𝓝 γ)) (tendsto_const_nhds (x := v))
  rw [show bellman G i γ v = v from fixed G i hγ] at h
  have gap : 1 - 1 / (1 + γ) ≠ 0 :=
    (sub_pos.mpr (NNReal.coe_lt_one.mpr (bellman_contracts G i hγ).1)).ne'
  have bound := (tendsto_const_nhds (x := v) |>.dist h).div
    (Tendsto.const_sub 1 ((tendsto_const_nhds (x := 1)).div (tendsto_id.const_add 1) hp)) gap
  rw [dist_self, zero_div] at bound
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ bound)
  filter_upwards [lt_mem_nhds hγ] with δ hδ
  rw [dist_comm]
  exact (bellman_contracts G i hδ).dist_le_of_fixedPoint v (fixed G i hδ)

/-- The small-step sequence from weighted exits §1. The proof of the
uniform guarantees only needs partial-sum bounds and adjacent estimates. -/
def Slow (m : S → ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ γ : ℕ → ℝ,
    (∀ k, 0 < γ k) ∧ (∀ n, ∑ k ∈ range n, γ k ≤ ρ) ∧
    (∀ k s, |value G i (γ k) s - m s| ≤ ρ) ∧
    (∀ k, |γ (k + 1) - γ k| ≤ ρ * γ k) ∧
    (∀ k s, |value G i (γ (k + 1)) s - value G i (γ k) s| ≤ ρ * γ k)

/-- The limit satisfies the undiscounted one-step minmax equality. -/
theorem row_of_tendsto {m : S → ℝ}
    (h : Tendsto (value G i) (𝓝[>] 0) (𝓝 m)) (s : S) :
    Row i (fun a : Joint A s => (G.move s a).mean m) (m s) := by
  have hz : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have eq : bellman G i 0 m = m := tendsto_nhds_unique
    ((bellman_tendsto G i le_rfl hz h).congr' (by
      filter_upwards [self_mem_nhdsWithin] with γ hp using fixed G i hp)) h
  rw [row_iff]
  have h₀ : payoff G i 0 m s = fun a => (G.move s a).mean m := by ext; simp [payoff]
  simpa [bellman, h₀] using congrFun eq s

end

end MathEconLib.GameTheory.Stochastic.Discounted
end
