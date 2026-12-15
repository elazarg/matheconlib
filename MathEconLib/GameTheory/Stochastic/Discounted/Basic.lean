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
      (if a i = d then 1 else 0) * ∏ j ∈ univ.erase i, (y j).mass (a j) := by
  change (∏ j, (Function.update y i (pointMass d) j).mass (a j)) = _
  rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
  apply congrArg ((pointMass d).mass (a i) * ·)
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

/-- Conditional independence gives a mixture of pure responses, even for
zero-probability actions. -/
theorem disintegrate (i : I) (y : Mix A s) (f : Joint A s → ℝ) :
    (joint y).mean f = (y i).mean fun d => (play i y d).mean f := by
  classical
  unfold Law.mean
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun d a =>
    (y i).mass d * ((play i y d).mass a * f a))]
  refine sum_congr rfl fun a _ => ?_
  have eq : (joint y).mass a =
      (y i).mass (a i) * ∏ j ∈ univ.erase i, (y j).mass (a j) :=
    (mul_prod_erase univ (fun j => (y j).mass (a j)) (mem_univ i)).symm
  simp [eq, play_mass, ite_mul, mul_ite, mul_assoc]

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
    Continuous (fun y : Mix A s => (joint y).mean f) := by
  apply continuous_finsetSum
  intro a _
  refine Continuous.mul ?_ continuous_const
  apply continuous_finsetProd
  exact fun j _ => (continuous_mass (a j)).comp (continuous_apply j)

theorem continuous_play_mean (i : I) (f : Joint A s → ℝ) (d : A s i) :
    Continuous (fun y : Mix A s => (play i y d).mean f) :=
  (continuous_joint_mean f).comp (continuous_id.update i continuous_const)
end

/-! Weighted exits §1. The minimizing coalition randomizes independently.
Both the minimum over products and each maximum over pure actions are
attained. We construct the discounted fixed points, characterize them by
the pure-action inequalities, and pass their recursion to cluster points. -/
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

theorem value_iff {γ : ℝ} (hγ : 0 < γ) (w : S → ℝ) :
    w = value G i γ ↔
      ∀ s, Row i (payoff G i γ w s) ((1 + γ) * w s) := by
  have hp : 0 < 1 + γ := by positivity
  have aux (v : S → ℝ) : bellman G i γ v = v ↔
      ∀ s, Row i (payoff G i γ v s) ((1 + γ) * v s) := by
    rw [funext_iff]
    exact forall_congr' (fun s => by rw [row_iff, bellman, div_eq_iff hp.ne', mul_comm])
  refine ⟨fun hw => (aux _).mp (hw.symm ▸ fixed G i hγ), fun hw => ?_⟩
  exact (bellman_contracts G i hγ).fixedPoint_unique' ((aux _).mpr hw) (fixed G i hγ)

theorem value_row {γ : ℝ} (hγ : 0 < γ) (s : S) :
    Row i (payoff G i γ (value G i γ) s) ((1 + γ) * value G i γ s) :=
  (value_iff G i hγ _).mp rfl s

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

/-- Dependence on a positive parameter. The estimate degenerates at zero. -/
theorem value_dist {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    γ * dist (value G i γ) (value G i δ) ≤ 2 * |γ - δ| * G.B := by
  let v := value G i γ
  let w := value G i δ
  have hp : 0 < 1 + γ := by positivity
  have hB := G.nonneg
  have h : dist v w ≤ (2 * |γ - δ| * G.B + dist v w) / (1 + γ) := by
    refine (dist_pi_le_iff (by positivity)).mpr fun s => ?_
    have eq₁ : minmax i (payoff G i γ v s) = (1 + γ) * v s :=
      (row_iff _ _ _).mp (value_row G i hγ s)
    have eq₂ : minmax i (payoff G i δ w s) = (1 + δ) * w s :=
      (row_iff _ _ _).mp (value_row G i hδ s)
    have diff : |(1 + γ) * v s - (1 + δ) * w s| ≤ |γ - δ| * G.B + dist v w := by
      rw [← eq₁, ← eq₂]
      refine minmax_dist i fun a => ?_
      rw [payoff, payoff, add_sub_add_comm, ← sub_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (G.bounded s a i) (abs_nonneg _)
      · exact mean_dist _ fun t => (Real.dist_eq _ _).symm.trans_le (dist_le_pi_dist v w t)
    have extra : |(γ - δ) * w s| ≤ |γ - δ| * G.B := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (value_bound G i hδ s) (abs_nonneg _)
    rw [Real.dist_eq, le_div_iff₀ hp, mul_comm, ← abs_of_pos hp, ← abs_mul,
      show (1 + γ) * (v s - w s) = ((1 + γ) * v s - (1 + δ) * w s) - (γ - δ) * w s by ring]
    exact (abs_sub _ _).trans (by linarith only [diff, extra])
  change γ * dist v w ≤ _
  linarith only [(le_div_iff₀ hp).mp h]

theorem continuousAt_value {γ : ℝ} (hγ : 0 < γ) :
    ContinuousAt (value G i) γ := by
  refine Metric.continuousAt_iff.mpr fun ε hε => ?_
  have hB := G.nonneg
  have hp : 0 < 2 * G.B + 1 := by positivity
  refine ⟨min γ (γ * ε / (2 * G.B + 1)), lt_min hγ (by positivity), ?_⟩
  intro δ h
  rw [lt_min_iff, Real.dist_eq] at h
  have hδ : 0 < δ := by linarith only [(abs_lt.mp h.1).1]
  rw [dist_comm]
  apply lt_of_mul_lt_mul_left _ hγ.le
  have b := value_dist G i hγ hδ
  rw [abs_sub_comm] at b
  linarith only [b, (lt_div_iff₀ hp).mp h.2, abs_nonneg (δ - γ)]

/-- The small-step sequence from weighted exits §1. The proof of the
uniform guarantees only needs partial-sum bounds and adjacent estimates. -/
def Slow (m : S → ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ γ : ℕ → ℝ,
    (∀ k, 0 < γ k) ∧ (∀ n, ∑ k ∈ range n, γ k ≤ ρ) ∧
    (∀ k s, |value G i (γ k) s - m s| ≤ ρ) ∧
    (∀ k, |γ (k + 1) - γ k| ≤ ρ * γ k) ∧
    (∀ k s, |value G i (γ (k + 1)) s - value G i (γ k) s| ≤ ρ * γ k)

/-- Each accumulation point on the positive side satisfies the undiscounted
one-step minmax equality, including exact attainment by a product law. -/
theorem row_limit {α : Type} {l : Filter α} [l.NeBot] {γ : α → ℝ} {m : S → ℝ}
    (hγ : ∀ᶠ k in l, 0 < γ k) (hz : Tendsto γ l (𝓝 0))
    (hw : ∀ t, Tendsto (fun k => value G i (γ k) t) l (𝓝 (m t))) (s : S) :
    Row i (fun a : Joint A s => (G.move s a).mean m) (m s) := by
  let f (k : α) := payoff G i (γ k) (value G i (γ k)) s
  have hf : Tendsto f l (𝓝 (fun a => (G.move s a).mean m)) := by
    refine tendsto_pi_nhds.mpr fun a => ?_
    have hm : Tendsto (fun k => (G.move s a).mean (value G i (γ k))) l
        (𝓝 ((G.move s a).mean m)) :=
      tendsto_finsetSum _ fun t _ => (hw t).const_mul _
    simpa only [zero_mul, zero_add, f, payoff] using (hz.mul_const (G.reward s a i)).add hm
  rw [row_iff]
  have hleft := ((minmax_lipschitz i).continuous.tendsto _).comp hf
  have hright : Tendsto (fun k => (1 + γ k) * value G i (γ k) s) l (𝓝 (m s)) := by
    simpa only [add_zero, one_mul] using (hz.const_add 1).mul (hw s)
  refine tendsto_nhds_unique (hleft.congr' ?_) hright
  filter_upwards [hγ] with k hk
  exact (row_iff _ _ _).mp (value_row G i hk s)

theorem row_of_tendsto {m : S → ℝ}
    (h : Tendsto (value G i) (𝓝[>] 0) (𝓝 m)) (s : S) :
    Row i (fun a : Joint A s => (G.move s a).mean m) (m s) :=
  row_limit G i (l := 𝓝[>] (0 : ℝ)) (γ := id) self_mem_nhdsWithin nhdsWithin_le_nhds
    (tendsto_pi_nhds.mp h) s

/-- Bounded fixed points always have at least one such cluster point. -/
theorem exists_limit_row :
    ∃ m : S → ℝ, (∀ s, |m s| ≤ G.B) ∧
      (∀ s, Row i (fun a : Joint A s => (G.move s a).mean m) (m s)) ∧
      ∃ γ : ℕ → ℝ, (∀ k, 0 < γ k) ∧ Tendsto γ atTop (𝓝 0) ∧
        Tendsto (fun k => value G i (γ k)) atTop (𝓝 m) := by
  let γ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hp (k) : 0 < γ k := by unfold γ; positivity
  have hz : Tendsto γ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let box : Set (S → ℝ) := Set.univ.pi fun _ => Set.Icc (-G.B) G.B
  have hc : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have mem (k) : value G i (γ k) ∈ box := fun s _ => abs_le.mp (value_bound G i (hp k) s)
  obtain ⟨m, hm, φ, strict, lim⟩ := hc.tendsto_subseq mem
  have pos (k) : 0 < (γ ∘ φ) k := hp _
  have zero := hz.comp strict.tendsto_atTop
  exact ⟨m, fun t => abs_le.mpr (hm t (Set.mem_univ _)),
    row_limit G i (Eventually.of_forall pos) zero (tendsto_pi_nhds.mp lim),
    γ ∘ φ, pos, zero, lim⟩
end

end MathEconLib.GameTheory.Stochastic.Discounted
end
