/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.ExitTaylor

/-!
# A first-order inequality for rare exits

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

/-! The directional inequality for departures with a fixed conditional
exit law. The local estimates apply to the actual unilateral incentive
constraints, including actions of arbitrarily small positive mass. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Finset Filter Topology Discounted

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C : Finset S} {η c : ℝ} {D : G.Data}
    {ρ : Law S} {w : I → ℝ} {u : S → I → ℝ} {V : S → (I → ℝ) → ℝ}

/-- Exit distribution attainable by arbitrarily accurate rare departures. -/
def Departure (G : Game A) (D : G.Data) (η : ℝ) (C : Finset S) (s : S)
    (w : I → ℝ) (u : S → I → ℝ) (ρ : Law S) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (x : Mix A s) (q δ : ℝ), δ ≤ ε ∧ G.Rare D η C x w u ρ q δ

/-- At a common promise the derivative in the mean exit direction is bounded
by the change in potential conditional on exit. Local agreement suffices,
even if the remaining states no longer communicate. -/
theorem Potential.direction (hV : G.Potential D.m η c V)
    (ha : ∀ t ∈ C, ¬ G.Statewise t) (hbox : ∀ t ∈ C, w ∈ D.box η t)
    (hη : 0 < η) (lη : η ≤ 1) (hu : D.Inputs η u)
    (same : ∀ t ∈ C, V t =ᶠ[𝓝 w] V s) (hs : s ∈ C)
    (dep : G.Departure D η C s w u ρ) :
    fderiv ℝ (V s) w (fun i => ρ.mean (offset w u i)) ≤
      ρ.mean (fun t => G.live V t (u t)) - V s w := by
  let B := 2 * (G.B + 1)
  have bp : 0 < B := by unfold B; linarith [G.nonneg]
  have bd (i t) : |offset w u i t| ≤ B :=
    (abs_sub _ _).trans (by
      unfold B
      linarith only [D.box_abs lη (hu.box hη.le t) i, D.box_abs lη (hbox s hs) i])
  let y := fun i => ρ.mean (offset w u i)
  let L := fderiv ℝ (V s) w
  by_contra! gap
  obtain ⟨ε,he,err⟩ := exists_pos_mul_lt (sub_pos.mpr gap) (‖y‖ + Fintype.card I * (2 * B))
  have deriv := ((hV.smooth s).differentiable (by simp) w).hasFDerivAt
  have all : ∀ᶠ z in 𝓝 (0 : I → ℝ), (∀ t ∈ C, V t (w + z) = V s (w + z)) ∧
      |V s (w + z) - V s w - L z| ≤ ε * ‖z‖ := by
    refine Eventually.and (C.eventually_all.mpr fun t ht => ?_) ?_
    · exact (show Tendsto (fun z => w + z) (𝓝 0) (𝓝 w) by
        simpa using (tendsto_id (x := 𝓝 (0 : I → ℝ))).const_add w).eventually (same t ht)
    simpa only [Real.norm_eq_abs] using (hasFDerivAt_iff_isLittleO_nhds_zero.mp deriv).def he
  obtain ⟨r, pr, ok⟩ := Metric.nhds_basis_closedBall.mem_iff.mp all
  obtain ⟨x,q,δ,hd,hx⟩ := dep (min η r / (4 * B)) (by positivity)
  have tiny : 4 * B * δ ≤ min η r :=
    (mul_comm _ _).trans_le ((le_div_iff₀ (by positivity : 0 < 4 * B)).mp hd)
  have mem (z : I → ℝ) (h : ∀ i, |z i| ≤ 4 * B * δ) : z ∈ Metric.closedBall 0 r := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg pr.le).mpr fun i => by
      rw [Real.norm_eq_abs]
      exact (h i).trans (tiny.trans (min_le_right _ _))
  have adj (a) (pa : 0 < (joint x).mass a) :=
    ok (mem _ (hx.adjust_bound bp.le bd pa))
  have drop := hV.le_forecast (hx.feasible ha hbox hη.le lη hu bp.le bd
    (tiny.trans (min_le_left _ _)))
  rw [hx.law.corrected_mean ha (fun a pa => (adj a pa).1)] at drop
  have stay := hx.stays_bound (V := V) bd L he (fun a pa => by
    linarith only [(abs_le.mp (adj a pa).2).2])
  have lo := (abs_le.mp (ok (mem _ (hx.shift_bound bp.le bd))).2).1
  have shift : G.shiftMean C x w u = q • y :=
    funext fun i => (G.kernel C x i).total_of_exitLaw (hx.law.law i) _
  rw [shift, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hx.positive] at lo
  rw [shift] at drop
  change (‖y‖ + _ * _) * ε < L y - _ at err
  linarith only [lo, drop, stay, mul_lt_mul_of_pos_left err hx.positive]

end MathEconLib.GameTheory.Stochastic.Game
