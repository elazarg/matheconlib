/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Combinatorics.BottomComponent
public import MathEconLib.Probability.ExitRatio
public import MathEconLib.GameTheory.Stochastic.Index.Projection
public import MathEconLib.GameTheory.Stochastic.Occupation.Implementation

/-!
# Local score perturbations and exit tests

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Top
open Finset Filter Topology Discounted Game.Occupation
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}

open Classical in
/-- Indicator of the complement of the state set. -/
def outside (C : Finset S) (t : S) : ℝ := if t ∈ C then 0 else 1

/-- Probability of leaving the set in one step. -/
def hazard (G : Game A) (C : Finset S) {s : S} (x : Mix A s) :=
  (transition G x).mean (outside C)

theorem hazard_nonneg {s : S} (x : Mix A s) : 0 ≤ hazard G C x :=
  Law.nonneg _ fun t => by unfold outside; split <;> norm_num

theorem hazard_closed {s : S} {x : Mix A s} (h : hazard G C x ≤ 0) :
    ∀ t, 0 < (transition G x).mass t → t ∈ C := by
  classical
  intro t ht
  by_contra hn
  have cmp (u : S) (_ : u ∈ univ) :
      0 ≤ (transition G x).mass u * outside C u :=
    mul_nonneg ((transition G x).pos _) (by unfold outside; split <;> norm_num)
  have bd := (single_le_sum cmp (mem_univ t)).trans h
  simp [outside,hn,ht.not_ge] at bd

theorem hazard_zero {s : S} {x : Mix A s}
    (h : ∀ t, 0 < (transition G x).mass t → t ∈ C) : hazard G C x = 0 := by
  unfold hazard
  exact (Law.congr_support _ (fun t ht => ite_eq_left (h t ht))).trans (Law.const _ _)

section
variable (G : Game A) (c : I → ℝ)
variable [∀ s i, Nonempty (A s i)]
variable (m : S → I → ℝ)
/-- Discounted minmax values converge to the indicated floors. -/
def Converges : Prop := ∀ i, Tendsto (value G i) (𝓝[>] 0) (𝓝 (fun s => m s i))

/-- Difference between discounted value and its limit, extended by zero. -/
def bias (i : I) (γ : ℝ) (s : S) : ℝ := if 0 < γ then value G i γ s - m s i else 0

theorem bias_limit (hm : Converges G m) (i : I) (t : S) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun δ => bias G m i (δ * r) t) (𝓝[>] 0) (𝓝 0) := by
  rcases hr.eq_or_lt with rfl | hp
  · simp [bias]
  have hz : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have lim : Tendsto (fun δ => δ * r) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hz.mul_const r,
      (show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).mono
        fun _ h => mul_pos h hp⟩
  have h := ((tendsto_pi_nhds.mp (hm i) t).comp lim).sub_const (m t i)
  rw [sub_self] at h
  exact h.congr' ((lim.eventually self_mem_nhdsWithin).mono fun _ hδ => (ite_eq_left hδ).symm)

/-- Successor bias plus the weighted current reward difference. -/
def adjustment (s : S) (i : I) (γ : ℝ) (a : Joint A s) :=
  (G.move s a).mean (bias G m i γ) + γ * (G.reward s a i - c i)

theorem comparison (hm : Converges G m) (s : S) (hs : m s = c)
    (i : I) (γ : ℝ) (hγ : 0 ≤ γ) (y : Mix A s) :
    ∃ d : A s i, (1+γ) * bias G m i γ s ≤
      (play i y d).mean (fun a => (G.move s a).mean (fun t => m t i)) - c i +
      (play i y d).mean (adjustment G c m s i γ) := by
  rcases hγ.eq_or_lt with rfl | hp
  · obtain ⟨d,hd⟩ := (row_of_tendsto G i (hm i) s).2 y
    rw [hs] at hd
    refine ⟨d,?_⟩
    unfold adjustment bias
    simp only [lt_self_iff_false,↓reduceIte,zero_mul,add_zero,one_mul,Law.const]
    exact sub_nonneg.mpr hd
  obtain ⟨d,hd⟩ := (value_row G i hp s).2 y
  refine ⟨d,?_⟩
  have eq : bias G m i γ = fun t => value G i γ t - m t i := by
    funext t
    exact ite_eq_left hp
  simp only [eq,hs]
  unfold payoff at hd
  unfold adjustment
  rw [eq]
  simp only [Law.add,Law.sub,Law.smul,Law.const] at hd ⊢
  linarith only [hd]
end

open Index

/-- Every supported action is approximately optimal. -/
def Near {s : S} (g : Score A s) (x : Mix A s) (a : ℝ) :=
  ∀ i d, 0 < (x i).mass d → ∀ u, g x i u ≤ g x i d + a

/-- Estimate comparing modified and original profiles on exit. -/
def TiltBound (G : Game A) (C : Finset S) {s : S} (x y : Mix A s) (K : ℝ) :=
  ∀ (f : Joint A s → ℝ) (B : ℝ), 0 ≤ B → (∀ a, |f a| ≤ B) →
    |(joint y).mean f - (joint x).mean f| ≤ K * B * hazard G C x

/-- Chance of exit given a pure joint action. -/
def Esc (G : Game A) (C : Finset S) (s : S) (z : Joint A s) :=
  (G.move s z).mean (outside C)

open Classical in
omit [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)] in
theorem esc_nonneg (s : S) (z : Joint A s) : 0 ≤ Esc G C s z :=
  Law.nonneg _ fun t => by unfold outside; split <;> norm_num

omit [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)] in
theorem esc_pos (s : S) (z : Joint A s) :
    0 < Esc G C s z ↔ ∃ t, 0 < (G.move s z).mass t ∧ t ∉ C := by
  classical
  constructor
  · intro h
    by_contra! h'
    have hz : Esc G C s z = 0 :=
      (Law.congr_support _ fun t ht => ite_eq_left (h' t ht)).trans (Law.const _ _)
    exact h.ne' hz
  rintro ⟨t,ht,hn⟩
  have h := single_le_sum (f := fun u => (G.move s z).mass u * outside C u)
    (fun u _ => mul_nonneg ((G.move s z).pos _) (show 0 ≤ outside C u by
      unfold outside; split <;> norm_num)) (mem_univ t)
  exact lt_of_lt_of_le (by simpa [outside,hn] using ht) h

/-- Array of the marginal action probabilities. -/
def raw {s : S} (x : Mix A s) : ExitRatio.Marginals (A s) := fun i => (x i).mass

omit [Fintype S] [Fintype I] [DecidableEq I] in
theorem raw_cont {s : S} : Continuous (raw (A := A) (s := s)) :=
  continuous_pi fun i => continuous_pi fun d => (continuous_mass d).comp (continuous_apply i)

omit [Fintype S] [Fintype I] [DecidableEq I] in
theorem raw_box {s : S} (x : Mix A s) : ExitRatio.InBox (raw x) :=
  fun i a => ⟨(x i).pos a,mass_le_one _ _⟩

theorem hazard_prob (s : S) (x : Mix A s) :
    hazard G C x = ExitRatio.prob (Esc G C s) (raw x) :=
  transition_mean _ _

end MathEconLib.GameTheory.Stochastic.Game.Top
end
