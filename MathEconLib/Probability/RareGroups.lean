/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.FiniteDimensionalImports

/-!
# Rare Groups

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

/-! The finite product comparison in Nested tests §§4–5.
A group is indexed by the set of specified actions outside the limiting
supports, with each action tagged by its player. The probability of these
specified actions factors out. The coefficients include the probabilities
of the other actions and the transition kernel. -/
noncomputable section
namespace MathEconLib.Probability.RareGroups
open Filter Finset Topology
variable {R : Type} [DecidableEq R]

/-- Product weight of the specified group at step `k`. -/
def weight (p : ℕ → R → ℝ) (k : ℕ) (s : Finset R) := ∏ i ∈ s, p k i

/-- Sum of group weights multiplied by their coefficients. -/
def total (G : Finset (Finset R)) (p : ℕ → R → ℝ)
    (a : ℕ → Finset R → ℝ) (k : ℕ) := ∑ s ∈ G, weight p k s * a k s

/-- No group in the family is a strict subset. -/
def Minimal (G : Finset (Finset R)) (s : Finset R) : Prop :=
  ¬ ∃ t ∈ G, t ⊂ s

omit [DecidableEq R] in
theorem vanishes {p : ℕ → R → ℝ} (lim : ∀ i, Tendsto (fun k => p k i) atTop (𝓝 0))
    {s : Finset R} (ne : s.Nonempty) : Tendsto (fun k => weight p k s) atTop (𝓝 0) := by
  have v := tendsto_finsetProd (f := fun i k => p k i) (a := fun _ => 0) s (fun i _ => lim i)
  obtain ⟨i, hi⟩ := ne
  rw [prod_eq_zero hi (rfl : (0 : ℝ) = 0)] at v
  exact v

/-- Only minimal groups need a strict sign test. A tested group may also
be absent eventually. No comparison of the rates of different actions
or positive lower bound on the total exit probability is required. -/
theorem strict_loss (G : Finset (Finset R)) (p : ℕ → R → ℝ)
    (h w : ℕ → Finset R → ℝ) (H W : Finset R → ℝ)
    (pp : ∀ k i, 0 ≤ p k i) (pl : ∀ i, Tendsto (fun k => p k i) atTop (𝓝 0))
    (ph : ∀ k, ∀ s ∈ G, 0 ≤ h k s) (pos : ∀ s ∈ G, 0 < H s)
    (hl : ∀ s ∈ G, Tendsto (fun k => h k s) atTop (𝓝 (H s)))
    (wl : ∀ s ∈ G, Tendsto (fun k => w k s) atTop (𝓝 (W s)))
    (tests : ∀ s ∈ G, Minimal G s → W s < 0 ∨ ∀ᶠ k in atTop, weight p k s = 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ k in atTop, total G p w k ≤ -b * total G p h k := by
  have small : ∀ᶠ b : ℝ in 𝓝 0, ∀ s ∈ G, W s < 0 → W s + b * H s < 0 := by
    refine (eventually_all_finset G).mpr fun s _ => ?_
    by_cases ws : W s < 0
    · have cont : Continuous (fun b : ℝ => W s + b * H s) :=
        continuous_const.add (continuous_id.mul continuous_const)
      have neg : W s + 0 * H s < 0 := by simpa using ws
      exact (cont.continuousAt.eventually (gt_mem_nhds neg)).mono fun _ e _ => e
    · exact Eventually.of_forall fun _ e => (ws e).elim
  obtain ⟨b, hb, neg⟩ := ((show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from self_mem_nhdsWithin).and
    (small.filter_mono nhdsWithin_le_nhds)).exists
  have pn (k s) : 0 ≤ weight p k s := prod_nonneg fun i _ => pp k i
  have tn (k) : 0 ≤ total G p h k :=
    sum_nonneg fun s hs => mul_nonneg (pn k s) (ph k s hs)
  let ε := b / 2 / ((G.card : ℝ) + 1)
  have pe : 0 < ε := by unfold ε; positivity
  have step : ∀ᶠ k in atTop, ∀ s ∈ G,
      weight p k s * (w k s + b * h k s) ≤ ε * total G p h k := by
    refine (eventually_all_finset G).mpr fun s hs => ?_
    have lim : Tendsto (fun k => w k s + b * h k s) atTop (𝓝 (W s + b * H s)) :=
      (wl s hs).add (tendsto_const_nhds.mul (hl s hs))
    by_cases m : Minimal G s
    · rcases tests s hs m with ws | absent
      · filter_upwards [lim.eventually (gt_mem_nhds (neg s hs ws))] with k hk
        exact (mul_nonpos_of_nonneg_of_nonpos (pn k s) (le_of_lt hk)).trans
          (mul_nonneg pe.le (tn k))
      · filter_upwards [absent] with k hk
        rw [hk, zero_mul]
        exact mul_nonneg pe.le (tn k)
    · obtain ⟨t, ht, ts⟩ := not_not.mp m
      have v := vanishes pl (sdiff_nonempty.mpr (ssubset_def.mp ts).2)
      have cmp : Tendsto
          (fun k => weight p k (s \ t) * (w k s + b * h k s) - ε * h k t)
          atTop (𝓝 (0 * (W s + b * H s) - ε * H t)) :=
        (v.mul lim).sub (tendsto_const_nhds.mul (hl t ht))
      have lt : 0 * (W s + b * H s) - ε * H t < 0 := by
        rw [zero_mul]
        exact sub_neg.mpr (mul_pos pe (pos t ht))
      filter_upwards [cmp.eventually (gt_mem_nhds lt)] with k hk
      have le : weight p k (s \ t) * (w k s + b * h k s) ≤ ε * h k t :=
        (sub_neg.mp hk).le
      have fact : weight p k s = weight p k (s \ t) * weight p k t :=
        (prod_sdiff (ssubset_def.mp ts).1).symm
      have below : weight p k t * h k t ≤ total G p h k :=
        single_le_sum (f := fun u => weight p k u * h k u)
          (fun u hu => mul_nonneg (pn k u) (ph k u hu)) ht
      rw [fact, mul_comm _ (weight p k t), mul_assoc]
      exact (mul_le_mul_of_nonneg_left le (pn k t)).trans
        (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left below pe.le)
  refine ⟨b / 2, half_pos hb, ?_⟩
  filter_upwards [step] with k hk
  have sum := sum_le_sum hk
  have bound : (G.card : ℝ) * ε ≤ b / 2 := by
    have eq : ((G.card : ℝ) + 1) * ε = b / 2 :=
      mul_div_cancel₀ _ (by positivity : (G.card : ℝ) + 1 ≠ 0)
    linarith only [pe, eq]
  have calc1 : total G p w k + b * total G p h k ≤ G.card * ε * total G p h k := by
    rw [sum_const, nsmul_eq_mul, ← mul_assoc] at sum
    simp only [mul_add, mul_left_comm (weight p k _) b, sum_add_distrib, ← mul_sum] at sum
    exact sum
  linarith only [calc1, mul_le_mul_of_nonneg_right bound (tn k)]

end MathEconLib.Probability.RareGroups
