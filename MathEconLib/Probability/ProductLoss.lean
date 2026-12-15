/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.Probability.RareGroups

/-!
# Product Loss

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

/-! Factor actual product probabilities by the player-action pairs
outside the limiting supports. This supplies the group comparison with
positive limiting coefficients even if the exit probability vanishes. -/
noncomputable section
namespace MathEconLib.Probability.RareGroups
open Filter Finset Topology
open scoped Classical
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

theorem prob_nonneg {g : Corner A → ℝ} (hg : ∀ q, 0 ≤ g q) {y : Marginals A} (hy : InBox y) :
    0 ≤ prob g y :=
  sum_nonneg fun d _ => mul_nonneg (prod_nonneg fun i _ => (hy i (d i)).1) (hg d)

/-- Coordinates of the outcome with zero reference mass. -/
def changes (x : Marginals A) (q : Corner A) : Finset (Σ i, A i) :=
  (univ.filter fun i => x i (q i) = 0).image fun i => ⟨i, q i⟩

/-- Perturbed factors for choices of zero reference mass. -/
def factors (x : Marginals A) (y : ℕ → Marginals A) (k : ℕ) (u : Σ i, A i) : ℝ :=
  if x u.1 u.2 = 0 then y k u.1 u.2 else 0

/-- Product over the coordinates of nonzero reference mass. -/
def core (x z : Marginals A) (q : Corner A) : ℝ :=
  ∏ i ∈ univ.filter (fun i => ¬x i (q i) = 0), z i (q i)

/-- Outcomes with positive exit weight. -/
def exits (g : Corner A → ℝ) := univ.filter fun q => 0 < g q

/-- Sets of zero-mass choices capable of causing exit. -/
def groups (x : Marginals A) (g : Corner A → ℝ) := (exits g).image (changes x)

/-- Coefficient obtained by collecting terms with the same rare factors. -/
def coeff (x : Marginals A) (g : Corner A → ℝ) (z : Marginals A)
    (F : Corner A → ℝ) (s : Finset (Σ i, A i)) :=
  ∑ q ∈ (exits g).filter (fun q => changes x q = s), core x z q * F q

variable (x : Marginals A) (y : ℕ → Marginals A) (g : Corner A → ℝ)

omit [∀ i, Fintype (A i)] in
theorem factor_mass (k : ℕ) (q : Corner A) :
    weight (factors x y) k (changes x q) * core x (y k) q = mass (y k) q := by
  unfold weight changes
  rw [prod_image (fun _ _ _ _ h => (Sigma.mk.inj h).1)]
  refine Eq.trans ?_ (prod_filter_mul_prod_filter_not univ
    (fun i => x i (q i) = 0) (fun i => y k i (q i)))
  refine congrArg (· * core x (y k) q) (prod_congr rfl ?_)
  intro i hi
  simp [factors, (mem_filter.mp hi).2]

theorem total_eq (F : ℕ → Corner A → ℝ) (k : ℕ)
    (inactive : ∀ q, g q ≤ 0 → F k q = 0) :
    total (groups x g) (factors x y) (fun n => coeff x g (y n) (F n)) k =
      prob (F k) (y k) := by
  have em : ∀ q ∈ exits g, changes x q ∈ groups x g := fun q h => mem_image_of_mem _ h
  unfold total coeff
  simp only [mul_sum]
  calc
    _ = ∑ s ∈ groups x g, ∑ q ∈ (exits g).filter (fun q => changes x q = s),
          mass (y k) q * F k q := by
      refine sum_congr rfl fun s _ => sum_congr rfl fun q hq => ?_
      rw [← (mem_filter.mp hq).2, ← mul_assoc, factor_mass]
    _ = ∑ q ∈ exits g, mass (y k) q * F k q := sum_fiberwise_of_maps_to em _
    _ = _ := sum_filter_of_ne fun q _ nz => lt_of_not_ge
      (fun ng => nz (by rw [inactive q ng, mul_zero]))

theorem coeff_limit (ly : ∀ i d, Tendsto (fun k => y k i d) atTop (𝓝 (x i d)))
    (f : ℕ → Corner A → ℝ) (F : Corner A → ℝ)
    (lf : ∀ q, Tendsto (fun k => f k q) atTop (𝓝 (F q))) (s : Finset (Σ i, A i)) :
    Tendsto (fun k => coeff x g (y k) (f k) s) atTop (𝓝 (coeff x g x F s)) := by
  apply tendsto_finsetSum
  intro q _
  exact (tendsto_finsetProd (f := fun i k => y k i (q i)) (a := fun i => x i (q i))
    _ (fun i _ => ly i (q i))).mul (lf q)

/-- At fixed kernel g, assume the limiting signed contribution of
each minimal exiting change is strictly negative unless the change
eventually has zero mass. Then the loss is at least proportional to
actual exit probability along the given sequence. -/
theorem product_loss (bx : InBox x) (by' : ∀ k, InBox (y k)) (hg : ∀ q, 0 ≤ g q)
    (ly : ∀ i d, Tendsto (fun k => y k i d) atTop (𝓝 (x i d)))
    (f : ℕ → Corner A → ℝ) (F : Corner A → ℝ)
    (lf : ∀ q, Tendsto (fun k => f k q) atTop (𝓝 (F q)))
    (inactive : ∀ k q, g q = 0 → f k q = 0)
    (tests : ∀ s ∈ groups x g, Minimal (groups x g) s →
      coeff x g x F s < 0 ∨ ∀ᶠ k in atTop, weight (factors x y) k s = 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ k in atTop, prob (f k) (y k) ≤ -b * prob g (y k) := by
  have pos (s) (hs : s ∈ groups x g) : 0 < coeff x g x g s := by
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hs
    refine sum_pos (fun t ht => mul_pos ?_ (mem_filter.mp (mem_filter.mp ht).1).2)
      ⟨q, mem_filter.mpr ⟨hq, rfl⟩⟩
    exact prod_pos fun i hi => lt_of_le_of_ne (bx i (t i)).1 (Ne.symm (mem_filter.mp hi).2)
  have pl (u : Σ i, A i) : Tendsto (fun k => factors x y k u) atTop (𝓝 0) := by
    by_cases hz : x u.1 u.2 = 0
    · simpa [factors, hz] using ly u.1 u.2
    · simp only [factors, ite_eq_right hz]
      exact tendsto_const_nhds
  obtain ⟨b, pb, h⟩ := strict_loss (groups x g) (factors x y)
    (fun k => coeff x g (y k) g) (fun k => coeff x g (y k) (f k))
    (coeff x g x g) (coeff x g x F)
    (fun k u => by unfold factors; split <;> [exact (by' k _ _).1; exact le_rfl]) pl
    (fun k _ _ => sum_nonneg fun q _ => mul_nonneg
      (prod_nonneg fun i _ => (by' k i (q i)).1) (hg q)) pos
    (fun s _ => coeff_limit x y g ly (fun _ => g) g (fun _ => tendsto_const_nhds) s)
    (fun s _ => coeff_limit x y g ly f F lf s) tests
  refine ⟨b, pb, ?_⟩
  filter_upwards [h] with k hk
  rw [total_eq x y g f k (fun q he => inactive k q (le_antisymm he (hg q))),
    total_eq x y g (fun _ => g) k (fun q he => le_antisymm he (hg q))] at hk
  exact hk

end MathEconLib.Probability.RareGroups
