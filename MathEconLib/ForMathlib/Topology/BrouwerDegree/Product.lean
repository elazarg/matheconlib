/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import MathEconLib.ForMathlib.Topology.BrouwerDegree.Blocks
public import MathEconLib.ForMathlib.Topology.BrouwerDegree.Heinz

/-!
# Product formula for Brouwer degree

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

/-! Product formula for continuous degrees in different dimensions.
The test density on the product is the product of the original densities.
Fubini then separates the Heinz integral, and smooth homotopy invariance
identifies this value on a whole neighborhood of the product map. -/
noncomputable section
namespace MathEconLib.BrouwerDegree
open Filter Topology MeasureTheory Heinz
open scoped ContDiff
variable {J : Type} [Fintype J] {d : J → ℕ}

/-- Product of normalized bump densities on the individual blocks. -/
def productDensity (d : J → ℕ) : Density (Blocks d) where
  val x := ∏ j, MathEconLib.Brouwer.bump (d j) (x j)
  smooth := by
    classical
    have aux (t : Finset J) :
        ContDiff ℝ ∞ (fun x : Blocks d => ∏ j ∈ t, MathEconLib.Brouwer.bump (d j) (x j)) := by
      induction t using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact contDiff_const
      | @insert j t hj ih =>
        simp only [Finset.prod_insert hj]
        exact (MathEconLib.Brouwer.contDiff_bump.comp
          (contDiff_apply ℝ (fun i => Vec (d i)) j)).mul ih
    exact aux _
  vanishes := by
    intro x h
    have hn : ¬ ∀ j, ‖x j‖ < 1 / 2 := by
      rw [← pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)]
      exact not_lt.mpr h
    obtain ⟨j, hj⟩ := not_forall.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (MathEconLib.Brouwer.bump_eq_zero (le_of_not_gt hj))

theorem integral_product {f : ∀ j, Vec (d j) → Vec (d j)}
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (O : ∀ j, Set (Vec (d j))) :
    Heinz.J (productDensity d) (productMap f) (Set.univ.pi O) =
      ∏ j, MathEconLib.Brouwer.J (f j) (O j) := by
  let H (j : J) (z : Vec (d j)) :=
    MathEconLib.Brouwer.bump (d j) (f j z) * (fderiv ℝ (f j) z).det
  have eq (z : Blocks d) : (productDensity d).val (productMap f z) *
      (fderiv ℝ (productMap f) z).det = ∏ j, H j (z j) := by
    rw [product_det hf, show (∏ j, H j (z j)) =
      (∏ j, MathEconLib.Brouwer.bump (d j) (f j (z j))) * ∏ j, (fderiv ℝ (f j) (z j)).det from
        Finset.prod_mul_distrib]
    rfl
  unfold Heinz.J
  simp_rw [eq]
  rw [volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod H

private theorem frontier_block (O : ∀ j, Set (Vec (d j))) (ho : ∀ j, IsOpen (O j))
    {z : Blocks d} (hz : z ∈ frontier (Set.univ.pi O)) : ∃ j, z j ∈ frontier (O j) := by
  have hopen := isOpen_set_pi Set.finite_univ (fun j _ => ho j)
  rw [hopen.frontier_eq] at hz
  obtain ⟨hc, hn⟩ := hz
  rw [closure_pi_set] at hc
  by_contra! h
  apply hn
  intro j hj
  by_contra hm
  exact h j ((ho j).frontier_eq.symm ▸ (show z j ∈ closure (O j) \ O j from ⟨hc j hj, hm⟩))

variable {f : ∀ j, Vec (d j) → Vec (d j)} {O : ∀ j, Set (Vec (d j))}

theorem separation (hf : ∀ j, Continuous (f j)) (hb : ∀ j, Bornology.IsBounded (O j))
    (hz : ∀ j, ∀ x ∈ frontier (O j), f j x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ j, ∀ x ∈ frontier (O j), 2 * r ≤ ‖f j x‖ := by
  choose m pos bound using fun j => MathEconLib.Brouwer.exists_pos_le_norm
    (MathEconLib.Brouwer.isCompact_frontier_of_isBounded (hb j)) (hf j).continuousOn (hz j)
  have tail : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ j, 2 * r ≤ m j := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (half_pos (pos j)))] with r hr
    change r < m j / 2 at hr
    linarith
  obtain ⟨r, hr, h⟩ := (tail.and self_mem_nhdsWithin).exists
  exact ⟨r, h, fun j x hx => (hr j).trans (bound j x hx)⟩

/-- Product formula on a uniform neighborhood of an independent product
map. All sufficiently accurate smooth approximations and all sufficiently
large rescalings give the same number. -/
theorem product_formula (hf : ∀ j, Continuous (f j)) (ho : ∀ j, IsOpen (O j))
    (hb : ∀ j, Bornology.IsBounded (O j))
    (hz : ∀ j, ∀ x ∈ frontier (O j), f j x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ h : Blocks d → Blocks d, ContDiff ℝ ∞ h →
      (∀ x ∈ frontier (Set.univ.pi O), ‖h x - productMap f x‖ < r) →
      ∀ c : ℝ, 0 < c → 1 ≤ c * r →
      Heinz.J (productDensity d) (c • h) (Set.univ.pi O) =
        ∏ j, degree (f j) (O j) := by
  obtain ⟨r, hr, sep⟩ := separation hf hb hz
  choose g smooth near using fun j => MathEconLib.Brouwer.exists_contDiff_approx
    (isClosed_closure (s := O j)) (hf j).continuousOn hr
  let V := Set.univ.pi O
  have opened : IsOpen V := isOpen_set_pi Set.finite_univ (fun j _ => ho j)
  have bounded : Bornology.IsBounded V := Bornology.IsBounded.pi hb
  have offset {E : Type} [NormedAddCommGroup E] {u v : E} (h : 2 * r ≤ ‖v‖)
      (hu : ‖u - v‖ < r) : r ≤ ‖u‖ := by
    have aux := norm_sub_norm_le v u
    rw [norm_sub_rev] at aux
    linarith
  refine ⟨r, hr, fun h hh close c hc scale => ?_⟩
  have large {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
      (hl : r ≤ ‖x‖) : 1 ≤ ‖c • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    exact scale.trans (mul_le_mul_of_nonneg_left hl hc.le)
  have each (j : J) : degree (f j) (O j) = MathEconLib.Brouwer.J (c • g j) (O j) := by
    have good : MathEconLib.Brouwer.GoodApprox (f j) (g j) (O j) := by
      refine ⟨smooth j, fun x hx => ?_⟩
      exact (near j x (frontier_subset_closure hx)).trans_le (by linarith only [sep j x hx, hr])
    rw [degree, MathEconLib.Brouwer.deg_eq (ho j) (hb j) good]
    exact MathEconLib.Brouwer.dsm_eq (smooth j) (ho j) (hb j) hc fun x hx =>
      large (offset (sep j x hx) (near j x (frontier_subset_closure hx)))
  let H (q : ℝ × Blocks d) := c • ((1 - q.1) • h q.2 + q.1 • productMap g q.2)
  have hH : ContDiff ℝ ∞ H :=
    (((contDiff_const.sub contDiff_fst).smul (hh.comp contDiff_snd)).add
      (contDiff_fst.smul ((product_smooth smooth).comp contDiff_snd))).const_smul c
  have gap (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : Blocks d) (hx : x ∈ frontier V) :
      1 ≤ ‖H (t,x)‖ := by
    obtain ⟨j, hj⟩ := frontier_block O ho hx
    have sep' : 2 * r ≤ ‖productMap f x‖ :=
      (sep j (x j) hj).trans (norm_le_pi_norm (productMap f x) j)
    have hcl : x ∈ closure (Set.univ.pi O) := frontier_subset_closure hx
    rw [closure_pi_set] at hcl
    have aux : ‖productMap g x - productMap f x‖ < r :=
      (pi_norm_lt_iff hr).mpr fun i => near i (x i) (hcl i (Set.mem_univ _))
    apply large
    apply offset sep'
    rw [← dist_eq_norm, ← Metric.mem_ball]
    exact convex_ball (productMap f x) r
      (by rw [Metric.mem_ball, dist_eq_norm]; exact close x hx)
      (by rw [Metric.mem_ball, dist_eq_norm]; exact aux)
      (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have eq := J_homotopy (productDensity d) hH opened bounded gap
  simp only [H, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at eq
  have hcg (j : J) : ContDiff ℝ ∞ (c • g j) := contDiff_const.smul (smooth j)
  exact eq.trans ((integral_product hcg O).trans (Finset.prod_congr rfl fun j _ => (each j).symm))

/-- A nonzero degree in each factor ensures a zero of every sufficiently
small continuous perturbation. Perturbations may couple all the blocks. -/
theorem product_stable (hf : ∀ j, Continuous (f j)) (ho : ∀ j, IsOpen (O j))
    (hb : ∀ j, Bornology.IsBounded (O j))
    (hz : ∀ j, ∀ x ∈ frontier (O j), f j x ≠ 0) (hn : ∀ j, degree (f j) (O j) ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ h : Blocks d → Blocks d, Continuous h →
      (∀ x ∈ frontier (Set.univ.pi O), ‖h x - productMap f x‖ < r) →
      ∃ x ∈ Set.univ.pi O, h x = 0 := by
  obtain ⟨r, hr, formula⟩ := product_formula hf ho hb hz
  obtain ⟨δ, hp, sep⟩ := separation hf hb hz
  let e := min (r / 2) δ
  have he : 0 < e := lt_min (half_pos hr) hp
  have er : e ≤ r / 2 := min_le_left _ _
  have ed : e ≤ δ := min_le_right _ _
  refine ⟨e, he, fun h hh close => ?_⟩
  by_contra! empty
  let V := Set.univ.pi O
  have hv : Bornology.IsBounded V := Bornology.IsBounded.pi hb
  have hzero (x) (hx : x ∈ closure V) : h x ≠ 0 := by
    by_cases inside : x ∈ V
    · exact empty x inside
    have hx' : x ∈ frontier V :=
      ⟨hx, fun hm => inside (interior_subset hm)⟩
    obtain ⟨j, hj⟩ := frontier_block O ho hx'
    have low : 2 * δ ≤ ‖productMap f x‖ :=
      (sep j (x j) hj).trans (norm_le_pi_norm (productMap f x) j)
    intro eq
    have hi := close x hx'
    rw [eq, zero_sub, norm_neg] at hi
    linarith
  obtain ⟨m, hm, lower⟩ := MathEconLib.Brouwer.exists_pos_le_norm
    hv.isCompact_closure hh.continuousOn hzero
  obtain ⟨g, hg, near⟩ := MathEconLib.Brouwer.exists_contDiff_approx
    (isClosed_closure (s := V)) hh.continuousOn (lt_min he (half_pos hm))
  have hg' (x : Blocks d) (hx : x ∈ frontier V) : ‖g x - productMap f x‖ < r := by
    have hh' := (near x (frontier_subset_closure hx)).trans_le (min_le_left _ _)
    linarith only [hh', er, close x hx,
      norm_sub_le_norm_sub_add_norm_sub (g x) (h x) (productMap f x)]
  let c := 1 / min r (m / 2)
  have pc : 0 < c := by unfold c; positivity
  have hc : 1 ≤ c * min r (m / 2) := (one_div_mul_cancel (by positivity : min r (m / 2) ≠ 0)).ge
  have eq := formula g hg hg' c pc (hc.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) pc.le))
  have zero : Heinz.J (productDensity d) (c • g) V = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hi := (near x (subset_closure hx)).trans_le (min_le_right _ _)
    have aux := norm_sub_norm_le (h x) (g x)
    rw [norm_sub_rev] at aux
    have low : m / 2 ≤ ‖g x‖ := by linarith only [hi, aux, lower x (subset_closure hx)]
    have large : 1 / 2 ≤ ‖(c • g) x‖ := by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg pc.le]
      exact (show (1 : ℝ)/2 ≤ 1 by norm_num).trans
        (hc.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans low) pc.le))
    rw [(productDensity d).vanishes large, zero_mul]
  exact (Finset.prod_ne_zero_iff.mpr (fun j _ => hn j)) (eq.symm.trans zero)

end MathEconLib.BrouwerDegree
