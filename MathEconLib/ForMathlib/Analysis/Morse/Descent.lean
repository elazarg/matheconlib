/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.Morse.Components
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Morse Descent

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

noncomputable section
namespace MathEconLib.Morse
open Filter Set Topology
open scoped ContDiff
variable {I : Type} [Fintype I]
local notation "E" => I → ℝ
variable {V : (I → ℝ) → ℝ} {lo hi x y d : I → ℝ} {a : ℝ} {C D T : Set (I → ℝ)}

/-- Feasible directions at a point of a coordinate box. -/
def Feasible (lo hi x d : E) : Prop :=
  ∀ i, (x i = lo i → 0 ≤ d i) ∧ (x i = hi i → d i ≤ 0)

/-- No feasible direction has negative first derivative. -/
def Stationary (V : (E) → ℝ) (lo hi x : E) : Prop :=
  ∀ d : E, Feasible lo hi x d → 0 ≤ fderiv ℝ V x d

/-- Second derivative along the direction `d`. -/
def Bend (V : (E) → ℝ) (x d : E) := fderiv ℝ (fderiv ℝ V) x d d

theorem line_derivative (v z : E) (t : ℝ) :
    HasDerivAt (fun r : ℝ => z + r • v) v t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add z

theorem line_mean (hv : Differentiable ℝ V) (z v : E) {r : ℝ} (hr : 0 < r) :
    ∃ t ∈ Ioo 0 r, fderiv ℝ V (z + t • v) v = (V (z + r • v) - V z) / r := by
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => V (z + u • v)) (fderiv ℝ V (z + t • v) v) t :=
    (hv _).hasFDerivAt.comp_hasDerivAt t (line_derivative v z t)
  simpa using exists_hasDerivAt_eq_slope (fun u : ℝ => V (z + u • v))
    (fun t => fderiv ℝ V (z + t • v) v) hr
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)

theorem slope_mean (hv : ContDiff ℝ ∞ V) (z v : E) {r : ℝ} (hr : 0 < r) :
    ∃ t ∈ Ioo 0 r, Bend V (z + t • v) v =
      (fderiv ℝ V (z + r • v) v - fderiv ℝ V z v) / r := by
  let f := fun y => fderiv ℝ V y v
  have hd (y : E) : HasFDerivAt f ((fderiv ℝ (fderiv ℝ V) y).flip v) y := by
    have hg := ((gradient_smooth hv).differentiable one_ne_zero y).hasFDerivAt
    have he := hg.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v y)
    rw [ContinuousLinearMap.comp_zero, zero_add] at he
    exact he
  obtain ⟨t, ht, he⟩ := line_mean (V := f) (fun y => (hd y).differentiableAt) z v hr
  rw [(hd _).fderiv] at he
  exact ⟨t, ht, he⟩

theorem continuous_bend (hv : ContDiff ℝ ∞ V) :
    Continuous (fun q : (E) × (E) => Bend V q.1 q.2) :=
  ((((gradient_smooth hv).continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply
    continuous_snd).clm_apply continuous_snd

theorem eventually_feasible (hx : x ∈ Icc lo hi) (hd : Feasible lo hi x d) :
    ∀ᶠ q : (E) × ℝ in 𝓝 (x, 0), q.1 ∈ Icc lo hi → 0 ≤ q.2 →
      q.1 + q.2 • d ∈ Icc lo hi := by
  have h : ∀ᶠ q : (E) × ℝ in 𝓝 (x, 0), ∀ i, q.1 ∈ Icc lo hi → 0 ≤ q.2 →
      lo i ≤ q.1 i + q.2 * d i ∧ q.1 i + q.2 * d i ≤ hi i := by
    apply eventually_all.mpr
    intro i
    have ht : Tendsto (fun q : (E) × ℝ => q.1 i + q.2 * d i) (𝓝 (x, 0)) (𝓝 (x i)) := by
      have hc : Continuous (fun q : (E) × ℝ => q.1 i + q.2 * d i) :=
        ((continuous_apply i).comp continuous_fst).add
          (continuous_snd.mul (continuous_const (y := d i)))
      simpa using hc.tendsto (x, (0 : ℝ))
    have hb : ∀ᶠ q : (E) × ℝ in 𝓝 (x, 0), q.1 ∈ Icc lo hi → 0 ≤ q.2 →
        lo i ≤ q.1 i + q.2 * d i := by
      rcases (hx.1 i).eq_or_lt with he | hp
      · exact Eventually.of_forall fun _ hz hq =>
          (hz.1 i).trans (le_add_of_nonneg_right (mul_nonneg hq ((hd i).1 he.symm)))
      exact (ht.eventually (eventually_gt_nhds hp)).mono fun _ hz _ _ => hz.le
    rcases (hx.2 i).eq_or_lt with he | hp
    · exact hb.mono fun _ hz hy hq => ⟨hz hy hq,
        (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hq ((hd i).2 he))).trans
          (hy.2 i)⟩
    filter_upwards [hb, ht.eventually (eventually_lt_nhds hp)] with q hq hq'
    exact fun hz hp' => ⟨hq hz hp', hq'.le⟩
  filter_upwards [h] with q hq
  exact fun hz ht => ⟨fun i => (hq i hz ht).1, fun i => (hq i hz ht).2⟩

private theorem moving_down (hv : ContDiff ℝ ∞ V)
    (hneg : fderiv ℝ V x d < 0 ∨ Bend V x d < 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ z in 𝓝 x, fderiv ℝ V z d ≤ 0 →
      ∀ t ∈ Ioc 0 r, V (z + t • d) < V z := by
  have h : (∀ᶠ q : (E) × ℝ in 𝓝 (x, 0), fderiv ℝ V (q.1 + q.2 • d) d < 0) ∨
      (∀ᶠ q : (E) × ℝ in 𝓝 (x, 0), Bend V (q.1 + q.2 • d) d < 0) := by
    have hc : Continuous (fun q : (E) × ℝ => q.1 + q.2 • d) :=
      continuous_fst.add (continuous_snd.smul continuous_const)
    rcases hneg with hn | hn
    · left
      exact ((((gradient_smooth hv).continuous.comp hc).clm_apply
        (continuous_const (y := d))).tendsto (x, (0 : ℝ))).eventually
          (eventually_lt_nhds (by simpa using hn))
    · right
      exact (((continuous_bend hv).comp (hc.prodMk (continuous_const (y := d)))).tendsto
        (x, (0 : ℝ))).eventually (eventually_lt_nhds (by simpa using hn))
  have hs : ∃ r : ℝ, 0 < r ∧ ∀ᶠ z in 𝓝 x, fderiv ℝ V z d ≤ 0 →
      ∀ t ∈ Ioo 0 r, fderiv ℝ V (z + t • d) d < 0 := by
    rw [nhds_prod_eq, eventually_prod_iff, eventually_prod_iff] at h
    rcases h with ⟨p,hp,q,hq,hn⟩ | ⟨p,hp,q,hq,hn⟩
    · obtain ⟨r, hr, hq'⟩ := Metric.mem_nhds_iff.mp hq
      refine ⟨r, hr, hp.mono ?_⟩
      intro z hz _ t ht
      exact hn hz (hq' (by simpa [Metric.mem_ball, abs_of_pos ht.1] using ht.2))
    · obtain ⟨r, hr, hq'⟩ := Metric.mem_nhds_iff.mp hq
      refine ⟨r, hr, hp.mono ?_⟩
      intro z hz hd t ht
      obtain ⟨u, hu, he⟩ := slope_mean hv z d ht.1
      have hh : Bend V (z + u • d) d < 0 :=
        hn hz (hq' (by simpa [Metric.mem_ball, abs_of_pos hu.1] using hu.2.trans ht.2))
      rw [he, div_lt_iff₀ ht.1, zero_mul, sub_neg] at hh
      exact hh.trans_le hd
  obtain ⟨r, hr, hh⟩ := hs
  refine ⟨r, hr, hh.mono ?_⟩
  intro z hz hd t ht
  obtain ⟨u, hu, he⟩ := line_mean (hv.differentiable (by simp)) z d ht.1
  have hn := hz hd u ⟨hu.1, hu.2.trans_le ht.2⟩
  rwa [he, div_lt_iff₀ ht.1, zero_mul, sub_neg] at hn

omit [Fintype I] in
private theorem line_preconnected {A : Set ℝ} (ha : IsPreconnected A) (z v : E) :
    IsPreconnected ((fun u : ℝ => z + u • v) '' A) :=
  ha.image _ (continuous_const.add (continuous_id.smul continuous_const)).continuousOn

/-- A fixed short translation joins all nearby lower points whose slope
in the chosen direction is nonpositive to the same lower component. -/
theorem downward_branch (hv : ContDiff ℝ ∞ V) (hx : x ∈ Icc lo hi)
    (hd : Feasible lo hi x d) (hs : fderiv ℝ V x d ≤ 0)
    (hneg : fderiv ℝ V x d < 0 ∨ Bend V x d < 0) :
    ∃ C ∈ parts (below V lo hi (V x)),
      x ∈ closure C ∧ (∀ᶠ t : ℝ in 𝓝[>] 0, x + t • d ∈ C) ∧
      (∀ᶠ z in 𝓝 x, z ∈ below V lo hi (V x) → fderiv ℝ V z d ≤ 0 → z ∈ C) := by
  let T := below V lo hi (V x)
  obtain ⟨r, hr, hm⟩ := moving_down hv hneg
  have hf := eventually_feasible hx hd
  rw [nhds_prod_eq, eventually_prod_iff] at hf
  obtain ⟨P, hp, Q, hq, hf⟩ := hf
  obtain ⟨R, hpR, hR⟩ := Metric.mem_nhds_iff.mp hq
  let b := min r (R/2)
  have pb : 0 < b := lt_min hr (half_pos hpR)
  have br : b ≤ r := min_le_left _ _
  have bR : b < R := (min_le_right _ _).trans_lt (half_lt_self hpR)
  have hbox (z : E) (hz : z ∈ Icc lo hi) (hP : P z) (t : ℝ) (ht : t ∈ Icc 0 b) :
      z + t • d ∈ Icc lo hi :=
    hf hP (hR (by simpa [Metric.mem_ball, abs_of_nonneg ht.1] using ht.2.trans_lt bR)) hz ht.1
  let w := x + b • d
  have hpath (t : ℝ) (ht : t ∈ Ioc 0 b) : x + t • d ∈ T :=
    ⟨hbox x hx hp.self_of_nhds t ⟨ht.1.le, ht.2⟩, hm.self_of_nhds hs t ⟨ht.1, ht.2.trans br⟩⟩
  have hw : w ∈ T := hpath b ⟨pb, le_rfl⟩
  let C := connectedComponentIn T w
  have hc : C ∈ parts T := ⟨w, hw, rfl⟩
  have hcw : w ∈ C := mem_connectedComponentIn hw
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • d ∈ C := by
    have hh :=
      (line_preconnected (isPreconnected_Ioc (a := 0) (b := b)) x d).subset_connectedComponentIn
       (F := T) (x := w) ⟨b, ⟨pb, le_rfl⟩, rfl⟩
        (image_subset_iff.mpr (fun _ ht => hpath _ ht))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds pb)] with t ht ht'
    exact hh ⟨t, ⟨ht, le_of_lt ht'⟩, rfl⟩
  have hc' : Tendsto (fun t : ℝ => x + t • d) (𝓝[>] 0) (𝓝 x) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (line_derivative d x 0).continuousAt.tendsto
  refine ⟨C, hc, mem_closure_of_tendsto hc' he, he, ?_⟩
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.mp (part_nhds hv.continuous hc hcw)
  have ht : Tendsto (fun z : E => z + b • d) (𝓝 x) (𝓝 w) :=
    (continuous_id.add continuous_const).tendsto x
  filter_upwards [hm, hp, ht.eventually (Metric.ball_mem_nhds w hε)] with z hz hP hb'
  intro hzT hgrad
  have hz' : z + b • d ∈ C := hb ⟨hb', hbox z hzT.1 hP b ⟨pb.le, le_rfl⟩⟩
  have hsub : (fun t : ℝ => z + t • d) '' Icc 0 b ⊆ T := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨hbox z hzT.1 hP t ht, ?_⟩
    rcases ht.1.eq_or_lt with h0 | hpos
    · subst t
      simpa using (show V z < V x from hzT.2)
    exact (hz hgrad t ⟨hpos, ht.2.trans br⟩).trans hzT.2
  rw [part_eq hc hz']
  exact (line_preconnected isPreconnected_Icc z d).subset_connectedComponentIn
    ⟨b, ⟨pb.le, le_rfl⟩, rfl⟩ hsub ⟨0, ⟨le_rfl, pb.le⟩, by simp⟩

/-- A nonstationary level point lies in the closure of a unique strict component. -/
theorem nonstationary_single (hv : ContDiff ℝ ∞ V) (hx : x ∈ Icc lo hi)
    (hs : ¬Stationary V lo hi x) :
    ∃ C ∈ parts (below V lo hi (V x)), x ∈ closure C ∧
      ∀ D ∈ parts (below V lo hi (V x)), x ∈ closure D → D = C := by
  unfold Stationary at hs
  push Not at hs
  obtain ⟨d, hd, hn⟩ := hs
  obtain ⟨C, hc, hcx, _, hp⟩ := downward_branch hv hx hd hn.le (.inl hn)
  refine ⟨C, hc, hcx, ?_⟩
  intro D hD hDx
  have he : ∀ᶠ z in 𝓝 x, fderiv ℝ V z d < 0 :=
    (((gradient_smooth hv).continuous.clm_apply continuous_const).tendsto x).eventually
      (eventually_lt_nhds hn)
  obtain ⟨z, ⟨hz, hz'⟩, hzd⟩ := mem_closure_iff_nhds.mp hDx _ (hp.and he)
  exact part_eq_of_meet hD hc hzd (hz (part_subset hD hzd) hz'.le)

/-- An inward stationary point with negative curvature along d admits
at most two incident components. The sign of the directional derivative
selects a side for all sufficiently close lower labels. -/
theorem negative_branches (hv : ContDiff ℝ ∞ V) (hx : x ∈ Icc lo hi)
    (hd : Feasible lo hi x d) (hd' : Feasible lo hi x (-d)) (hs : Stationary V lo hi x)
    (hn : Bend V x d < 0) :
    ∃ C D, C ∈ parts (below V lo hi (V x)) ∧ D ∈ parts (below V lo hi (V x)) ∧
      x ∈ closure C ∧ x ∈ closure D ∧
      (∀ᶠ t : ℝ in 𝓝[>] 0, x + t • d ∈ C ∧ x - t • d ∈ D) ∧
      (∀ᶠ z in 𝓝 x, z ∈ below V lo hi (V x) →
        (fderiv ℝ V z d ≤ 0 → z ∈ C) ∧ (0 ≤ fderiv ℝ V z d → z ∈ D)) ∧
      ∀ B ∈ parts (below V lo hi (V x)), x ∈ closure B → B = C ∨ B = D := by
  have h₁ := hs d hd
  have h₂ := hs (-d) hd'
  rw [map_neg, neg_nonneg] at h₂
  have h₃ : fderiv ℝ V x (-d) ≤ 0 := by simpa using h₁
  have hn' : Bend V x (-d) < 0 := by simpa [Bend] using hn
  obtain ⟨C, hc, hcx, hc', hp⟩ := downward_branch hv hx hd h₂ (.inr hn)
  obtain ⟨D, he, hex, he', hq⟩ := downward_branch hv hx hd' h₃ (.inr hn')
  refine ⟨C, D, hc, he, hcx, hex, ?_, ?_, ?_⟩
  · filter_upwards [hc', he'] with t ht ht'
    exact ⟨ht, by simpa [sub_eq_add_neg] using ht'⟩
  · filter_upwards [hp, hq] with z hz hz'
    exact fun hb => ⟨hz hb, fun h => hz' hb (by simpa using h)⟩
  · intro B hb hbx
    obtain ⟨z, ⟨hz, hz'⟩, hzb⟩ := mem_closure_iff_nhds.mp hbx _ (hp.and hq)
    rcases le_total (fderiv ℝ V z d) 0 with h | h
    · exact .inl (part_eq_of_meet hb hc hzb (hz (part_subset hb hzb) h))
    · exact .inr (part_eq_of_meet hb he hzb (hz' (part_subset hb hzb) (by simpa using h)))

end MathEconLib.Morse
