/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.Split
public import MathEconLib.VanishingSignals.Collapse
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# A continuous observation collapsing to a split interval

At any width strictly between zero and one the encoder is a homeomorphism.
In the physical topology the reply graphs converge to the two arms. In the
fixed measurable structure the limit pseudometric retains every label.
-/

@[expose] public section

open Set MeasureTheory unitInterval Function Topology Filter Metric

noncomputable section

namespace MathEconLib.VanishingSignals.Ramp

open splitSpace

/-- The horizontal interval with a vertical interval over zero. -/
abbrev K := ↥(splitSpace (0 : I) (1 : I))

/-- A reply with slope reciprocal to the width, capped at one. -/
def reply (a x : I) : I :=
  ⟨min ((x : ℝ) / a) 1, le_min (div_nonneg x.2.1 a.2.1) zero_le_one, min_le_right _ _⟩

theorem continuous_reply (a : I) : Continuous (reply a) :=
  ((continuous_subtype_val.div_const (a : ℝ)).min continuous_const).subtype_mk _

theorem reply_mul {a : I} (ha : 0 < (a : ℝ)) (r : I) : reply a (a * r) = r := by
  apply Subtype.ext
  change min ((a : ℝ) * r / a) 1 = r
  rw [mul_div_cancel_left₀ _ ha.ne', min_eq_left r.2.2]

/-- At width zero the encoder is the physical projection. -/
def encode (a : I) (z : K) : I :=
  ⟨(1 - (a : ℝ)) * z.val.1 + a * z.val.2,
    add_nonneg (mul_nonneg (sub_nonneg.mpr a.2.2) z.val.1.2.1)
      (mul_nonneg a.2.1 z.val.2.2.1), by
    have h₁ := mul_le_of_le_one_right (sub_nonneg.mpr a.2.2) z.val.1.2.2
    have h₂ := mul_le_of_le_one_right a.2.1 z.val.2.2.2
    linarith⟩

theorem continuous_encode (a : I) : Continuous (encode a) :=
  ((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val.fst)).add
    (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val.snd))).subtype_mk _

theorem encode_fiber (a r : I) : encode a (fiber 0 1 r) = a * r := by
  apply Subtype.ext
  change (1 - (a : ℝ)) * 0 + a * r = (a : ℝ) * r
  ring

theorem reply_encode {a : I} (ha : 0 < (a : ℝ)) (z : K) : reply a (encode a z) = z.val.2 := by
  rcases casesOnArm 0 1 z with ⟨r, rfl⟩ | ⟨x, rfl⟩
  · rw [encode_fiber, reply_mul ha]
    rfl
  · apply Subtype.ext
    change min (((1 - (a : ℝ)) * x + a * 1) / a) 1 = 1
    apply min_eq_right
    rw [le_div_iff₀ ha]
    linarith [mul_nonneg (sub_nonneg.mpr a.2.2) x.2.1]

theorem encode_bijective {a : I} (ha : 0 < (a : ℝ)) (hb : (a : ℝ) < 1) :
    Bijective (encode a) := by
  constructor
  · intro z w h
    have he : z.val.2 = w.val.2 := by rw [← reply_encode ha, ← reply_encode ha w, h]
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) he)
    have hd := congrArg Subtype.val h
    simp only [encode, he, add_left_inj] at hd
    exact mul_left_cancel₀ (sub_pos.mpr hb).ne' hd
  · intro y
    rcases le_total (y : ℝ) a with h | h
    · refine ⟨fiber 0 1 ⟨(y : ℝ) / a, div_nonneg y.2.1 ha.le,
        (div_le_one ha).mpr h⟩, ?_⟩
      rw [encode_fiber]
      exact Subtype.ext (mul_div_cancel₀ (y : ℝ) ha.ne')
    · have hd := sub_pos.mpr hb
      refine ⟨base 0 1 ⟨((y : ℝ) - a) / (1 - a), div_nonneg (sub_nonneg.mpr h) hd.le,
        (div_le_one hd).mpr (by linarith [y.2.2])⟩, ?_⟩
      apply Subtype.ext
      change (1 - (a : ℝ)) * (((y : ℝ) - a) / (1 - a)) + a * 1 = y
      rw [mul_div_cancel₀ _ hd.ne', mul_one, sub_add_cancel]

theorem compact : IsCompact (splitSpace (0 : I) (1 : I)) :=
  ((isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_snd continuous_const)).isCompact

/-- The original scale and the enlarged space have the same topology
when the two arms are parameterized in order. -/
def homeomorph {a : I} (ha : 0 < (a : ℝ)) (hb : (a : ℝ) < 1) : K ≃ₜ I :=
  let := isCompact_iff_compactSpace.mp compact
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (encode_bijective ha hb))
    (continuous_encode a)

/-- Every signal moves by at most the width. -/
theorem moved (a : I) (z : K) : dist (encode a z) z.val.1 ≤ (a : ℝ) := by
  rw [Subtype.dist_eq, Real.dist_eq]
  simp only [encode]
  have h (x : I) : 0 ≤ (a : ℝ) * x ∧ (a : ℝ) * x ≤ a :=
    ⟨mul_nonneg a.2.1 x.2.1, mul_le_of_le_one_right a.2.1 x.2.2⟩
  exact abs_le.mpr ⟨by linarith [h z.val.1, h z.val.2], by linarith [h z.val.1, h z.val.2]⟩

/-- The Hausdorff error of the entire graph is at most the width. -/
theorem graph_error {a : I} (ha : 0 < (a : ℝ)) (hb : (a : ℝ) < 1) :
    hausdorffDist (range fun x ↦ (x, reply a x)) (splitSpace (0 : I) (1 : I)) ≤ (a : ℝ) := by
  have he (z : K) : dist (encode a z, reply a (encode a z)) z.val ≤ (a : ℝ) := by
    rw [Prod.dist_eq, reply_encode ha, dist_self]
    exact max_le (moved a z) ha.le
  apply hausdorffDist_le_of_mem_dist ha.le
  · rintro _ ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := (encode_bijective ha hb).2 x
    exact ⟨_, z.property, he z⟩
  · intro z hz
    exact ⟨_, mem_range_self (encode a ⟨z, hz⟩), (dist_comm _ _).trans_le (he ⟨z, hz⟩)⟩

private theorem ordered (z w : K) :
    (z.val.1 ≤ w.val.1 ∧ z.val.2 ≤ w.val.2) ∨
    (w.val.1 ≤ z.val.1 ∧ w.val.2 ≤ z.val.2) := by
  rcases casesOnArm 0 1 z with ⟨r, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases casesOnArm 0 1 w with ⟨s, rfl⟩ | ⟨y, rfl⟩
  · exact (le_total r s).imp (fun h ↦ ⟨le_rfl, h⟩) (fun h ↦ ⟨le_rfl, h⟩)
  · exact Or.inl ⟨y.2.1, r.2.2⟩
  · exact Or.inr ⟨x.2.1, s.2.2⟩
  · exact (le_total x y).imp (fun h ↦ ⟨h, le_rfl⟩) (fun h ↦ ⟨h, le_rfl⟩)

/-- The two coordinate differences have the same sign. -/
theorem dist_encode (a : I) (z w : K) :
    dist (encode a z) (encode a w) =
      (1 - (a : ℝ)) * dist z.val.1 w.val.1 + a * dist z.val.2 w.val.2 := by
  have h (v u : K) (hv : v.val.1 ≤ u.val.1 ∧ v.val.2 ≤ u.val.2) :
      (encode a v : ℝ) ≤ encode a u :=
    add_le_add (mul_le_mul_of_nonneg_left hv.1 (sub_nonneg.mpr a.2.2))
      (mul_le_mul_of_nonneg_left hv.2 a.2.1)
  simp only [Subtype.dist_eq, Real.dist_eq]
  rcases ordered z w with hw | hw
  · rw [abs_of_nonpos (sub_nonpos.mpr (h z w hw)),
      abs_of_nonpos (sub_nonpos.mpr (show (z.val.1 : ℝ) ≤ w.val.1 from hw.1)),
      abs_of_nonpos (sub_nonpos.mpr (show (z.val.2 : ℝ) ≤ w.val.2 from hw.2))]
    simp only [encode]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (h w z hw)),
      abs_of_nonneg (sub_nonneg.mpr (show (w.val.1 : ℝ) ≤ z.val.1 from hw.1)),
      abs_of_nonneg (sub_nonneg.mpr (show (w.val.2 : ℝ) ≤ z.val.2 from hw.2))]
    simp only [encode]
    ring

/-- A convenient enumeration of positive widths smaller than one. -/
def width (n : ℕ) : I :=
  ⟨1 / ((n : ℝ) + 2), by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

theorem width_pos (n : ℕ) : 0 < (width n : ℝ) := by unfold width; dsimp; positivity

theorem width_lt (n : ℕ) : (width n : ℝ) < 1 :=
  (div_lt_one (by positivity : 0 < (n : ℝ) + 2)).mpr (by linarith)

theorem width_zero : Tendsto (fun n ↦ (width n : ℝ)) atTop (𝓝 0) :=
  squeeze_zero (fun n ↦ (width_pos n).le) (fun n ↦
    one_div_le_one_div_of_le (by positivity) (by linarith : (n : ℝ) + 1 ≤ n + 2))
      tendsto_one_div_add_atTop_nhds_zero_nat

theorem graphs_tendsto :
    Tendsto (fun n ↦ hausdorffDist (range fun x ↦ (x, reply (width n) x))
      (splitSpace (0 : I) (1 : I))) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ hausdorffDist_nonneg)
    (fun n ↦ graph_error (width_pos n) (width_lt n)) width_zero

/-- The interval metric divided by the horizontal scale factor. -/
@[instance_reducible] def pulled (n : ℕ) : PseudoMetricSpace K where
  dist z w := dist (encode (width n) z) (encode (width n) w) / (1 - (width n : ℝ))
  dist_self z := by simp
  dist_comm z w := by rw [dist_comm]
  dist_triangle z w y := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (sub_pos.mpr (width_lt n)).le

theorem gap (n : ℕ) (z w : K) :
    Collapse.gap (pulled n) z w =
      dist z.val.1 w.val.1 + (1 / ((n : ℝ) + 1)) * dist z.val.2 w.val.2 := by
  change dist (encode (width n) z) (encode (width n) w) / (1 - (width n : ℝ)) = _
  rw [dist_encode]
  have hp : 0 < (n : ℝ) + 1 := by positivity
  have hq : 0 < (n : ℝ) + 2 := by positivity
  have he : (width n : ℝ) / (1 - (width n : ℝ)) = 1 / ((n : ℝ) + 1) := by
    rw [div_eq_iff (sub_pos.mpr (width_lt n)).ne']
    simp only [width]
    field_simp
    ring
  rw [add_div, mul_div_cancel_left₀ _ (sub_pos.mpr (width_lt n)).ne', ← he, div_mul_eq_mul_div]

theorem decreasing (z w : K) : Antitone (fun n ↦ Collapse.gap (pulled n) z w) := by
  intro i j hij
  simp only [gap]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (by positivity) (by gcongr)) dist_nonneg)

/-- The limiting distance collapses exactly the vertical coordinate of the observation space. -/
theorem limit_gap (z w : K) :
    Collapse.gap (Collapse.limit pulled decreasing) z w = dist z.val.1 w.val.1 := by
  apply Collapse.physical pulled decreasing (physical 0 1) _ z w
  intro x y
  simp only [gap, physical, add_sub_cancel_left]
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul
    (tendsto_const_nhds (x := dist x.val.2 y.val.2))

end MathEconLib.VanishingSignals.Ramp
