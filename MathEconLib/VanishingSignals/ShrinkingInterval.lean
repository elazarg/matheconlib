/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.MetricColimit
public import MathEconLib.VanishingSignals.Ramp

/-!
# The shrinking intervals in Set, Top, Meas, PMet and Met

Stage `n` is the interval with right endpoint `1/(n+1)`, so that stage
zero is the unit interval. The arrows carry `u/(n+1)` to `u/(m+1)`.
The topological colimit is the unit interval. The metric colimit is a
point. The forgetful functor from Met to Top fails to preserve it.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Function Set Topology Filter

noncomputable section

namespace MathEconLib.VanishingSignals

universe u v

namespace ShrinkingInterval

open unitInterval

/-- The first interval has width one. -/
def width (n : ℕ) : I :=
  ⟨1 / ((n : ℝ) + 1), by positivity, (div_le_one (by positivity)).mpr (by simp)⟩

lemma width_pos (n : ℕ) : 0 < (width n : ℝ) := by unfold width; dsimp; positivity

lemma width_zero : Tendsto (fun n ↦ (width n : ℝ)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The actual set of signals at a given scale. -/
abbrev Signal (n : ℕ) := ↥(Icc (0 : ℝ) (width n : ℝ))

/-- Include the realized small interval in the full action interval. -/
def action {n : ℕ} (x : Signal n) : I :=
  ⟨x, x.property.1, x.property.2.trans (width n).property.2⟩

/-- Encode the label with the physical signal `u/(n+1)`. -/
def send (n : ℕ) (a : I) : Signal n :=
  ⟨(width n : ℝ) * a, mul_nonneg (width_pos n).le a.property.1,
    mul_le_of_le_one_right (width_pos n).le a.property.2⟩

/-- Read the rank of a signal in its current interval. -/
def decode (n : ℕ) (x : Signal n) : I :=
  ⟨(x : ℝ) / width n, div_nonneg x.property.1 (width_pos n).le,
    (div_le_one (width_pos n)).mpr x.property.2⟩

theorem send_val (n : ℕ) (a : I) : (send n a : ℝ) = a / ((n : ℝ) + 1) := by
  change 1 / ((n : ℝ) + 1) * a = _
  ring

theorem decode_val (n : ℕ) (x : Signal n) : (decode n x : ℝ) = ((n : ℝ) + 1) * x := by
  change (x : ℝ) / (1 / ((n : ℝ) + 1)) = _
  rw [one_div, div_inv_eq_mul, mul_comm]

@[simp] lemma decode_send (n : ℕ) (a : I) : decode n (send n a) = a :=
  Subtype.ext (mul_div_cancel_left₀ _ (width_pos n).ne')

@[simp] lemma send_decode (n : ℕ) (x : Signal n) : send n (decode n x) = x :=
  Subtype.ext (mul_div_cancel₀ _ (width_pos n).ne')

/-- Rescaling gives a homeomorphism at every positive width. -/
def chart (n : ℕ) : I ≃ₜ Signal n where
  toFun := send n
  invFun := decode n
  left_inv := decode_send n
  right_inv := send_decode n
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.div_const _).subtype_mk _

lemma dist_send (n : ℕ) (a b : I) :
    dist (send n a) (send n b) = (width n : ℝ) * dist a b := by
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  change |(width n : ℝ) * a - (width n : ℝ) * b| = _
  rw [← mul_sub, abs_mul, abs_of_pos (width_pos n)]

/-- The diagram whose arrows preserve rank. -/
def system : Rescaling ℕ I where
  stage n := MetCat.of (Signal n)
  code := chart
  decreasing := by
    intro a b i j hij
    change dist (send j a) (send j b) ≤ dist (send i a) (send i b)
    rw [dist_send, dist_send]
    exact mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity) (by gcongr)) dist_nonneg

/-- The connecting map on physical signals, in the forward direction. -/
def transfer (n m : ℕ) (x : Signal n) : Signal m := send m (decode n x)

theorem transfer_val (n m : ℕ) (x : Signal n) :
    (transfer n m x : ℝ) = ((n : ℝ) + 1) / ((m : ℝ) + 1) * x := by
  rw [transfer, send_val, decode_val]
  ring

theorem map_apply {n m : ℕ} (h : n ≤ m) (x : Signal n) :
    system.diagram.map (homOfLE h) x = transfer n m x := rfl

theorem compatible (n m : ℕ) (x : Signal n) :
    decode m (transfer n m x) = decode n x := decode_send _ _

/-- The equilibrium response on the full interval agrees with the
categorical decoder on realized signals. -/
theorem reply_eq (n : ℕ) (x : Signal n) :
    Ramp.reply (width n) (action x) = decode n x := by
  apply Subtype.ext
  exact min_eq_left (decode n x).property.2

/-- Every pair of labels has vanishing physical distance. -/
theorem projection : system.Projection (fun _ ↦ ()) := by
  refine ⟨fun _ ↦ ⟨0, rfl⟩, fun a b ↦ ?_⟩
  change Tendsto (fun n ↦ dist (send n a) (send n b)) atTop (𝓝 (dist () ()))
  simpa only [dist_send, dist_self, zero_mul] using width_zero.mul
    (tendsto_const_nhds (x := dist a b))

/-- The topological legs are the original compatible decoders. -/
theorem decoder_leg (n : ℕ) (x : Signal n) : system.topCocone.ι.app n x = decode n x := rfl

/-- PMet retains the points and gives them the zero pseudometric. -/
theorem all_distances_zero (a b : system.pseudo) : dist a b = 0 :=
  (projection.physical a b).trans (dist_self _)

/-- The forgetful functor from metric spaces with nonexpansive maps to
topological spaces fails to preserve the shrinking-interval colimit. -/
theorem not_preserved :
    ¬ PreservesColimit system.diagram (forget₂ MetCat TopCat) :=
  projection.not_preserved fun h ↦ zero_ne_one (h (show () = () from rfl)
    (a₁ := (0 : I)) (a₂ := 1))

/-- All five computations for one diagram. The apex of `topCocone` is
the usual interval, of `pseudoCocone` the zero-distance interval, and
of `metricCocone` the one-point space. -/
theorem five_colimits :
    Nonempty (IsColimit ((forget TopCat).mapCocone system.topCocone)) ∧
    Nonempty (IsColimit system.topCocone) ∧
    Nonempty (IsColimit (Borel.mapCocone system.topCocone)) ∧
    Nonempty (IsColimit system.pseudoCocone) ∧
    Nonempty (IsColimit projection.metricCocone) ∧
    ¬ PreservesColimit system.diagram (forget₂ MetCat TopCat) :=
  ⟨⟨system.setColimit⟩, ⟨system.topColimit⟩, ⟨system.measColimit⟩, ⟨system.pseudoColimit⟩,
    ⟨projection.metricColimit⟩, not_preserved⟩

end ShrinkingInterval

end MathEconLib.VanishingSignals
