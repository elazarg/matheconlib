/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.Probability.FinDist.Law

/-!
# Conditional corrections on rare events

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

/-!
# Conditional label corrections (state-potentials §7)

Work one coordinate at a time. An action is the player's own draw, and the
conditional exit kernel already averages over the other players and Nature.
Only supported actions need a hazard bound. In the exceptional case even a
certain exit is allowed, as the correction is identically zero on support.
-/

noncomputable section
namespace MathEconLib.Probability.Correction
open Finset

variable {A E : Type} [Fintype A] [Fintype E]

/-- Conditional exit masses form a subprobability for each action. -/
structure Kernel (A E : Type) [Fintype A] [Fintype E] where
  /-- Distribution of the initial choice. -/
  x : Law A
  /-- Conditional mass assigned to each exit outcome. -/
  exit : A → E → ℝ
  pos : ∀ a t, 0 ≤ exit a t
  subprob : ∀ a, ∑ t, exit a t ≤ 1

namespace Kernel
variable (K : Kernel A E)

/-- Conditional probability of exit. -/
def p (a : A) := ∑ t, K.exit a t
/-- Unconditional probability of exit. -/
def q := K.x.mean K.p
/-- Exit contribution to the expectation given the initial choice. -/
def row (f : E → ℝ) (a : A) := ∑ t, K.exit a t * f t
/-- Average contribution of exits to the expectation. -/
def total (f : E → ℝ) := K.x.mean (K.row f)

/-- The numerator uses the unconditional excess. This avoids conditioning
on a null exit event. The quotient is zero when its denominator is zero. -/
def h (f : E → ℝ) (a : A) := (K.total f - K.row f a) / (1 - K.p a)

/-- Either hazards are uniformly small on support or every supported action
has zero conditional excess. -/
def Admissible (f : E → ℝ) (δ : ℝ) : Prop :=
  (∀ a, 0 < K.x.mass a → K.p a ≤ δ) ∨ (∀ a, 0 < K.x.mass a → K.row f a = 0)

variable {f : E → ℝ} {δ B : ℝ}

theorem row_bound (bound : ∀ t, |f t| ≤ B) (a : A) :
    |K.row f a| ≤ K.p a * B := by
  unfold row p
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  rw [abs_mul, abs_of_nonneg (K.pos a t)]
  exact mul_le_mul_of_nonneg_left (bound t) (K.pos a t)

theorem total_bound (bound : ∀ t, |f t| ≤ B) : |K.total f| ≤ K.q * B := by
  unfold total q Law.mean
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_of_nonneg (K.x.pos a), mul_assoc]
  exact mul_le_mul_of_nonneg_left (K.row_bound bound a) (K.x.pos a)

theorem row_sub (u : E → ℝ) (w : ℝ) (a : A) :
    K.row (fun t => u t - w) a = K.row u a - K.p a * w := by
  simp only [row, p, mul_sub, sum_sub_distrib, sum_mul]

theorem exceptional (hz : ∀ a, 0 < K.x.mass a → K.row f a = 0) :
    K.total f = 0 ∧ ∀ a, 0 < K.x.mass a → K.h f a = 0 := by
  have ht : K.total f = 0 := (K.x.congr_support (g := fun _ => 0) hz).trans (K.x.const 0)
  exact ⟨ht, fun a ha => by simp [h, ht, hz a ha]⟩

theorem balance (small : δ < 1) (adm : K.Admissible f δ)
    (a : A) (ha : 0 < K.x.mass a) :
    (1 - K.p a) * K.h f a = K.total f - K.row f a := by
  rcases adm with hp | hz
  · exact mul_div_cancel₀ _ (sub_pos.mpr ((hp a ha).trans_lt small)).ne'
  · obtain ⟨ht, hh⟩ := K.exceptional hz
    simp [hh a ha, ht, hz a ha]

/-- On every supported action the actual expected next label is the
same, with the correction applied only on transitions that stay. -/
theorem conditional_ic (u : E → ℝ) (w : ℝ) (small : δ < 1)
    (adm : K.Admissible (fun t => u t - w) δ) (a : A) (ha : 0 < K.x.mass a) :
    (1 - K.p a) * (w + K.h (fun t => u t - w) a) + K.row u a =
      w + K.total (fun t => u t - w) := by
  rw [mul_add, K.balance small adm a ha, K.row_sub]
  ring

theorem stay_mean (small : δ < 1) (adm : K.Admissible f δ) :
    K.x.mean (fun a => (1 - K.p a) * K.h f a) = 0 := by
  rw [K.x.congr_support (g := fun a => K.total f - K.row f a) (K.balance small adm)]
  simp only [Law.mean, mul_sub, sum_sub_distrib, ← sum_mul, K.x.total, one_mul]
  exact sub_self _

theorem uniform_bound (hB : 0 ≤ B) (bound : ∀ t, |f t| ≤ B)
    (hd : 0 ≤ δ) (small : δ ≤ 1 / 2) (adm : K.Admissible f δ)
    (a : A) (ha : 0 < K.x.mass a) : |K.h f a| ≤ 4 * B * δ := by
  rcases adm with hp | hz
  · have hq : K.q ≤ δ :=
      (K.x.mono_support (g := fun _ => δ) hp).trans_eq (K.x.const δ)
    have hden : 1 / 2 ≤ 1 - K.p a := by linarith [hp a ha]
    have hpos : 0 < 1 - K.p a := by linarith
    rw [h, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    calc
      _ ≤ |K.total f| + |K.row f a| := abs_sub _ _
      _ ≤ δ * B + δ * B :=
        add_le_add ((K.total_bound bound).trans (mul_le_mul_of_nonneg_right hq hB))
          ((K.row_bound bound a).trans (mul_le_mul_of_nonneg_right (hp a ha) hB))
      _ = 4 * B * δ * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden
        (mul_nonneg (mul_nonneg (by norm_num) hB) hd)
  · rw [(K.exceptional hz).2 a ha, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hB) hd

/-- The expected absolute correction on stays is at most twice the total
exit probability times the bound on exit payoffs. The factor for staying
cancels the denominator of the correction. -/
theorem stay_abs (small : δ < 1) (adm : K.Admissible f δ) (bd : ∀ t, |f t| ≤ B) :
    K.x.mean (fun a => (1 - K.p a) * |K.h f a|) ≤ 2 * (K.q * B) := by
  have h (a : A) (ha : 0 < K.x.mass a) :
      (1 - K.p a) * |K.h f a| ≤ K.q * B + B * K.p a := by
    rw [← abs_of_nonneg (show 0 ≤ 1 - K.p a from sub_nonneg.mpr (K.subprob a)),
      ← abs_mul, K.balance small adm a ha, mul_comm B]
    exact (abs_sub _ _).trans (add_le_add (K.total_bound bd) (K.row_bound bd a))
  refine (K.x.mono_support h).trans_eq ?_
  rw [Law.add, Law.const, Law.smul, mul_comm B, two_mul]
  rfl

/-- Marginal exit masses factor as the hazard times a conditional law. -/
def ExitLaw (q : ℝ) (r : Law E) : Prop :=
  ∀ t, K.x.mean (fun a => K.exit a t) = q * r.mass t

theorem total_of_exitLaw {q : ℝ} {r : Law E} (law : K.ExitLaw q r) (u : E → ℝ) :
    K.total u = q * r.mean u := by
  calc
    _ = ∑ t, K.x.mean (fun a => K.exit a t) * u t := by
      simp only [total, row, Law.mean, mul_sum, sum_mul, mul_assoc]
      exact sum_comm
    _ = _ := by
      conv_rhs => rw [Law.mean, mul_sum]
      exact sum_congr rfl fun t _ => by rw [law t, mul_assoc]

theorem q_of_exitLaw {z : ℝ} {r : Law E} (law : K.ExitLaw z r) : K.q = z := by
  have ht := K.total_of_exitLaw law (fun _ => 1)
  rw [r.const, mul_one] at ht
  simpa only [total, q, Law.mean, row, p, mul_one] using ht

end Kernel
end MathEconLib.Probability.Correction
