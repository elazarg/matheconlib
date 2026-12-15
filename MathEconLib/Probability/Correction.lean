/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.Probability.FinDist.Law

/-!
# Correction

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

private theorem mean_mono (x : Law A) {f g : A → ℝ}
    (h : ∀ a, 0 < x.mass a → f a ≤ g a) : x.mean f ≤ x.mean g := by
  apply sum_le_sum
  intro a _
  rcases (x.pos a).eq_or_lt with ha | ha
  · simp [← ha]
  · exact mul_le_mul_of_nonneg_left (h a ha) ha.le

private theorem mean_congr (x : Law A) {f g : A → ℝ}
    (h : ∀ a, 0 < x.mass a → f a = g a) : x.mean f = x.mean g :=
  le_antisymm (mean_mono x fun a ha => (h a ha).le)
    (mean_mono x fun a ha => (h a ha).ge)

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

theorem p_nonneg (a : A) : 0 ≤ K.p a := sum_nonneg fun t _ => K.pos a t

theorem q_nonneg : 0 ≤ K.q :=
  sum_nonneg fun a _ => mul_nonneg (K.x.pos a) (K.p_nonneg a)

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

/-- With positive exit probability, the unconditional excess is q(R-w),
where R is the mean of the exit labels conditional on exit. -/
theorem total_sub (u : E → ℝ) (w : ℝ) (hq : 0 < K.q) :
    K.total (fun t => u t - w) = K.q * (K.total u / K.q - w) := by
  rw [mul_sub, mul_div_cancel₀ _ hq.ne']
  simp only [total, q, Law.mean, row_sub, mul_sub, sum_sub_distrib, sum_mul, mul_assoc]

theorem exceptional (hz : ∀ a, 0 < K.x.mass a → K.row f a = 0) :
    K.total f = 0 ∧ ∀ a, 0 < K.x.mass a → K.h f a = 0 := by
  have ht : K.total f = 0 := (mean_congr K.x (g := fun _ => 0) hz).trans (K.x.const 0)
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
  rw [mean_congr K.x (g := fun a => K.total f - K.row f a) (K.balance small adm)]
  simp only [Law.mean, mul_sub, sum_sub_distrib, ← sum_mul, K.x.total, one_mul]
  exact sub_self _

theorem uniform_bound (hB : 0 ≤ B) (bound : ∀ t, |f t| ≤ B)
    (hd : 0 ≤ δ) (small : δ ≤ 1 / 2) (adm : K.Admissible f δ)
    (a : A) (ha : 0 < K.x.mass a) : |K.h f a| ≤ 4 * B * δ := by
  rcases adm with hp | hz
  · have hq : K.q ≤ δ :=
      (mean_mono K.x (g := fun _ => δ) hp).trans_eq (K.x.const δ)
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

/-- Centering the conditional excess subtracts the square of its mean. -/
theorem centered_square (f : E → ℝ) :
    K.x.mean (fun a => (K.total f - K.row f a) ^ 2) =
      K.x.mean (fun a => K.row f a ^ 2) - K.total f ^ 2 := by
  calc
    _ = ∑ a, (K.x.mass a * K.row f a ^ 2 -
        K.x.mass a * K.row f a * (2 * K.total f) + K.x.mass a * K.total f ^ 2) := by
      exact sum_congr rfl fun a _ => by ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, K.x.total]
      unfold total Law.mean
      ring

/-- The factor 2 uses the lower bound 1/2 for staying, except where
the correction vanishes. The estimate has no inverse action masses. -/
theorem second_moment (bound : ∀ t, |f t| ≤ B)
    (hd : 0 ≤ δ) (small : δ ≤ 1 / 2) (adm : K.Admissible f δ) :
    K.x.mean (fun a => (1 - K.p a) * K.h f a ^ 2) ≤ 2 * B ^ 2 * δ * K.q := by
  rcases adm with hp | hz
  · have centered : K.x.mean (fun a => (K.total f - K.row f a) ^ 2) ≤
        B ^ 2 * δ * K.q := by
      rw [K.centered_square]
      refine (sub_le_self _ (sq_nonneg _)).trans ?_
      calc
        _ ≤ K.x.mean (fun a => K.p a * (B ^ 2 * δ)) := by
          apply mean_mono
          intro a ha
          calc
            _ ≤ (K.p a * B) ^ 2 := sq_le_sq.mpr
              ((K.row_bound bound a).trans (le_abs_self _))
            _ = K.p a * B ^ 2 * K.p a := by ring
            _ ≤ K.p a * B ^ 2 * δ := mul_le_mul_of_nonneg_left (hp a ha)
              (mul_nonneg (K.p_nonneg a) (sq_nonneg _))
            _ = _ := mul_assoc _ _ _
        _ = _ := by
          unfold q Law.mean
          rw [mul_comm (B ^ 2 * δ), sum_mul]
          simp only [mul_assoc]
    calc
      _ ≤ K.x.mean (fun a => (K.total f - K.row f a) ^ 2 * 2) := by
        apply mean_mono
        intro a ha
        rw [← K.balance (show δ < 1 by linarith) (Or.inl hp) a ha]
        have hden : 1 ≤ (1 - K.p a) * 2 := by linarith [hp a ha]
        have hpos : 0 ≤ (1 - K.p a) * K.h f a ^ 2 :=
          mul_nonneg (sub_nonneg.mpr (K.subprob a)) (sq_nonneg _)
        calc
          _ ≤ (1 - K.p a) * K.h f a ^ 2 * ((1 - K.p a) * 2) :=
            le_mul_of_one_le_right hpos hden
          _ = _ := by ring
      _ = K.x.mean (fun a => (K.total f - K.row f a) ^ 2) * 2 := by
        simp only [Law.mean, sum_mul, mul_assoc]
      _ ≤ B ^ 2 * δ * K.q * 2 := mul_le_mul_of_nonneg_right centered (by norm_num)
      _ = _ := by ring
  · have heq : K.x.mean (fun a => (1 - K.p a) * K.h f a ^ 2) = 0 := by
      refine (mean_congr K.x (g := fun _ => 0) ?_).trans (K.x.const 0)
      intro a ha
      simp [(K.exceptional hz).2 a ha]
    rw [heq]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hd) K.q_nonneg

/-- Average the exact conditional incentives over the own-action law. -/
theorem mean_ic (u : E → ℝ) (w : ℝ) (small : δ < 1)
    (adm : K.Admissible (fun t => u t - w) δ) :
    K.x.mean (fun a => (1 - K.p a) * (w + K.h (fun t => u t - w) a) + K.row u a) =
      w + K.total (fun t => u t - w) :=
  (mean_congr K.x (g := fun _ => w + K.total (fun t => u t - w))
    (K.conditional_ic u w small adm)).trans (K.x.const _)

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

/-- The target in §7 for a specified conditional exit law. This statement
also covers a zero hazard, for which the conditional law is arbitrary. -/
theorem target_ic {z : ℝ} {ρ : Law E} (law : K.ExitLaw z ρ)
    (u : E → ℝ) (w : ℝ) (small : δ < 1)
    (adm : K.Admissible (fun t => u t - w) δ) (a : A) (ha : 0 < K.x.mass a) :
    (1 - K.p a) * (w + K.h (fun t => u t - w) a) + K.row u a =
      w + z * (ρ.mean u - w) := by
  rw [K.conditional_ic u w small adm a ha, K.total_of_exitLaw law]
  simp only [Law.mean, mul_sub, sum_sub_distrib, ← sum_mul, ρ.total, one_mul]

/-- Center the next excess at its unconditional mean. -/
def variance (f : E → ℝ) : ℝ :=
  K.x.mean fun a => (1 - K.p a) * (K.h f a - K.total f) ^ 2 +
    K.row (fun t => (f t - K.total f) ^ 2) a

private theorem row_sub_sq (f : E → ℝ) (z : ℝ) (a : A) :
    K.row (fun t => (f t - z) ^ 2) a =
      K.row (fun t => f t ^ 2) a - K.row f a * (2 * z) + K.p a * z ^ 2 := by
  simp only [row, p, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun t _ => by ring

/-- The subtracted square is exactly the displacement of the mean.
Centering at the original label instead would omit this term. -/
theorem variance_eq (small : δ < 1) (adm : K.Admissible f δ) :
    K.variance f = K.x.mean (fun a => (1 - K.p a) * K.h f a ^ 2) +
      K.total (fun t => f t ^ 2) - K.total f ^ 2 := by
  unfold variance
  rw [mean_congr K.x (g := fun a => (1 - K.p a) * K.h f a ^ 2 +
      K.row (fun t => f t ^ 2) a - K.total f ^ 2) ?_]
  · simp only [Law.mean, mul_sub, mul_add, sum_add_distrib, sum_sub_distrib,
      ← sum_mul, K.x.total, one_mul]
    rfl
  · intro a ha
    have e : K.row f a = K.total f - (1 - K.p a) * K.h f a := by
      rw [K.balance small adm a ha, sub_sub_cancel]
    rw [K.row_sub_sq, e]
    ring

end Kernel

section Direction
variable {I : Type} [Fintype I] {D : I → Type} [∀ i, Fintype (D i)]
  (K : ∀ i, Kernel (D i) E) (f : I → E → ℝ)

/-- First order Taylor term on stays for gradient g. -/
def linearStay (g : I → ℝ) : ℝ :=
  ∑ i, g i * (K i).x.mean (fun a => (1 - (K i).p a) * (K i).h (f i) a)

/-- Unnormalized squared Euclidean displacement on stays. -/
def energy : ℝ :=
  ∑ i, (K i).x.mean (fun a => (1 - (K i).p a) * (K i).h (f i) a ^ 2)

theorem linearStay_zero (g : I → ℝ) {δ : ℝ} (small : δ < 1)
    (adm : ∀ i, (K i).Admissible (f i) δ) : linearStay K f g = 0 := by
  apply sum_eq_zero
  intro i _
  rw [(K i).stay_mean small (adm i), mul_zero]

theorem energy_nonneg : 0 ≤ energy K f := by
  apply sum_nonneg
  intro i _
  exact sum_nonneg fun a _ => mul_nonneg ((K i).x.pos a)
    (mul_nonneg (sub_nonneg.mpr ((K i).subprob a)) (sq_nonneg _))

theorem energy_bound {q B δ : ℝ} (common : ∀ i, (K i).q = q)
    (bound : ∀ i t, |f i t| ≤ B) (hd : 0 ≤ δ) (small : δ ≤ 1 / 2)
    (adm : ∀ i, (K i).Admissible (f i) δ) :
    energy K f ≤ Fintype.card I * (2 * B ^ 2) * δ * q := by
  calc
    _ ≤ ∑ _i : I, 2 * B ^ 2 * δ * q := by
      apply sum_le_sum
      intro i _
      rw [← common i]
      exact (K i).second_moment (bound i) hd small (adm i)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, mul_assoc]

/-- The two Taylor estimates and (2) in scalar form. V is the common
potential, T the conditional exit potential, d the directional derivative,
r the squared length of the direction, b the conditional probability of a
solved exit plus the conditional squared displacement on exits. The variance
in (2) subtracts q²r when recentering at the mean label. -/
structure TaylorStep (g : I → ℝ) (V T d r b c L q Y S : ℝ) : Prop where
  atMean : V + q * d - L * q ^ 2 * r ≤ Y
  atStays : S ≤ (1 - q) * V + linearStay K f g + L * energy K f
  potential : Y + c * (q * b + energy K f - q ^ 2 * r) ≤ S + q * T

variable {K f} {g : I → ℝ} {V T d r b c L q Y S δ B : ℝ}

/-- Divide by q only after the linear term on stays has canceled. -/
theorem TaylorStep.estimate (step : TaylorStep K f g V T d r b c L q Y S)
    (hc : 0 ≤ c) (hL : 0 ≤ L) (hq : 0 < q)
    (common : ∀ i, (K i).q = q) (bound : ∀ i t, |f i t| ≤ B)
    (hd : 0 ≤ δ) (small : δ ≤ 1 / 2) (adm : ∀ i, (K i).Admissible (f i) δ) :
    d + c * b ≤ T - V + (L + c) * r * q + L * (Fintype.card I * (2 * B ^ 2)) * δ := by
  have stay := step.atStays
  rw [linearStay_zero K f g (by linarith : δ < 1) adm] at stay
  have control := mul_le_mul_of_nonneg_left (energy_bound K f common bound hd small adm) hL
  apply le_of_mul_le_mul_left _ hq
  linarith only [step.atMean, stay, step.potential, control, mul_nonneg hc (energy_nonneg K f)]

/-- Equation (4) for a family admitting the indicated scalar Taylor
estimates and potential inequality at arbitrarily small scales. The common
law of exits enters through the fixed coefficients T, d, r and b. -/
theorem directional_of_taylor (hc : 0 ≤ c) (hL : 0 ≤ L) (hr : 0 ≤ r)
    (f : I → E → ℝ) (bound : ∀ i t, |f i t| ≤ B)
    (family : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ (K : ∀ i, Kernel (D i) E) (q Y S : ℝ),
      0 < q ∧ q ≤ ε ∧ (∀ i, (K i).q = q) ∧ (∀ i, (K i).Admissible (f i) ε) ∧
        TaylorStep K f g V T d r b c L q Y S) :
    d + c * b ≤ T - V := by
  let a := (L + c) * r
  let m := L * (Fintype.card I * (2 * B ^ 2))
  have ha : 0 ≤ a := mul_nonneg (add_nonneg hL hc) hr
  have hm : 0 ≤ m := mul_nonneg hL (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (by norm_num) (sq_nonneg _)))
  by_contra! hgap
  have hpos : 0 < a + m + 1 := by linarith
  let ε := min (1 / 2 : ℝ) ((d + c * b - (T - V)) / (a + m + 1))
  have he : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr hgap) hpos)
  have he' : ε * (a + m + 1) ≤ d + c * b - (T - V) :=
    (le_div_iff₀ hpos).mp (min_le_right _ _)
  obtain ⟨J, x, y, s, hx, hxe, common, adm, step⟩ := family ε he (min_le_left _ _)
  have est : d + c * b ≤ T - V + a * x + m * ε :=
    step.estimate hc hL hx common bound he.le (min_le_left _ _) adm
  linarith only [he, he', est, mul_le_mul_of_nonneg_left hxe ha]

/-- Recenter the full squared norm at its mean under a common exit law. -/
theorem sum_variance (K : ∀ i, Kernel (D i) E) (f : I → E → ℝ)
    (ρ : Law E) (common : ∀ i, (K i).ExitLaw q ρ)
    (small : δ < 1) (adm : ∀ i, (K i).Admissible (f i) δ) :
    ∑ i, (K i).variance (f i) = energy K f +
      q * ρ.mean (fun t => ∑ i, f i t ^ 2) - q ^ 2 * ∑ i, (ρ.mean (f i)) ^ 2 := by
  have exchange : ρ.mean (fun t => ∑ i, f i t ^ 2) =
      ∑ i, ρ.mean (fun t => f i t ^ 2) := by
    simp only [Law.mean, mul_sum]
    exact sum_comm
  rw [exchange, energy, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by
    rw [(K i).variance_eq small (adm i), (K i).total_of_exitLaw (common i),
      (K i).total_of_exitLaw (common i), mul_pow]

/-- Equation (4) with finite exit law ρ and exit displacements f. The
hypotheses supply (2) and Taylor bounds at the mean and on stays. Here
P is the exit potential (zero at solved outcomes), Z the indicator of a
solved exit, g the gradient at the common label, and L a remainder bound.
No independence between coordinates of the corrected labels is assumed. -/
theorem directional (hc : 0 ≤ c) (hL : 0 ≤ L)
    (ρ : Law E) (P Z : E → ℝ) (g : I → ℝ) (f : I → E → ℝ)
    (bound : ∀ i t, |f i t| ≤ B)
    (family : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ (K : ∀ i, Kernel (D i) E) (q Y S : ℝ),
      0 < q ∧ q ≤ ε ∧ (∀ i, (K i).ExitLaw q ρ) ∧ (∀ i, (K i).Admissible (f i) ε) ∧
      V + (∑ i, g i * (K i).total (f i)) - L * (∑ i, (K i).total (f i) ^ 2) ≤ Y ∧
      S ≤ (1 - q) * V + linearStay K f g + L * energy K f ∧
      Y + c * (q * ρ.mean Z + ∑ i, (K i).variance (f i)) ≤ S + q * ρ.mean P) :
    (∑ i, g i * ρ.mean (f i)) + c * (ρ.mean Z + ρ.mean (fun t => ∑ i, f i t ^ 2)) ≤
      ρ.mean P - V := by
  refine directional_of_taylor (D := D) (g := g) (r := ∑ i, (ρ.mean (f i)) ^ 2)
    hc hL (sum_nonneg fun i _ => sq_nonneg _) f bound ?_
  intro ε he he'
  obtain ⟨J, x, y, s, hx, hxe, common, adm, hMean, hStay, hPot⟩ := family ε he he'
  refine ⟨J, x, y, s, hx, hxe, fun i => (J i).q_of_exitLaw (common i),
    adm, ⟨?_, hStay, ?_⟩⟩
  · have linear : ∑ i, g i * (J i).total (f i) = x * ∑ i, g i * ρ.mean (f i) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by
        rw [(J i).total_of_exitLaw (common i), mul_left_comm]
    have quad : ∑ i, (J i).total (f i) ^ 2 = x ^ 2 * ∑ i, (ρ.mean (f i)) ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by
        rw [(J i).total_of_exitLaw (common i), mul_pow]
    rw [linear, quad, ← mul_assoc] at hMean
    exact hMean
  · rw [sum_variance J f ρ common (show ε < 1 by linarith) adm] at hPot
    linarith only [hPot]

end Direction

end MathEconLib.Probability.Correction
