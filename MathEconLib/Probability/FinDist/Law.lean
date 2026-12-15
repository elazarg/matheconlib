/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.Abel
public import MathEconLib.ForMathlib.Analysis.QuadraticBounds
public import MathEconLib.Probability.FinDist.Simplex
public import MathEconLib.Probability.FinDist.Expect

/-!
# Real expectations and independent products of finite distributions

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

noncomputable section
namespace MathEconLib.Probability
open Finset

/-- A probability law on a finite sample space. -/
abbrev Law (T : Type) [Fintype T] := FinDist T

variable {T : Type} [Fintype T]

/-- Probability mass function viewed as a real function. -/
def Law.mass (p : Law T) := p.val

@[simp] theorem Law.mass_mk (f : T → ℝ) (h) :
    ∀ t, Law.mass (T := T) ⟨f, h⟩ t = f t := fun _ => rfl

theorem Law.pos (p : Law T) (t : T) : 0 ≤ p.mass t := p.nonneg t
theorem Law.total (p : Law T) : ∑ t, p.mass t = 1 := p.sum_one

/-- Expectation of a real-valued function under a finite distribution. -/
def Law.mean (p : Law T) (f : T → ℝ) : ℝ := ∑ t, p.mass t * f t

theorem Law.mean_eq_expect (p : Law T) (f : T → ℝ) : p.mean f = p.expect f := rfl

theorem Law.bound (p : Law T) {f : T → ℝ} {B : ℝ} (h : ∀ t, |f t| ≤ B) :
    |p.mean f| ≤ B := by
  simpa only [mean_eq_expect, FinDist.expect_const, sub_zero] using
    p.abs_expect_sub_le_of_forall f (fun _ ↦ 0) (C := B) (fun t ↦ by simpa using h t)

theorem Law.const (p : Law T) (c : ℝ) : p.mean (fun _ => c) = c := p.expect_const c

namespace Law
variable {T : Type} [Fintype T] (p : Law T)
theorem mono_support {f g : T → ℝ} (h : ∀ t, 0 < p.mass t → f t ≤ g t) :
    p.mean f ≤ p.mean g := by
  apply sum_le_sum
  intro t _
  rcases (p.pos t).eq_or_lt with hn | hp
  · simp [← hn]
  exact mul_le_mul_of_nonneg_left (h t hp) hp.le

theorem mono {f g : T → ℝ} (h : ∀ t, f t ≤ g t) : p.mean f ≤ p.mean g :=
  p.mono_support fun t _ => h t

theorem nonneg {f : T → ℝ} (h : ∀ t, 0 ≤ f t) : 0 ≤ p.mean f :=
  (p.const 0).symm.le.trans (p.mono h)

theorem congr_support {f g : T → ℝ} (h : ∀ t, 0 < p.mass t → f t = g t) :
    p.mean f = p.mean g :=
  le_antisymm (p.mono_support fun t ht => (h t ht).le)
    (p.mono_support fun t ht => (h t ht).ge)

theorem add (f g : T → ℝ) :
    p.mean (fun t => f t + g t) = p.mean f + p.mean g := p.expect_add f g

theorem sub (f g : T → ℝ) :
    p.mean (fun t => f t - g t) = p.mean f - p.mean g := p.expect_sub f g

theorem smul (c : ℝ) (f : T → ℝ) :
    p.mean (fun t => c * f t) = c * p.mean f := p.expect_smul c f

theorem sum {J : Type} (s : Finset J) (f : J → T → ℝ) :
    (∑ j ∈ s, p.mean (f j)) = p.mean fun t => ∑ j ∈ s, f j t := by
  simp only [mean, mul_sum]
  exact sum_comm

theorem div (f : T → ℝ) (c : ℝ) :
    p.mean (fun t => f t / c) = p.mean f / c := by
  simp only [mean, div_eq_mul_inv, ← mul_assoc, sum_mul]

theorem avg_mean (f : ℕ → T → ℝ) (n : ℕ) :
    avg (fun k => p.mean (f k)) n = p.mean fun t => avg (fun k => f k t) n := by
  simp only [avg, p.sum _ f, div]
end Law

namespace Law
variable {T : Type} [Fintype T]

theorem some_mass (p : Law T) : ∃ t, 0 < p.mass t := p.exists_pmf_pos

theorem at_ceiling (p : Law T) {f : T → ℝ} {a : ℝ} (h : a ≤ p.mean f)
    (hu : ∀ t, 0 < p.mass t → f t ≤ a) (t : T) (ht : 0 < p.mass t) : f t = a := by
  have hp (s : T) (_ : s ∈ univ) : 0 ≤ p.mass s * (a - f s) := by
    rcases (p.pos s).eq_or_lt with he | hs
    · simp [← he]
    exact mul_nonneg hs.le (sub_nonneg.mpr (hu s hs))
  have hs : p.mean (fun s => a - f s) ≤ 0 := by
    rw [sub, const]
    exact sub_nonpos.mpr h
  have hx := (single_le_sum hp (mem_univ t)).trans hs
  exact le_antisymm (hu t ht) (sub_nonpos.mp (nonpos_of_mul_nonpos_right hx ht))

theorem below (p : Law T) {f : T → ℝ} {a : ℝ} (hu : ∀ t, 0 < p.mass t → f t < a) :
    p.mean f < a := by
  by_contra! h
  obtain ⟨t, ht⟩ := p.some_mass
  exact (hu t ht).ne (p.at_ceiling h (fun u ho => (hu u ho).le) t ht)

end Law

namespace Law
variable {T : Type} [Fintype T]

open Classical in
/-- Point indicator with its mean subtracted. -/
def centered (p : Law T) (v t : T) : ℝ := (if t = v then 1 else 0) - p.mass v

open Classical in
theorem centered_mean (p : Law T) (v : T) : p.mean (p.centered v) = 0 := by
  unfold centered
  rw [sub, const]
  simp [mean]

theorem mass_one_unique (p : Law T) {t v : T} (ht : p.mass t = 1) (hv : 0 < p.mass v) :
    v = t := by
  classical
  have he := p.at_ceiling (f := fun z => if z = t then 1 else 0) (a := 1)
    (by simp [mean, ht]) (fun z _ => by split <;> norm_num) v hv
  split at he
  · assumption
  · norm_num at he

end Law
open Classical in
/-- Distribution concentrated at a single point. -/
def pointMass (d : T) : Law T where
  val a := if a = d then 1 else 0
  property := by simpa only [eq_comm] using! (FinDist.pure d).property

theorem pointMass_mean (d : T) (f : T → ℝ) : (pointMass d).mean f = f d := by
  classical
  simp [Law.mean, pointMass]

theorem continuous_mass (a : T) : Continuous (fun p : Law T => p.mass a) :=
  (continuous_apply a).comp (show Continuous (Law.mass (T := T)) from continuous_induced_dom)

theorem mass_le_one (p : Law T) (a : T) : p.mass a ≤ 1 :=
  (single_le_sum (f := p.mass) (fun b _ => p.pos b) (mem_univ a)).trans_eq p.total

theorem mass_injective : Function.Injective (Law.mass (T := T)) := Subtype.val_injective

theorem mean_dist {T : Type} [Fintype T] (p : Law T) {f g : T → ℝ} {M : ℝ}
    (h : ∀ t, |f t - g t| ≤ M) : |p.mean f - p.mean g| ≤ M :=
  p.abs_expect_sub_le_of_forall f g h

theorem law_one {T : Type} [Fintype T] {p : Law T} {d : T} (h : p.mass d = 1) :
    p = pointMass d := by
  apply mass_injective
  funext z
  by_cases e : z = d
  · subst z
    simp [pointMass,Law.mass_mk, h]
  have hz : p.mass z = 0 :=
    le_antisymm (le_of_not_gt fun hp => e (p.mass_one_unique h hp)) (p.pos _)
  simp [pointMass,Law.mass_mk, e, hz]

theorem mean_abs_le {T : Type} [Fintype T] (p : Law T) {g h : T → ℝ}
    (cmp : ∀ t, |g t| ≤ h t) : |p.mean g| ≤ p.mean h := by
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => by
    rw [abs_mul,abs_of_nonneg (p.pos t)]
    exact mul_le_mul_of_nonneg_left (cmp t) (p.pos t))

theorem tilt_marginal {T : Type} [Fintype T]
    (x y : Law T) (α : T → ℝ) {L V : ℝ} (hl : 0 < L)
    (low : ∀ t, L ≤ α t) (var : x.mean (fun t => |α t - 1|) ≤ V)
    (eq : ∀ t, y.mass t * x.mean α = x.mass t * α t)
    (f : T → ℝ) (B : ℝ) (hb : 0 ≤ B) (hf : ∀ t, |f t| ≤ B) :
    |y.mean f - x.mean f| ≤ 2 * B * V / L := by
  have pos : L ≤ x.mean α := (x.const L).symm.le.trans (x.mono low)
  have change : (y.mean f - x.mean f) * x.mean α =
      x.mean (fun t => (α t - 1) * (f t - x.mean f)) := by
    have id : y.mean f * x.mean α = x.mean (fun t => α t * f t) := by
      rw [Law.mean,sum_mul]
      exact sum_congr rfl fun t _ => by rw [mul_right_comm,eq,mul_assoc]
    have point (t : T) : (α t - 1) * (f t - x.mean f) =
        α t * f t - x.mean f * α t - f t + x.mean f := by ring
    simp only [point,Law.add,Law.sub,Law.const,Law.smul]
    rw [sub_mul,id]
    ring
  have bound (t : T) :
      |(α t - 1) * (f t - x.mean f)| ≤ 2 * B * |α t - 1| := by
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
      (by linarith only [hf t,x.bound hf])) (abs_nonneg _)
  have h := mean_abs_le x bound
  rw [← change,abs_mul,abs_of_pos (hl.trans_le pos),Law.smul] at h
  exact (le_div_iff₀ hl).mpr ((mul_le_mul_of_nonneg_left pos (abs_nonneg _)).trans
    (h.trans (mul_le_mul_of_nonneg_left var (by positivity))))

variable {P : Type} [TopologicalSpace P]
theorem cont_mean {Z : Type} [Fintype Z] {p : P → Law Z} {f : P → Z → ℝ}
    (hp : Continuous p) (hf : ∀ t, Continuous fun v => f v t) :
    Continuous (fun v => (p v).mean (f v)) :=
  continuous_finsetSum _ fun t _ => ((continuous_mass t).comp hp).mul (hf t)

variable {S : Type} [Fintype S] {I : Type}

theorem continuous_pair_mean (f : P → S → ℝ) (h : ∀ s, Continuous (fun x => f x s)) :
    Continuous (fun p : P × Law S => p.2.mean (f p.1)) :=
  cont_mean continuous_snd (fun t ↦ (h t).comp continuous_fst)

theorem mean_linear (p : Law S) (L : Finset I) (μ : I → ℝ) (d : I → S → ℝ) :
    p.mean (fun t => ∑ i ∈ L, μ i * d i t) = ∑ i ∈ L, μ i * p.mean (d i) := by
  simp only [Law.mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun t _ => mul_left_comm _ _ _

variable [Fintype I]

theorem tilt_mean {T : Type} [Fintype T] (p : Law T) (u : I → ℝ) (f : T → I → ℝ) :
    tilt u (fun i => p.mean (fun t => f t i)) = p.mean (fun t => tilt u (f t)) := by
  simp only [tilt, ← Law.smul, Law.sum]

theorem independent_product [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)]
    (x : ∀ i, Law (A i)) (f : ∀ i, A i → ℝ) :
    Law.mean (FinDist.productD x) (fun a => ∏ i, f i (a i)) = ∏ i, (x i).mean (f i) := by
  change (∑ a : ∀ i, A i, (∏ i, (x i).mass (a i)) * ∏ i, f i (a i)) = _
  simp only [← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => (x i).mass a * f i a)).symm

section
open Topology
variable [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)]

open Classical in
theorem productD_update_mass (i : I) (y : ∀ i, Law (A i)) (d : A i) (a : ∀ i, A i) :
    Law.mass (FinDist.productD (Function.update y i (pointMass d))) a =
      (if a i = d then 1 else 0) * ∏ j ∈ univ.erase i, (y j).mass (a j) := by
  change (∏ j, (Function.update y i (pointMass d) j).mass (a j)) = _
  rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
  apply congrArg ((pointMass d).mass (a i) * ·)
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

/-- When two product laws agree away from one coordinate, the expectation
under the second is a mixture of one-coordinate replacements in the first. -/
theorem mean_productD_replace (i : I) {x y : ∀ i, Law (A i)}
    (h : ∀ j, j ≠ i → y j = x j) (f : (∀ i, A i) → ℝ) :
    Law.mean (FinDist.productD y) f =
      (y i).mean fun d => Law.mean (FinDist.productD (Function.update x i (pointMass d))) f := by
  classical
  unfold Law.mean
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun d a =>
    (y i).mass d * (Law.mass (FinDist.productD (Function.update x i (pointMass d))) a * f a))]
  refine sum_congr rfl fun a _ => ?_
  have eq : Law.mass (FinDist.productD y) a =
      (y i).mass (a i) * ∏ j ∈ univ.erase i, (x j).mass (a j) := by
    change (∏ j, (y j).mass (a j)) = _
    rw [← mul_prod_erase _ _ (mem_univ i)]
    exact congrArg ((y i).mass (a i) * ·) (prod_congr rfl fun j hj => by
      rw [h j (mem_erase.mp hj).1])
  simp [eq, productD_update_mass, ite_mul, mul_ite, mul_assoc]

/-- A uniform bound on changes of marginal expectations adds over the coordinates. -/
theorem tilt_product (x y : ∀ i, Law (A i)) {V B : ℝ}
    (h : ∀ i, ∀ f : A i → ℝ, (∀ a, |f a| ≤ B) → |(y i).mean f - (x i).mean f| ≤ V)
    (f : (∀ i, A i) → ℝ) (hf : ∀ a, |f a| ≤ B) :
    |Law.mean (FinDist.productD y) f - Law.mean (FinDist.productD x) f| ≤ Fintype.card I * V := by
  let z (H : Finset I) : ∀ i, Law (A i) := fun i => if i ∈ H then y i else x i
  have bound (H : Finset I) :
      |Law.mean (FinDist.productD (z H)) f - Law.mean (FinDist.productD x) f| ≤ H.card * V := by
    induction H using Finset.induction_on with
    | empty =>
      have hz : z ∅ = x := by funext i; simp [z]
      simp [hz]
    | @insert j H hj ih =>
      have he (k : I) (hk : k ≠ j) : z (insert j H) k = z H k := by simp [z,hk]
      have hstep : |Law.mean (FinDist.productD (z (insert j H))) f -
          Law.mean (FinDist.productD (z H)) f| ≤ V := by
        rw [mean_productD_replace j he, mean_productD_replace j (x := z H) (y := z H)
          (fun _ _ => rfl)]
        rw [show z (insert j H) j = y j by simp [z],show z H j = x j by simp [z,hj]]
        exact h j _ (fun d => Law.bound _ hf)
      rw [card_insert_of_notMem hj,Nat.cast_succ,add_mul,one_mul,add_comm]
      exact (abs_sub_le _ _ _).trans (add_le_add hstep ih)
  have hz : z univ = y := by funext i; simp [z]
  simpa only [hz,card_univ] using bound univ

/-- Fix the listed coordinates and sample the rest independently. -/
def pin (x : ∀ i, Law (A i)) (a : ∀ i, A i) (J : Finset I) : ∀ i, Law (A i) :=
  fun i => if i ∈ J then pointMass (a i) else x i

theorem productD_pos {x : ∀ i, Law (A i)} {a : ∀ i, A i}
    (ha : 0 < Law.mass (FinDist.productD x) a) (i : I) : 0 < (x i).mass (a i) :=
  ((x i).pos _).lt_of_ne fun h => ha.ne' (prod_eq_zero (mem_univ i) h.symm)

theorem pin_agree {x : ∀ i, Law (A i)} {a b : ∀ i, A i} {J : Finset I}
    (hb : 0 < Law.mass (FinDist.productD (pin x a J)) b) :
    ∀ i ∈ J, b i = a i := by
  intro i hi
  by_contra hn
  have h := productD_pos hb i
  simp [pin,hi,pointMass,hn] at h

omit [Fintype I] in
theorem pin_congr {a b : ∀ i, A i} {J K : Finset I} (h : ∀ i ∈ J, b i = a i)
    (x : ∀ i, Law (A i)) (hk : K ⊆ J) : pin x b K = pin x a K := by
  funext i
  by_cases hi : i ∈ K
  · simp [pin,hi,h _ (hk hi)]
  simp [pin,hi]

/-- Sampling a second time outside any chosen set leaves the product law unchanged. -/
theorem mean_resample (x : ∀ i, Law (A i)) (J : Finset I) (f : (∀ i, A i) → ℝ) :
    Law.mean (FinDist.productD x) f = Law.mean (FinDist.productD x)
      (fun a => Law.mean (FinDist.productD (pin x a J)) f) := by
  classical
  have eq (b : ∀ i, A i) : Law.mean (FinDist.productD x)
      (fun a => Law.mass (FinDist.productD (pin x a J)) b) = Law.mass (FinDist.productD x) b := by
    let g (i : I) (d : A i) := (if i ∈ J then pointMass d else x i).mass (b i)
    refine (independent_product x g).trans (prod_congr rfl ?_)
    intro i _
    by_cases hi : i ∈ J
    · simp [g,hi,Law.mean,pointMass,eq_comm]
      rfl
    simp only [g,hi,↓reduceIte]
    exact (x i).const _
  simp only [Law.mean, mul_sum]
  rw [sum_comm (f := fun a b => Law.mass (FinDist.productD x) a *
    (Law.mass (FinDist.productD (pin x a J)) b * f b))]
  refine sum_congr rfl fun b _ => ?_
  simpa only [Law.mean,sum_mul,mul_assoc] using congrArg (· * f b) (eq b).symm

/-- Continuity of an expectation when both the marginals and the integrand vary. -/
theorem cont_product_mean {x : P → ∀ i, Law (A i)} (hx : Continuous x)
    {f : P → (∀ i, A i) → ℝ} (hf : Continuous f) :
    Continuous (fun t => Law.mean (FinDist.productD (x t)) (f t)) := by
  refine continuous_finsetSum _ fun a _ => Continuous.mul ?_ ((continuous_apply a).comp hf)
  exact continuous_finsetProd _ fun i _ =>
    (continuous_mass (a i)).comp ((continuous_apply i).comp hx)

/-- Continuous descent along a finite list of one-coordinate replacements.
If the sweep does not strictly decrease the expectation, it fixes the input
and none of the proposed replacements would decrease the expectation there. -/
theorem exists_product_descent {x : P → ∀ i, Law (A i)} (hx : Continuous x)
    {f : P → (∀ i, A i) → ℝ} (hf : Continuous f)
    (k : I) (H : Finset (Σ i, A i)) (hk : ∀ a ∈ H, a.1 ≠ k) :
    ∃ y : P → ∀ i, Law (A i), Continuous y ∧ (∀ t, y t k = x t k) ∧ ∀ t,
      Law.mean (FinDist.productD (y t)) (f t) < Law.mean (FinDist.productD (x t)) (f t) ∨
        y t = x t ∧ ∀ a ∈ H, Law.mean (FinDist.productD (x t)) (f t) ≤
          Law.mean (FinDist.productD (Function.update (x t) a.1 (pointMass a.2))) (f t) := by
  classical
  induction H using Finset.induction_on with
  | empty => exact ⟨x, hx, fun _ => rfl, fun _ => Or.inr ⟨rfl, by simp⟩⟩
  | @insert a H _ ih =>
    obtain ⟨y, hy, fixed, step⟩ := ih fun v hv => hk v (mem_insert_of_mem hv)
    let u t := Law.mean (FinDist.productD (y t)) (f t)
    let v t := Law.mean (FinDist.productD (Function.update (y t) a.1 (pointMass a.2))) (f t)
    let q (t : P) := min 1 (max 0 (u t - v t))
    have cq : Continuous q := continuous_const.min (continuous_const.max
      ((cont_product_mean hy hf).sub (cont_product_mean (hy.update a.1 continuous_const) hf)))
    let r (t : P) : unitInterval :=
      ⟨q t, le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
    let mix t := FinDist.mixture (r t) (pointMass a.2) (y t a.1)
    have cm : Continuous mix := by
      have ind : IsInducing (Law.mass (T := A a.1)) := ⟨rfl⟩
      exact ind.continuous_iff.mpr (continuous_pi fun d =>
        (cq.mul continuous_const).add ((continuous_const.sub cq).mul
          ((continuous_mass d).comp ((continuous_apply a.1).comp hy))))
    let z t := Function.update (y t) a.1 (mix t)
    refine ⟨z, hy.update a.1 cm, fun t => (Function.update_of_ne
      (hk a (mem_insert_self _ _)).symm _ _).trans (fixed t), fun t => ?_⟩
    by_cases h : v t < u t
    · have dec : Law.mean (FinDist.productD (z t)) (f t) < u t := by
        have eq : Law.mean (FinDist.productD (z t)) (f t) =
            q t * v t + (1 - q t) * u t := by
          rw [mean_productD_replace a.1 (x := y t) (fun _ hj => Function.update_of_ne hj _ _)]
          unfold u
          rw [mean_productD_replace a.1 (x := y t) (y := y t) (fun _ _ => rfl)]
          simp only [z, Function.update_self, mix, Law.mean_eq_expect, FinDist.expect_mixture,
            smul_eq_mul]
          rw [← Law.mean_eq_expect, pointMass_mean]
          rfl
        have pos : 0 < q t := lt_min one_pos (lt_max_of_lt_right (sub_pos.mpr h))
        linarith only [eq, mul_lt_mul_of_pos_left h pos]
      left
      rcases step t with h' | ⟨e,_⟩
      · exact dec.trans h'
      simpa only [u, e] using dec
    have zero : q t = 0 := by simp [q, max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]
    have same : mix t = y t a.1 := by
      apply mass_injective
      funext d
      simp [mix, r, FinDist.mixture, Law.mass, FinDist.pmf, zero]
      rfl
    have eq : z t = y t := by simp only [z, same, Function.update_eq_self]
    rw [eq]
    rcases step t with lt | ⟨e, ok⟩
    · exact Or.inl lt
    refine Or.inr ⟨e, fun b hb => ?_⟩
    rcases mem_insert.mp hb with rfl | hb
    · simpa only [v, u, e] using le_of_not_gt h
    exact ok b hb

end

section
open Filter Topology

/-- Add weight `1 / (n + 1)` at the specified point. -/
def blend (p : Law T) (a : T) (n : ℕ) : Law T where
  val t := ((n : ℝ) / (n + 1)) * p.mass t + (1 / (n+1 : ℝ)) * (pointMass a).mass t
  property := ⟨fun t => add_nonneg (mul_nonneg (by positivity) (p.pos t))
    (mul_nonneg (by positivity) ((pointMass a).pos t)), by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, p.total, Law.total]
    field_simp⟩

theorem blend_pos (p : Law T) (a : T) (n : ℕ) : 0 < (blend p a n).mass a := by
  simp only [blend,pointMass,Law.mass_mk, ↓reduceIte,mul_one]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (p.pos a)) (by positivity)

theorem blend_support (p : Law T) (a z : T) (n : ℕ) (h : 0 < (blend p a n).mass z) :
    0 < p.mass z ∨ z = a := by
  by_contra! h'
  have eq := le_antisymm h'.1 (p.pos _)
  simp [blend,pointMass,Law.mass_mk,h'.2,eq] at h

theorem blend_limit (p : Law T) (a : T) : Tendsto (blend p a) atTop (𝓝 p) := by
  have ind : IsInducing (Law.mass (T := T)) := ⟨rfl⟩
  apply ind.tendsto_nhds_iff.mpr
  refine tendsto_pi_nhds.mpr fun t => ?_
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hn : Tendsto (fun n : ℕ => (n : ℝ)/(n + 1)) atTop (𝓝 1) := by
    have hu := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [sub_zero] at hu
    exact hu.congr' (Eventually.of_forall fun n => by dsimp; field_simp; ring)
  simpa only [one_mul,zero_mul,add_zero,Function.comp_apply,blend,Law.mass] using
    (hn.mul_const (p.mass t)).add (h.mul_const ((pointMass a).mass t))

end

section
variable {D : Type} [Fintype D]

/-- Embed the distribution by adding unused labels of zero mass. -/
def extendLabels (p : Law (S × D)) : Law (S × (D ⊕ S)) where
  val q := match q.2 with
    | .inl d => p.mass (q.1,d)
    | .inr _ => 0
  property := ⟨by
    rintro ⟨s,d|t⟩
    · exact p.pos (s,d)
    exact le_rfl, by
    rw [Fintype.sum_prod_type, ← p.total, Fintype.sum_prod_type]
    simp [Fintype.sum_sum_type]⟩

theorem extendLabels_mean (p : Law (S × D)) (f : S × (D ⊕ S) → ℝ) :
    (extendLabels p).mean f = p.mean (fun q => f (q.1,.inl q.2)) := by
  simp only [Law.mean, Law.mass, extendLabels, Fintype.sum_prod_type, Fintype.sum_sum_type,
    zero_mul, sum_const_zero, add_zero]

end

end MathEconLib.Probability
