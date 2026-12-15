/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.Arc
public import MathEconLib.GameTheory.Stochastic.Promises

/-!
# Discounted Uniform

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Discounted

/-! Weighted exits §1, uniform punishment and response. The same proof
works for either sign of the player's rewards. The running balance depends
only on the public sequence of states and joint actions. The proof uses
finite-horizon induction, with a potential that also pays for every
correction at the lower barrier. -/
section
open Filter Finset Schedule
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {i : I} {ε : ℝ} {m : S → ℝ}

/-- Tuning a small-step sequence to a given tolerance and reward bound. -/
structure Control (G : Game A) (i : I) (ε : ℝ) (m : S → ℝ) where
  /-- Scale converting reward increments to changes of balance. -/
  L : ℝ
  /-- Budget for accumulated step sizes. -/
  ρ : ℝ
  /-- Schedule of discount parameters indexed by the balance. -/
  D : Schedule ρ
  width : L = 2 * G.B + ε
  epos : 0 < ε
  tiny : 2 * ρ * (L + 1) ≤ ε
  near : ∀ k s, |value G i (D.γ k) s - m s| ≤ ε
  slow : ∀ k s, |value G i (D.γ (k + 1)) s - value G i (D.γ k) s| ≤ ρ * D.γ k

theorem Slow.control (h : Slow G i m) (he : 0 < ε) : Nonempty (Control G i ε m) := by
  let L := 2 * G.B + ε
  have hb := G.nonneg
  have hL : 0 < L := by unfold L; positivity
  let ρ := min (1/2 : ℝ) (min ε (ε / (2 * (L + 1))))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have small : ρ ≤ 1 / 2 := min_le_left _ _
  have near : ρ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have tiny : ρ ≤ ε / (2 * (L + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨γ, pos, sums, clos, step, slow⟩ := h ρ hρ
  let D : Schedule ρ := ⟨γ, pos, sums, step, small, hρ.le⟩
  exact ⟨⟨L, ρ, D, rfl, he, by linarith only [(le_div_iff₀ (by positivity)).mp tiny],
    fun k s => (clos k s).trans near, slow⟩⟩

namespace Control
variable (C : Control G i ε m) {z u : ℝ}

theorem Lpos : 0 < C.L := by
  rw [C.width]
  linarith only [G.nonneg, C.epos]

theorem F_bound (u : ℝ) : C.L * C.D.F u ≤ ε := by
  have h := mul_le_mul_of_nonneg_left (C.D.F_bound u) C.Lpos.le
  linarith only [h, C.tiny, C.D.nonneg, mul_nonneg C.Lpos.le C.D.nonneg]

/-- Discounted value at the current balance. -/
def w (u : ℝ) := value G i (C.D.γ ⌊u⌋₊)

/-- Potential combining scaled value and accumulated step sizes. -/
def P (z u : ℝ) (s : S) := z * C.w u s + C.L * C.D.F u

/-- Contribution of the current outcome to the balance. -/
def incr (z u : ℝ) (s : S) (a : Joint A s) :=
  z * G.reward s a i - z * C.w u s + ε

/-- Balance after the current stage. -/
def next (z u : ℝ) (s : S) (a : Joint A s) := advance C.L u (C.incr z u s a)

/-- Refund due to the lower barrier on the balance. -/
def back (z u : ℝ) (s : S) (a : Joint A s) := refund C.L u (C.incr z u s a)

theorem signed_bound (hz : |z| = 1) (u : ℝ) (s : S) :
    |z * C.w u s| ≤ G.B := by
  rw [abs_mul, hz, one_mul]
  exact value_bound G i (C.D.pos _) _

theorem P_upper (hz : |z| = 1) (u : ℝ) (s : S) :
    C.P z u s ≤ G.B + ε :=
  add_le_add (le_of_abs_le (C.signed_bound hz u s)) (C.F_bound u)

theorem P_zero (hz : |z| = 1) (s : S) : z * m s - ε ≤ C.P z 0 s := by
  have h : |z * C.w 0 s - z * m s| ≤ ε := by
    rw [← mul_sub, abs_mul, hz, one_mul]
    exact C.near _ _
  rw [P, F_zero, mul_zero, add_zero]
  linarith only [(abs_le.mp h).1]

theorem incr_bound (hz : |z| = 1) (u : ℝ) (s : S) (a : Joint A s) :
    |C.incr z u s a| ≤ C.L := by
  have hr : |z * G.reward s a i| ≤ G.B := by rw [abs_mul, hz, one_mul]; exact G.bounded _ _ _
  rw [C.width]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_of_pos C.epos).le)
  exact (abs_sub _ _).trans ((add_le_add hr (C.signed_bound hz u s)).trans_eq (two_mul _).symm)

/-- When the running balance changes, the combined error in the value
and in the primitive of the discount is covered by the tolerance bonus. -/
theorem pointwise (hz : |z| = 1) (hu : 0 ≤ u) (s : S) (a : Joint A s) (t : S) :
    z * (C.D.γ ⌊u⌋₊ * G.reward s a i + C.w u t) -
      z * ((1 + C.D.γ ⌊u⌋₊) * C.w u s) + C.P z u s +
        C.D.γ 0 * C.back z u s a ≤ C.P z (C.next z u s a) t := by
  let v := C.next z u s a
  have hv : 0 ≤ v := advance_nonneg _ _ _
  have hx := C.incr_bound hz u s a
  have hc : |v - u| ≤ 1 := advance_close C.Lpos hu hx
  have slow : |z * C.w v t - z * C.w u t| ≤ 2 * C.ρ * C.D.γ ⌊u⌋₊ := by
    rw [← mul_sub, abs_mul, hz, one_mul]
    exact C.D.close (f := fun k => value G i (C.D.γ k) t) (fun k => C.slow k t) hu hv hc
  have hF := mul_le_mul_of_nonneg_left (C.D.F_step hu hv hc) C.Lpos.le
  have tiny := mul_le_mul_of_nonneg_right C.tiny (C.D.pos ⌊u⌋₊).le
  have split : C.D.γ ⌊u⌋₊ * (C.L * (v - u)) =
      C.D.γ ⌊u⌋₊ * (z * G.reward s a i - z * C.w u s + ε) + C.D.γ 0 * C.back z u s a :=
    C.D.split_step C.Lpos hu hx
  change _ ≤ C.P z v t
  unfold P
  linarith only [hF, tiny, split, (abs_le.mp slow).1]

/-- At the current balance, use the appropriate Bellman selector. -/
def Good (z u : ℝ) (s : S) (p : Law (Joint A s)) : Prop :=
  z * ((1 + C.D.γ ⌊u⌋₊) * C.w u s) ≤
    z * p.mean (payoff G i (C.D.γ ⌊u⌋₊) (C.w u) s)

theorem drift (hz : |z| = 1) (hu : 0 ≤ u) (s : S) (p : Law (Joint A s))
    (h : C.Good z u s p) :
    C.P z u s + C.D.γ 0 * p.mean (C.back z u s) ≤
      p.mean fun a => (G.move s a).mean (C.P z (C.next z u s a)) := by
  have local_step (a : Joint A s) :
      z * payoff G i (C.D.γ ⌊u⌋₊) (C.w u) s a -
        z * ((1 + C.D.γ ⌊u⌋₊) * C.w u s) + C.P z u s +
          C.D.γ 0 * C.back z u s a ≤ (G.move s a).mean (C.P z (C.next z u s a)) := by
    have aux := (G.move s a).mono (C.pointwise hz hu s a)
    simpa only [Law.add, Law.sub, Law.smul, Law.const, payoff] using aux
  have aux := p.mono local_step
  simp only [Law.add, Law.sub, Law.smul, Law.const] at aux
  unfold Good at h
  linarith only [aux, h]

/-- The factor 1 in the coefficient of P finances the refund, while
the term proportional to n carries the expected average forward. -/
def lower (z : ℝ) (n : ℕ) (u : ℝ) (s : S) :=
  (1 + C.D.γ 0 * n) * C.P z u s -
    C.D.γ 0 * (C.L * u + n * (2 * ε)) - (G.B + ε)

theorem lower_zero (hz : |z| = 1) (hu : 0 ≤ u) (s : S) :
    C.lower z 0 u s ≤ 0 := by
  simp only [lower, Nat.cast_zero, mul_zero, add_zero, one_mul, zero_mul]
  linarith only [C.P_upper hz u s, mul_nonneg (C.D.pos 0).le (mul_nonneg C.Lpos.le hu)]

theorem lower_step (hz : |z| = 1) (hu : 0 ≤ u) (s : S) (p : Law (Joint A s))
    (h : C.Good z u s p) (n : ℕ) :
    C.lower z (n + 1) u s ≤
      C.D.γ 0 * z * p.mean (fun a => G.reward s a i) +
        p.mean fun a => (G.move s a).mean (C.lower z n (C.next z u s a)) := by
  have drift := C.drift hz hu s p h
  have hback : 0 ≤ p.mean (C.back z u s) :=
    p.nonneg (fun a => refund_nonneg C.Lpos _ _)
  have mono : C.P z u s ≤ p.mean fun a => (G.move s a).mean (C.P z (C.next z u s a)) :=
    (le_add_of_nonneg_right (mul_nonneg (C.D.pos 0).le hback)).trans drift
  have hmono := mul_le_mul_of_nonneg_left mono
    (mul_nonneg (C.D.pos 0).le (Nat.cast_nonneg n : (0 : ℝ) ≤ n))
  have refund_eq : p.mean (C.back z u s) = C.L * (p.mean (C.next z u s) - u) -
      (z * p.mean (fun a => G.reward s a i) - z * C.w u s + ε) := by
    change p.mean (fun a => C.L * (C.next z u s a - u) -
      (z * G.reward s a i - z * C.w u s + ε)) = _
    simp only [Law.sub, Law.add, Law.smul, Law.const]
  rw [refund_eq] at drift
  have extra := mul_le_mul_of_nonneg_left (C.F_bound u) (C.D.pos 0).le
  change _ ≤ _ + p.mean (fun a => (G.move s a).mean fun t =>
    (1 + C.D.γ 0 * n) * C.P z (C.next z u s a) t -
      C.D.γ 0 * (C.L * C.next z u s a + n * (2 * ε)) - (G.B + ε))
  simp only [lower, Nat.cast_succ, Law.sub, Law.smul, Law.add, Law.const]
  have eq : C.P z u s = z * C.w u s + C.L * C.D.F u := rfl
  rw [eq] at drift hmono ⊢
  linarith only [drift, hmono, extra]

/-- The history records the most recently completed stage first. -/
def balance (z : ℝ) : History A → ℝ
  | [] => 0
  | ⟨s,a⟩ :: h => C.next z (balance z h) s a

theorem balance_nonneg (z : ℝ) (h : History A) : 0 ≤ C.balance z h := by
  cases h with
  | nil => exact le_rfl
  | cons a h => exact advance_nonneg _ _ _

/-- The prescribed public plan satisfies the local bound at every history. -/
def Follows (z : ℝ) (σ : Profile A) : Prop :=
  ∀ h s, C.Good z (C.balance z h) s (productLaw σ h s)

/-- Finite-horizon estimate for every history, without any restriction
on later play beyond the conditional Bellman inequalities. -/
theorem sum_bound (hz : |z| = 1) {σ : Profile A} (hσ : C.Follows z σ)
    (n : ℕ) (h : History A) (s : S) :
    C.lower z n (C.balance z h) s ≤
      C.D.γ 0 * z * ∑ k ∈ range n, G.stage σ i k h s := by
  induction n generalizing h s with
  | zero =>
    rw [sum_range_zero, mul_zero]
    exact C.lower_zero hz (C.balance_nonneg z h) s
  | succ n ih =>
    refine (C.lower_step hz (C.balance_nonneg z h) s _ (hσ h s) n).trans ?_
    rw [sum_range_succ', add_comm (∑ _k ∈ range n, _), mul_add, Game.stage]
    apply add_le_add le_rfl
    simp only [Game.stage, Law.sum, ← Law.smul]
    exact Law.mono _ fun a => Law.mono _ fun t => ih (⟨s,a⟩ :: h) t

/-- The cutoff is independent of the initial state, history-dependent
opponents, and unilateral deviations. -/
theorem averages (hz : |z| = 1) :
    ∀ᶠ n : ℕ in atTop, ∀ σ : Profile A, C.Follows z σ →
      ∀ s, z * m s - 4 * ε ≤ z * avg (G.stream s σ i) n := by
  have hp := mul_pos C.epos (C.D.pos 0)
  obtain ⟨N, hN⟩ := exists_nat_gt (C.L / (ε * C.D.γ 0))
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop N] with n hn hNn σ hσ s
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have cutoff : C.L ≤ n * (ε * C.D.γ 0) :=
    (div_le_iff₀ hp).mp (hN.le.trans (Nat.cast_le.mpr hNn))
  have start : -G.B ≤ C.P z 0 s := by
    rw [P, F_zero, mul_zero, add_zero]
    exact (abs_le.mp (C.signed_bound hz 0 s)).1
  have close := mul_le_mul_of_nonneg_left (C.P_zero hz s)
    (mul_nonneg (C.D.pos 0).le hn'.le)
  have bd := C.sum_bound hz hσ n [] s
  rw [balance, lower] at bd
  rw [avg, ← mul_div_assoc, le_div_iff₀ hn']
  apply le_of_mul_le_mul_left _ (C.D.pos 0)
  unfold Game.stream
  linarith only [bd, close, start, cutoff, C.width]

/-- At every public history, choose the minimizing product distribution.
The same choice caps every mixed unilateral deviation. -/
theorem opponents : ∃ σ : Profile A, ∀ τ, Deviation σ τ i → C.Follows (-1) τ := by
  let u := C.balance (-1)
  choose y hy using fun (h : History A) (s : S) =>
    (value_row G i (C.D.pos ⌊u h⌋₊) s).cap
  let σ : Profile A := fun j h s => y h s j
  refine ⟨σ, fun τ hd h s => ?_⟩
  have hj (j : I) (hne : j ≠ i) : τ j h s = y h s j := by rw [hd j hne]
  have hh := hy h s (fun j => τ j h s) hj
  rw [Good, neg_one_mul, neg_one_mul]
  exact neg_le_neg hh

/-- Against specified opponents, choose a deterministic maximizing
response at every public history. -/
theorem respond (σ : Profile A) :
    ∃ τ : Profile A, Deviation σ τ i ∧ C.Follows 1 τ := by
  let u := C.balance 1
  let y (h : History A) (s : S) : Mix A s := fun j => σ j h s
  choose d hd using fun (h : History A) (s : S) =>
    (value_row G i (C.D.pos ⌊u h⌋₊) s).2 (y h s)
  let τ : Profile A := Function.update σ i (fun h s => pointMass (d h s))
  refine ⟨τ, fun j hj => Function.update_of_ne hj _ _, fun h s => ?_⟩
  have eq : productLaw τ h s = play i (y h s) (d h s) := by
    rw [← joint_profile, play]
    apply congrArg joint
    funext j
    by_cases hj : j = i
    · subst j
      simp only [τ, Function.update_self]
    · simp only [τ, Function.update_of_ne hj, y]
  rw [Good, one_mul, one_mul, eq]
  exact hd h s

end Control

/-- Quantifiers for both guarantees can be strengthened: the single
profile works at all initial states and the response cutoff is uniform
over the specified opponents. -/
theorem Slow.uniform (h : Slow G i m) {e : ℝ} (he : 0 < e) :
    ∃ σ : Profile A, ∃ N : ℕ,
      (∀ τ, Deviation σ τ i → ∀ s, ∀ n ≥ N, avg (G.stream s τ i) n ≤ m s + e) ∧
      (∀ π : Profile A, ∃ τ, Deviation π τ i ∧
        ∀ s, ∀ n ≥ N, m s - e ≤ avg (G.stream s τ i) n) := by
  obtain ⟨C⟩ := h.control (show 0 < e / 4 by positivity)
  obtain ⟨σ, hσ⟩ := C.opponents
  have high := C.averages (z := -1) (by simp)
  have low := C.averages (z := 1) (by simp)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (high.and low)
  refine ⟨σ, N, ?_, ?_⟩
  · intro τ hd s n hn
    linarith only [(hN n hn).1 τ (hσ τ hd) s]
  · intro π
    obtain ⟨τ, hd, ht⟩ := C.respond π
    exact ⟨τ, hd, fun s n hn => by linarith only [(hN n hn).2 τ ht s]⟩

theorem cap_floor {v : S → I → ℝ} (h : ∀ i, Slow G i (fun s => v s i)) :
    G.Cap v ∧ G.Floor v := by
  constructor
  · intro s i e he
    obtain ⟨σ, N, hi, _⟩ := (h i).uniform he
    refine ⟨σ, ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn τ hd
    exact hi τ hd s n hn
  · intro s i e he π
    obtain ⟨_, N, _, lo⟩ := (h i).uniform he
    obtain ⟨τ, hd, ht⟩ := lo π
    exact ⟨τ, hd, eventually_atTop.mpr ⟨N, ht s⟩⟩
end

/-! Weighted exits §1, constructing a summable small-step schedule.

The increasing coordinate used here is the parameter plus the sum of
the coordinatewise signed variations, based at 1. Its increments control
all the required changes. Step down by a fixed small multiple of the
current parameter in that coordinate. The budget then telescopes. -/
section
open Filter Finset Topology
variable {S : Type} [Fintype S]

variable {I : Type} [Fintype I] [DecidableEq I]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable (G : Game A) (i : I)

theorem limit_of_bv (hb : ∀ s, BoundedVariationOn (fun γ => value G i γ s) (Set.Ioi 0)) :
    ∃ m : S → ℝ, Tendsto (value G i) (𝓝[>] 0) (𝓝 m) := by
  choose m hm using fun s => (hb s).exists_tendsto_right 0
  exact ⟨m, tendsto_pi_nhds.mpr fun s => by simpa only [Set.inter_self] using hm s⟩

theorem slow_of_bv (hb : ∀ s, BoundedVariationOn (fun γ => value G i γ s) (Set.Ioi 0))
    {m : S → ℝ} (hm : Tendsto (value G i) (𝓝[>] 0) (𝓝 m)) : Slow G i m := by
  intro ρ hρ
  obtain ⟨δ, hp, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp hm ρ hρ
  obtain ⟨γ, pos, sums, tiny, steps, slow⟩ :=
    Arc.sequence (f := value G i) hb (fun _ hx => continuousAt_value G i hx) hρ hp
  refine ⟨γ, pos, sums, ?_, steps, slow⟩
  intro k s
  have hd : dist (γ k) 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos (pos k)]; exact tiny k
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist _ _ s).trans (hclose (pos k) hd).le

/-- Both average-punishment guarantees, right limits and their one-stage
recursions follow from bounded variation of the discounted coordinates. -/
theorem punishment_of_bv
    (hb : ∀ i s, BoundedVariationOn (fun γ => value G i γ s) (Set.Ioi 0)) :
    ∃ m : S → I → ℝ, G.Cap m ∧ G.Floor m ∧
      (∀ i, Tendsto (value G i) (𝓝[>] 0) (𝓝 (fun s => m s i))) ∧
      (∀ s i, |m s i| ≤ G.B) ∧
      (∀ s i, Row i (fun a : Joint A s => (G.move s a).mean (fun t => m t i)) (m s i)) := by
  choose v hv using fun i => limit_of_bv G i (hb i)
  let m := fun s i => v i s
  obtain ⟨cap, floor⟩ := cap_floor (v := m) (fun i => slow_of_bv G i (hb i) (hv i))
  refine ⟨m, cap, floor, hv, ?_, fun s i => row_of_tendsto G i (hv i) s⟩
  intro s j
  refine le_of_tendsto (tendsto_pi_nhds.mp (hv j) s).abs ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  exact value_bound G j hγ s
end

end MathEconLib.GameTheory.Stochastic.Discounted
end
