/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Promises

/-!
# Monitoring and implementing occupation measures

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

/-! A public monitoring rule for repeated finite plans. The proof uses
a positive rational supermartingale instead of an exponential tail bound.
All estimates refer to the actual history-dependent profiles of Game. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Occupation
open Finset Filter Discounted

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {b : I → ℝ} {ρ : ℝ}

/-- The public memory includes the current date within a cycle. A single
continuation correction centers the residual at the start of each cycle. -/
structure Plan (G : Game A) (m : S → I → ℝ) (b : I → ℝ) (ρ : ℝ) where
  /-- Internal memory states of the plan. -/
  Q : Type
  /-- Compatibility of the memory with the current public state. -/
  valid : Q → S → Prop
  /-- Prescribed mixed actions. -/
  mix : Q → ∀ s, Mix A s
  /-- Memory update after the public actions are observed. -/
  step : Q → ∀ s, Joint A s → Q
  /-- Expected excess on the unfinished part of this cycle. -/
  bias : Q → S → I → ℝ
  /-- Uniform bound on the continuation correction. -/
  K : ℝ
  nonneg : 0 ≤ K
  bound : ∀ q s i, |bias q s i| ≤ K
  stay : ∀ q s, valid q s → ∀ a, 0 < (joint (mix q s)).mass a →
    ∀ t, 0 < (G.move s a).mass t → valid (step q s a) t
  floor : ∀ q s, valid q s → ∀ i, m s i ≤ b i
  safe : ∀ q s, valid q s → ∀ i d,
    (play i (mix q s) d).mean (fun a => (G.move s a).mean fun t => m t i) ≤ b i + ρ
  drift : ∀ q s, valid q s → ∀ i, |(joint (mix q s)).mean (fun a => G.reward s a i +
    (G.move s a).mean (fun t => bias (step q s a) t i)) - (bias q s i + b i)| ≤ ρ

/-- Expected cumulative reward over the first `n` stages. -/
def total (G : Game A) (s : S) (σ : Profile A) (i : I) (n : ℕ) :=
  ∑ t ∈ range n, G.stream s σ i t

theorem total_step (s : S) (σ : Profile A) (i : I) (n : ℕ) :
    total G s σ i (n + 1) = (productLaw σ [] s).mean fun a =>
      G.reward s a i + (G.move s a).mean (fun t => total G t (after σ s a) i n) := by
  simp only [total, sum_range_succ', stream_succ, Law.sum, Law.add]
  rw [add_comm]
  rfl

theorem total_bound (s : S) (σ : Profile A) (i : I) (n : ℕ) :
    |total G s σ i n| ≤ n * G.B := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    sum_le_sum (s := range n) (fun t _ => G.stream_bound s σ i t)

/-- Punishment profiles with a uniform additive error on cumulative rewards. -/
structure Punish (G : Game A) (m : S → I → ℝ) (ρ : ℝ) where
  /-- Profile used against each identified player. -/
  σ : I → Profile A
  /-- Additive allowance independent of the horizon. -/
  C : ℝ
  nonneg : 0 ≤ C
  bound : ∀ s i τ, Deviation (σ i) τ i → ∀ n,
    total G s τ i n ≤ n * (m s i + ρ) + C

theorem punish_exists (hcap : G.Cap m) (hρ : 0 < ρ) : Nonempty (Punish G m ρ) := by
  choose σ hσ using fun i s => hcap s i ρ hρ
  have large : ∀ᶠ n : ℕ in atTop, ∀ i s τ, Deviation (σ i s) τ i →
      avg (G.stream s τ i) n ≤ m s i + ρ :=
    eventually_all.mpr fun i => eventually_all.mpr fun s => hσ i s
  obtain ⟨N, hN⟩ := eventually_atTop.1 large
  let R := ∑ s, ∑ i, |m s i|
  have hR : 0 ≤ R := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hB := G.nonneg
  refine ⟨fun i => glue (σ i), N * (G.B + R), by positivity, ?_⟩
  intro s i τ hd n
  rcases le_total N n with h | h
  · obtain ⟨ν, hν, eq⟩ := G.continuation_dev (σ i) hd s
    have le := hN n h i s ν hν
    have hn : 0 ≤ (n : ℝ) := by positivity
    have eq' : total G s τ i n = n * avg (G.stream s ν i) n := by
      rw [total,eq,avg]
      by_cases hz : n = 0
      · simp [hz]
      rw [mul_div_cancel₀ _ (by exact_mod_cast hz : (n : ℝ) ≠ 0)]
    rw [eq']
    exact (mul_le_mul_of_nonneg_left le hn).trans (le_add_of_nonneg_right (by positivity))
  · have hm : |m s i| ≤ R :=
      (single_le_sum (f := fun j => |m s j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
        (single_le_sum (f := fun t => ∑ j, |m t j|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ s))
    have step := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h)
      (add_nonneg hB hR)
    have hmn := mul_le_mul_of_nonneg_left (abs_le.mp hm).1 (Nat.cast_nonneg (α := ℝ) n)
    have hr := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hρ.le
    linarith only [step, hmn, hr, (abs_le.mp (total_bound (G := G) s τ i n)).2]

/-- With budget w, an action of score x leaves w + ρ - x. The test stops
at negative budgets. At nonnegative budgets this barrier has nonpositive
conditional drift for a player who follows the prescription. -/
def risk (D w : ℝ) : ℝ := D / (D + w)

/-- Threshold data controlling the public score process. -/
structure Barrier (ρ L : ℝ) where
  /-- Size of the barrier. -/
  D : ℝ
  pos : L < D
  large : L^2 + ρ * L ≤ ρ * D

theorem barrier_exists {L : ℝ} (hρ : 0 < ρ) (_hL : 0 ≤ L) :
    Nonempty (Barrier ρ L) := by
  refine ⟨L + 1 + L^2 / ρ, by linarith [div_nonneg (sq_nonneg L) hρ.le], ?_⟩
  have := mul_div_cancel₀ (L^2) hρ.ne'
  linarith

namespace Barrier
variable {L : ℝ} (Z : Barrier ρ L)

theorem risk_step (hρ : 0 < ρ) (hL : 0 ≤ L) {w x : ℝ} (hw : 0 ≤ w) (hx : |x| ≤ L) :
    risk Z.D (w + ρ - x) ≤ risk Z.D w + (Z.D / (Z.D + w)^2) * x := by
  have hD := Z.pos
  have hpos : 0 < Z.D := hL.trans_lt hD
  have p : 0 < Z.D + (w + ρ - x) := by linarith [(abs_le.mp hx).2]
  have q : 0 < Z.D + w := by positivity
  have hsq : x^2 ≤ L^2 := sq_le_sq.mpr (hx.trans (le_abs_self L))
  have h : 0 ≤ ρ * (Z.D + w) + ρ * x - x^2 := by
    linarith only [hsq, Z.large, mul_nonneg hρ.le hw,
      mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hρ.le]
  unfold risk
  field_simp
  nlinarith only [h, mul_nonneg hpos.le h]

theorem risk_nonneg (hL : 0 ≤ L) {w : ℝ} (hw : -L ≤ w) : 0 ≤ risk Z.D w :=
  div_nonneg (hL.trans Z.pos.le) (by linarith [Z.pos])

theorem risk_cross (_hL : 0 ≤ L) {w : ℝ} (hw : -L ≤ w) (h' : w < 0) : 1 ≤ risk Z.D w := by
  rw [risk, le_div_iff₀ (by linarith [Z.pos] : 0 < Z.D + w)]
  linarith

end Barrier

variable {s : S}

omit [Fintype S] in
theorem action_of_pos {x : Mix A s} {a : Joint A s}
    (h : 0 < (joint x).mass a) (i : I) : 0 < (x i).mass (a i) := by
  rcases ((x i).pos (a i)).eq_or_lt with hz | hp
  · have eq : (joint x).mass a = 0 := prod_eq_zero (mem_univ i) hz.symm
    exact (h.ne' eq).elim
  exact hp

omit [Fintype S] in
theorem play_pos {x : Mix A s} {a : Joint A s} {i : I} {d : A s i}
    (h : 0 < (play i x d).mass a) :
    a i = d ∧ ∀ j, j ≠ i → 0 < (x j).mass (a j) := by
  have h' := action_of_pos h i
  rw [Function.update_self] at h'
  constructor
  · by_contra hn
    simp [pointMass,hn] at h'
  intro j hj
  simpa only [Function.update_of_ne hj] using action_of_pos h j

omit [Fintype S] in
theorem marginal (x : Mix A s) (i : I) (f : A s i → ℝ) :
    (joint x).mean (fun a => f (a i)) = (x i).mean f := by
  rw [disintegrate i]
  refine Law.congr_support _ fun d _ => ?_
  exact (Law.congr_support _ fun a ha =>
    congrArg f (play_pos ha).1).trans ((play i x d).const (f d))

namespace Plan
variable (P : Plan G m b ρ)

/-- Stage outcome including the change in continuation value. -/
def outcome (q : P.Q) (s : S) (i : I) (a : Joint A s) : ℝ :=
  G.reward s a i + (G.move s a).mean (fun t => P.bias (P.step q s a) t i)

/-- Public score increment at the current memory and state. -/
def score (q : P.Q) (s : S) (i : I) (d : A s i) : ℝ :=
  (play i (P.mix q s) d).mean (P.outcome q s i) -
  (joint (P.mix q s)).mean (P.outcome q s i)

/-- Uniform bound used to scale the score increments. -/
def L : ℝ := 2 * (G.B + P.K)

theorem L_nonneg : 0 ≤ P.L := by
  unfold L
  have := G.nonneg
  have := P.nonneg
  positivity

theorem score_bound (q : P.Q) (s : S) (i : I) (d : A s i) :
    |P.score q s i d| ≤ P.L := by
  have hb (a : Joint A s) : |P.outcome q s i a| ≤ G.B + P.K :=
    (abs_add_le _ _).trans (add_le_add (G.bounded s a i)
      (Law.bound _ fun t => P.bound _ t i))
  refine (abs_sub _ _).trans ?_
  rw [L, two_mul]
  exact add_le_add (Law.bound _ hb) (Law.bound _ hb)

theorem score_mean (q : P.Q) (s : S) (i : I) :
    (P.mix q s i).mean (P.score q s i) = 0 := by
  unfold score
  rw [Law.sub, Law.const]
  rw [← disintegrate, sub_self]

/-- Update the vector of public scores. -/
def advance (q : P.Q) (w : I → ℝ) (s : S) (a : Joint A s) (i : I) : ℝ :=
  w i + ρ - P.score q s i (a i)

theorem advance_lower (hρ : 0 < ρ) (q : P.Q) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (s : S) (a : Joint A s) (i : I) : -P.L ≤ P.advance q w s a i := by
  unfold advance
  linarith [(abs_le.mp (P.score_bound q s i (a i))).2, hw i]

/-- Exposure of the current scores to the barrier. -/
def exposure (Z : Barrier ρ P.L) (J : Finset I) (w : I → ℝ) :=
  ∑ j ∈ J, risk Z.D (w j)

theorem exposure_mean (Z : Barrier ρ P.L) (hρ : 0 < ρ) (q : P.Q)
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (s : S) (J : Finset I) (x : Mix A s)
    (hx : ∀ j ∈ J, x j = P.mix q s j) :
    (joint x).mean (fun a => P.exposure Z J (P.advance q w s a)) ≤ P.exposure Z J w := by
  unfold exposure
  rw [← Law.sum]
  refine sum_le_sum fun j hj => ?_
  unfold advance
  rw [marginal x j (fun d => risk Z.D (w j + ρ - P.score q s j d)), hx j hj]
  refine (Law.mono _ (fun d => Z.risk_step hρ P.L_nonneg (hw j) (P.score_bound q s j d))).trans ?_
  rw [Law.add, Law.const, Law.smul, score_mean, mul_zero, add_zero]

/-- Cost associated with the current barrier exposure. -/
def cost (Z : Barrier ρ P.L) (J : Finset I) (w : I → ℝ) :=
  2 * G.B * P.exposure Z J w

theorem cost_nonneg (Z : Barrier ρ P.L) (J : Finset I) {w : I → ℝ}
    (hw : ∀ i, -P.L ≤ w i) : 0 ≤ P.cost Z J w :=
  mul_nonneg (mul_nonneg (by norm_num) G.nonneg)
    (sum_nonneg fun j _ => Z.risk_nonneg P.L_nonneg (hw j))

theorem cost_cross (Z : Barrier ρ P.L) (J : Finset I) {w : I → ℝ}
    (hw : ∀ i, -P.L ≤ w i) {j : I} (hj : j ∈ J) (hc : w j < 0) :
    2 * G.B ≤ P.cost Z J w := by
  apply le_mul_of_one_le_right (mul_nonneg (by norm_num) G.nonneg)
  exact (Z.risk_cross P.L_nonneg (hw j) hc).trans
    (single_le_sum (f := fun i => risk Z.D (w i))
      (fun i _ => Z.risk_nonneg P.L_nonneg (hw i)) hj)

theorem cost_mean (Z : Barrier ρ P.L) (hρ : 0 < ρ) (q : P.Q)
    {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (s : S) (J : Finset I) (x : Mix A s)
    (hx : ∀ j ∈ J, x j = P.mix q s j) :
    (joint x).mean (fun a => P.cost Z J (P.advance q w s a)) ≤ P.cost Z J w := by
  unfold cost
  rw [Law.smul]
  exact mul_le_mul_of_nonneg_left (P.exposure_mean Z hρ q hw s J x hx)
    (mul_nonneg (by norm_num) G.nonneg)

/-- Test support before examining the scores. -/
def alarm (q : P.Q) (w : I → ℝ) (s : S) (a : Joint A s) : Option I :=
  if h : ∃ i, (P.mix q s i).mass (a i) = 0 then some h.choose
  else if h : ∃ i, P.advance q w s a i < 0 then some h.choose
  else none

theorem alarm_off (q : P.Q) (w : I → ℝ) (s : S) (i : I) (d : A s i)
    (hd : (P.mix q s i).mass d = 0)
    (a : Joint A s) (ha : 0 < (play i (P.mix q s) d).mass a) :
    P.alarm q w s a = some i := by
  obtain ⟨eq,h⟩ := play_pos ha
  have hoff : ∃ j, (P.mix q s j).mass (a j) = 0 := ⟨i, eq ▸ hd⟩
  rw [alarm,dite_eq_left hoff]
  exact congrArg some (by
    by_contra hn
    exact (h _ hn).ne' hoff.choose_spec)

theorem alarm_on (q : P.Q) (w : I → ℝ) (s : S)
    (a : Joint A s) (ha : 0 < (joint (P.mix q s)).mass a) :
    (P.alarm q w s a = none ∧ ∀ j, 0 ≤ P.advance q w s a j) ∨
    (∃ j, P.alarm q w s a = some j ∧ P.advance q w s a j < 0) := by
  have hs : ¬∃ j, (P.mix q s j).mass (a j) = 0 := by
    rintro ⟨j,hj⟩
    exact (action_of_pos ha j).ne' hj
  rw [alarm, dite_eq_right hs]
  split
  · next h => exact Or.inr ⟨_,rfl,h.choose_spec⟩
  next h => exact Or.inl ⟨rfl, fun j => le_of_not_gt fun hj => h ⟨j,hj⟩⟩

theorem supported (q : P.Q) (s : S) (i : I) (d : A s i)
    (hd : 0 < (P.mix q s i).mass d)
    (a : Joint A s) (ha : 0 < (play i (P.mix q s) d).mass a) :
    0 < (joint (P.mix q s)).mass a := by
  obtain ⟨eq,h⟩ := play_pos ha
  apply prod_pos
  intro j _
  by_cases hj : j = i
  · subst j
    rw [eq]
    exact hd
  exact h _ hj

variable (U : Punish G m ρ)

/-- Read the completed stages chronologically. At an alarm, pass only
the subsequent history to the punishment strategy. -/
def read : P.Q → (I → ℝ) → History A → ∀ t, Mix A t
  | q, _, [] => P.mix q
  | q, w, ⟨s,a⟩ :: h =>
    match P.alarm q w s a with
    | none => read (P.step q s a) (P.advance q w s a) h
    | some j => fun t i => U.σ j i h.reverse t

/-- Behavioral plan with monitoring and punishment. -/
def policy (q : P.Q) (w : I → ℝ) : Profile A :=
  fun i h s => P.read U q w h.reverse s i

theorem policy_first (q : P.Q) (w : I → ℝ) (s : S) :
    productLaw (P.policy U q w) [] s = joint (P.mix q s) := rfl

theorem policy_continue (q : P.Q) (w : I → ℝ) (s : S) (a : Joint A s)
    (h : P.alarm q w s a = none) :
    after (P.policy U q w) s a = P.policy U (P.step q s a) (P.advance q w s a) := by
  funext i l t
  simp [after, policy, read, h]

theorem policy_stop (q : P.Q) (w : I → ℝ) (s : S) (a : Joint A s) (j : I)
    (h : P.alarm q w s a = some j) :
    after (P.policy U q w) s a = U.σ j := by
  funext i l t
  simp [after, policy, read, h]

end Plan
end MathEconLib.GameTheory.Stochastic.Game.Occupation
end

/-! Finite-horizon estimates for honest play and arbitrary unilateral
deviations. The induction includes the stage at which a score crosses
its threshold. Unsupported moves are handled before their successors
are revealed. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Finset Filter Discounted

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {b : I → ℝ} {ρ : ℝ}

namespace Occupation.Plan
variable (P : Plan G m b ρ) (U : Punish G m ρ) (Z : Barrier ρ P.L)

theorem honest (hρ : 0 < ρ) (bb : ∀ i, |b i| ≤ G.B) (i : I) (n : ℕ)
    (q : P.Q) (s : S) (hv : P.valid q s) (w : I → ℝ) (hw : ∀ j, 0 ≤ w j) :
    n * (b i - ρ) + P.bias q s i - P.K - n * P.cost Z univ w ≤
      total G s (P.policy U q w) i n := by
  induction n generalizing q s w with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,zero_add,sub_zero,total,range_zero,sum_empty]
    exact sub_nonpos.mpr (abs_le.mp (P.bound _ _ _)).2
  | succ n ih =>
    let x := P.mix q s
    let C := fun a => P.cost Z univ (P.advance q w s a)
    let R := P.outcome q s i
    have hC : (joint x).mean C ≤ P.cost Z univ w :=
      P.cost_mean Z hρ q hw s univ x (fun _ _ => rfl)
    have hR : P.bias q s i + b i - ρ ≤ (joint x).mean R := by
      rw [sub_le_comm,←neg_sub]
      exact neg_le.mp (abs_le.mp (P.drift q s hv i)).1
    have hc := P.cost_nonneg Z univ (w := w) fun j =>
      (neg_nonpos.mpr P.L_nonneg).trans (hw j)
    rw [total_step,policy_first]
    calc
      _ ≤ (joint x).mean (fun a =>
            n * (b i - ρ) + R a - P.K - n * C a) := by
        rw [Law.sub, Law.sub, Law.add, Law.const, Law.const, Law.smul, Nat.cast_succ]
        linarith only [hR, hc, mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg (α := ℝ) n)]
      _ ≤ _ := by
        refine Law.mono_support _ fun a ha => ?_
        have htail (t : S) (ht : 0 < (G.move s a).mass t) :
            n * (b i - ρ) + P.bias (P.step q s a) t i - P.K - n * C a ≤
              total G t (after (P.policy U q w) s a) i n := by
          rcases P.alarm_on q w s a ha with ⟨eq,h⟩ | ⟨j,eq,h⟩
          · rw [P.policy_continue U q w s a eq]
            exact ih _ _ (P.stay q s hv a ha t ht) _ h
          · have hcharge : 2 * G.B ≤ C a :=
              P.cost_cross Z univ (P.advance_lower hρ q hw s a) (mem_univ j) h
            have bad : b i - ρ - C a ≤ -G.B := by
              linarith only [hρ,hcharge,(abs_le.mp (bb i)).2]
            have low := (abs_le.mp (total_bound (G := G) t
              (after (P.policy U q w) s a) i n)).1
            linarith only [low, (abs_le.mp (P.bound (P.step q s a) t i)).2,
              mul_le_mul_of_nonneg_left bad (Nat.cast_nonneg (α := ℝ) n)]
        have h := (G.move s a).mono_support htail
        rw [Law.sub, Law.sub, Law.add, Law.const, Law.const, Law.const] at h
        dsimp only [R,outcome]
        linarith only [h]

/-- Additive margin for the cumulative reward estimate. -/
def margin := U.C + P.K + P.L + 2 * G.B

theorem enough (q : P.Q) (s : S) (i : I) {w : ℝ} (hw : -P.L ≤ w) :
    U.C + 2 * G.B ≤ P.bias q s i + w + P.margin U := by
  unfold margin
  linarith only [(abs_le.mp (P.bound q s i)).1, hw]

/-- At a supported move the same continuation estimate covers survival,
correct detection and the selection of a different player. -/
theorem tail (hρ : 0 < ρ) (bb : ∀ i, |b i| ≤ G.B) (i : I) (n : ℕ)
    (ih : ∀ q s, P.valid q s → ∀ w : I → ℝ, (∀ j, 0 ≤ w j) →
      ∀ ν, Deviation (P.policy U q w) ν i →
      total G s ν i n ≤ n * (b i + 2*ρ) + P.bias q s i + w i + P.margin U +
        n * P.cost Z (univ.erase i) w)
    (q : P.Q) (s : S) (hv : P.valid q s) (w : I → ℝ) (hw : ∀ j, 0 ≤ w j)
    (τ : Profile A) (hd : Deviation (P.policy U q w) τ i)
    (a : Joint A s) (ha : 0 < (joint (P.mix q s)).mass a)
    (t : S) (ht : 0 < (G.move s a).mass t) :
    total G t (after τ s a) i n ≤ n * (b i + 2*ρ) + P.bias (P.step q s a) t i +
      P.advance q w s a i + P.margin U +
      n * P.cost Z (univ.erase i) (P.advance q w s a) := by
  have ne := P.stay q s hv a ha t ht
  have dev := dev_after hd s a
  rcases P.alarm_on q w s a ha with ⟨eq,h⟩ | ⟨j,eq,h⟩
  · rw [P.policy_continue U q w s a eq] at dev
    exact ih _ _ ne _ h _ dev
  have hB := G.nonneg
  have hh := P.advance_lower hρ q hw s a
  have he := P.enough U (P.step q s a) t i (hh i)
  have hn := Nat.cast_nonneg (α := ℝ) n
  by_cases hj : j = i
  · subst j
    rw [P.policy_stop U q w s a i eq] at dev
    have hm : m t i + ρ ≤ b i + 2 * ρ := by linarith [P.floor _ _ ne i]
    have hc := P.cost_nonneg Z (univ.erase i) hh
    linarith only [U.bound t i _ dev n, he, hB, mul_nonneg hn hc, mul_le_mul_of_nonneg_left hm hn]
  · have hc := P.cost_cross Z (univ.erase i) hh (mem_erase.mpr ⟨hj,mem_univ j⟩) h
    have bad : G.B ≤ b i + 2 * ρ + P.cost Z (univ.erase i) (P.advance q w s a) := by
      linarith only [hρ, hc, (abs_le.mp (bb i)).1]
    linarith only [(abs_le.mp (total_bound (G := G) t (after τ s a) i n)).2,
      U.nonneg, hB, he, mul_le_mul_of_nonneg_left bad hn]

theorem deviation (hρ : 0 < ρ) (bb : ∀ i, |b i| ≤ G.B) (i : I) (n : ℕ)
    (q : P.Q) (s : S) (hv : P.valid q s) (w : I → ℝ) (hw : ∀ j, 0 ≤ w j)
    (τ : Profile A) (hd : Deviation (P.policy U q w) τ i) :
    total G s τ i n ≤ n * (b i + 2*ρ) + P.bias q s i + w i + P.margin U +
      n * P.cost Z (univ.erase i) w := by
  induction n generalizing q s w τ with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,zero_add,add_zero,total,range_zero,sum_empty]
    have he := P.enough U q s i ((neg_nonpos.mpr P.L_nonneg).trans (hw i))
    linarith only [he, U.nonneg, G.nonneg]
  | succ n ih =>
    let x := P.mix q s
    let J := univ.erase i
    let C := fun a => P.cost Z J (P.advance q w s a)
    let f := fun a : Joint A s => G.reward s a i + (G.move s a).mean
      (fun t => total G t (after τ s a) i n)
    let y : Mix A s := fun j => τ j [] s
    have same (j : I) (hj : j ≠ i) : y j = x j := by
      dsimp only [y]
      rw [hd j hj]
      rfl
    have hc := P.cost_nonneg Z J (w := w) fun j =>
      (neg_nonpos.mpr P.L_nonneg).trans (hw j)
    have hn := Nat.cast_nonneg (α := ℝ) n
    rw [total_step]
    change (joint y).mean f ≤ _
    refine mixed_le i (y := x) same ?_
    intro d
    let μ := play i x d
    have hC : μ.mean C ≤ P.cost Z J w :=
      P.cost_mean Z hρ q hw s J (Function.update x i (pointMass d))
        (fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _)
    change μ.mean f ≤ _
    rcases (x i).pos d |>.eq_or_lt with off | on
    · let g := fun a : Joint A s => (G.move s a).mean fun t => m t i
      have hg : μ.mean g ≤ b i + ρ := P.safe q s hv i d
      calc
        _ ≤ μ.mean (fun a => G.B + (n * (g a + ρ) + U.C)) := by
          refine Law.mono_support _ fun a ha =>
            add_le_add (abs_le.mp (G.bounded s a i)).2 ?_
          have dev := dev_after hd s a
          rw [P.policy_stop U q w s a i (P.alarm_off q w s i d off.symm a ha)] at dev
          have h := (G.move s a).mono (fun t => U.bound t i _ dev n)
          rw [Law.add, Law.smul, Law.add, Law.const, Law.const] at h
          exact h
        _ ≤ _ := by
          rw [Law.add, Law.const, Law.add, Law.smul, Law.add, Law.const, Law.const,
            Nat.cast_succ]
          have he := P.enough U q s i ((neg_nonpos.mpr P.L_nonneg).trans (hw i))
          unfold J at hc
          linarith only [mul_le_mul_of_nonneg_left hg hn, he, hc, mul_nonneg hn hc,
            (abs_le.mp (bb i)).1, hρ]
    · have hR : μ.mean (P.outcome q s i) - P.score q s i d ≤
          P.bias q s i + b i + ρ := by
        have h : (joint x).mean (P.outcome q s i) ≤ P.bias q s i + b i + ρ :=
          sub_le_iff_le_add'.mp (abs_le.mp (P.drift q s hv i)).2
        unfold score
        exact (sub_sub_cancel _ _).le.trans h
      calc
        _ ≤ μ.mean (fun a => n * (b i + 2*ρ) + P.outcome q s i a +
              (w i + ρ - P.score q s i d) + P.margin U + n * C a) := by
          refine Law.mono_support _ fun a ha => ?_
          have ha' := P.supported q s i d on a ha
          have h := (G.move s a).mono_support (P.tail U Z hρ bb i n ih q s hv w hw τ hd a ha')
          rw [Law.add, Law.add, Law.add, Law.add, Law.const, Law.const, Law.const,
            Law.const, advance, (play_pos ha).1] at h
          dsimp only [f,C,J,outcome]
          linarith only [h]
        _ ≤ _ := by
          rw [Law.add, Law.add, Law.add, Law.add, Law.const, Law.const, Law.const,
            Law.smul, Nat.cast_succ]
          unfold J at hc hC
          linarith only [hR, hc, mul_le_mul_of_nonneg_left hC hn]

theorem budget (hρ : 0 < ρ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ J : Finset I, P.cost Z J (fun _ => M) ≤ ρ := by
  let M := 2 * G.B * Fintype.card I * Z.D / ρ
  have hd : 0 < Z.D := P.L_nonneg.trans_lt Z.pos
  have hB := G.nonneg
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨M,hM,fun J => ?_⟩
  simp only [cost, exposure, risk, sum_const, nsmul_eq_mul, ← mul_div_assoc]
  rw [div_le_iff₀ (by positivity : 0 < Z.D + M)]
  have upper := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (card_le_univ J))
      (show 0 ≤ 2 * G.B by positivity)) hd.le
  have eq : ρ * M = 2 * G.B * Fintype.card I * Z.D := mul_div_cancel₀ _ hρ.ne'
  linarith only [upper, eq, mul_nonneg hρ.le hd.le]

theorem anchor (hρ : 0 < ρ) (bb : ∀ i, |b i| ≤ G.B) (q : P.Q) (s : S)
    (hv : P.valid q s) (hcap : G.Cap m) {e : ℝ} (he : 3 * ρ < e) :
    G.Anchor s b e := by
  obtain ⟨U⟩ := punish_exists hcap hρ
  obtain ⟨Z⟩ := barrier_exists hρ P.L_nonneg
  obtain ⟨M,hM,small⟩ := P.budget Z hρ
  let w : I → ℝ := fun _ => M
  let C := 2 * P.K + M + P.margin U
  have ep : 0 < e - 3*ρ := sub_pos.mpr he
  obtain ⟨N,hN⟩ := exists_nat_gt (C / (e - 3*ρ))
  refine ⟨P.policy U q w, N+1, Nat.succ_pos _, ?_⟩
  intro n hn i
  have h0 : 0 < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (Nat.succ_pos _) hn
  have big : C ≤ (n : ℝ) * (e - 3*ρ) :=
    (div_le_iff₀ ep).mp (hN.le.trans (Nat.cast_le.mpr (Nat.le_of_succ_le hn)))
  unfold C at big
  have km : 0 ≤ P.margin U := by
    have := P.nonneg
    have := P.L_nonneg
    have := G.nonneg
    have := U.nonneg
    unfold margin
    positivity
  constructor
  · have lo := P.honest U Z hρ bb i n q s hv w (fun _ => hM)
    have sm : P.cost Z univ w ≤ ρ := small _
    rw [← sub_le_iff_le_add,avg,le_div_iff₀ h0]
    change _ ≤ total G s _ i n
    linarith only [lo, mul_le_mul_of_nonneg_left sm h0.le, hM, km, big,
      (abs_le.mp (P.bound q s i)).1, mul_nonneg h0.le hρ.le]
  · intro τ hd
    have hi := P.deviation U Z hρ bb i n q s hv w (fun _ => hM) τ hd
    have sm : P.cost Z (univ.erase i) w ≤ ρ := small _
    rw [avg,div_le_iff₀ h0]
    change total G s _ i n ≤ _
    dsimp only [w] at hi sm
    linarith only [hi, mul_le_mul_of_nonneg_left sm h0.le, big,
      (abs_le.mp (P.bound q s i)).2, P.nonneg]

end Occupation.Plan

/-- Sufficient local conditions: arbitrarily accurate plans at one fixed
reward and a punishment value for each state and player. -/
theorem occupation_statewise (G : Game A) (m : S → I → ℝ) (b : I → ℝ) (s : S)
    (cap : G.Cap m) (bb : ∀ i, |b i| ≤ G.B)
    (plans : ∀ ρ : ℝ, 0 < ρ → ∃ P : Occupation.Plan G m b ρ, ∃ q, P.valid q s) :
    G.Statewise s := by
  intro e he
  have pos : 0 < e / 4 := by positivity
  obtain ⟨P,q,hq⟩ := plans _ pos
  exact ⟨b,bb,P.anchor pos bb q s hq cap (by linarith)⟩

end MathEconLib.GameTheory.Stochastic.Game
end

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Occupation
open Finset Filter Discounted

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {b : I → ℝ} {ρ : ℝ}

/-- Distribution of the next state under the mixed profile. -/
def transition (G : Game A) {s : S} (x : Mix A s) : Law S where
  val t := (joint x).mean fun a => (G.move s a).mass t
  property := ⟨fun t => Law.nonneg _ fun a => (G.move s a).pos t, by
    rw [Law.sum]
    simp only [Law.total, Law.const]⟩

theorem transition_mean {s : S} (x : Mix A s) (f : S → ℝ) :
    (transition G x).mean f = (joint x).mean fun a => (G.move s a).mean f := by
  simp only [Law.mean,transition,Law.mass_mk,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [mul_sum]

end MathEconLib.GameTheory.Stochastic.Game.Occupation
end
