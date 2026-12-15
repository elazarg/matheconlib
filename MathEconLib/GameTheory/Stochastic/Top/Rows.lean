/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Combinatorics.BottomComponent
public import MathEconLib.Probability.ExitRatio
public import MathEconLib.GameTheory.Stochastic.Index.Projection
public import MathEconLib.GameTheory.Stochastic.Occupation.Implementation

/-!
# Occupation limits, finite flows and local exit tests

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

/-! Compact passage from approximate stationary prescriptions to an
invariant occupation of independent products. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Top
open Finset Filter Topology Discounted Game.Occupation
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}

/-- A mixed profile for each state. -/
abbrev Table (A : S → I → Type) [∀ s i, Fintype (A s i)] := ∀ s, Mix A s

/-- Expected one-stage reward under the table. -/
def reward (G : Game A) (X : Table A) (i : I) (s : S) :=
  (joint (X s)).mean (fun a => G.reward s a i)

/-- One-step conditional expectation under the table. -/
def next (G : Game A) (X : Table A) (f : S → ℝ) (s : S) :=
  (transition G (X s)).mean f

/-- Indicator of the complement of the state set. -/
def outside (C : Finset S) (t : S) : ℝ := if t ∈ C then 0 else 1

/-- Probability of leaving the set in one step. -/
def hazard (G : Game A) (C : Finset S) {s : S} (x : Mix A s) :=
  (transition G x).mean (outside C)

theorem reward_bound (G : Game A) (X : Table A) (i : I) (s : S) :
    |reward G X i s| ≤ G.B := Law.bound _ fun a => G.bounded _ a i

theorem hazard_nonneg {s : S} (x : Mix A s) : 0 ≤ hazard G C x :=
  Law.nonneg _ fun t => by unfold outside; split <;> norm_num

theorem hazard_closed {s : S} {x : Mix A s} (h : hazard G C x ≤ 0) :
    ∀ t, 0 < (transition G x).mass t → t ∈ C := by
  intro t ht
  by_contra hn
  have cmp (u : S) (_ : u ∈ univ) :
      0 ≤ (transition G x).mass u * outside C u :=
    mul_nonneg ((transition G x).pos _) (by unfold outside; split <;> norm_num)
  have bd := (single_le_sum cmp (mem_univ t)).trans h
  simp [outside,hn,ht.not_ge] at bd

theorem hazard_zero {s : S} {x : Mix A s}
    (h : ∀ t, 0 < (transition G x).mass t → t ∈ C) : hazard G C x = 0 := by
  unfold hazard
  exact (Law.congr_support _ (fun t ht => ite_eq_left (h t ht))).trans (Law.const _ _)

/-- Approximate balanced frequencies with reward and incentive bounds. -/
structure Approx (G : Game A) (m : S → I → ℝ) (c : I → ℝ)
    (C : Finset S) (X : Table A) (π : Law S) (e : ℝ) : Prop where
  support : ∀ s, 0 < π.mass s → s ∈ C
  exit : ∀ s ∈ C, hazard G C (X s) ≤ e
  pure : ∀ s ∈ C, ∀ i d, (play i (X s) d).mean
    (fun a => (G.move s a).mean (fun t => m t i)) ≤ m s i + e
  balance : ∀ (f : S → ℝ) (R : ℝ), 0 ≤ R → (∀ t, |f t| ≤ R) →
    |π.mean (next G X f) - π.mean f| ≤ R * e
  pay : ∀ i, c i ≤ π.mean (reward G X i) + e

/-- A state distribution with a single menu entry attached. -/
def single (π : Law S) : Law (S × Unit) where
  val p := π.mass p.1
  property := ⟨fun p => π.pos p.1, by simp [Fintype.sum_prod_type,π.total]⟩

theorem single_mean (π : Law S) (f : S → ℝ) :
    (single π).mean (fun p => f p.1) = π.mean f := by
  simp only [single, Law.mean, Law.mass, Fintype.sum_prod_type, Fintype.sum_unique]

theorem exact_occupation (X : Table A) (π : Law S)
    (hc : ∀ s ∈ C, m s = c)
    (hg : ∀ s ∈ C, ∀ t ∈ C, Relation.ReflTransGen (SafeEdge G m C) s t)
    (h : Approx G m c C X π 0) :
    ∃ b : I → ℝ, (∀ i, c i ≤ b i) ∧ Nonempty (SafeOccupation G m b C Unit) := by
  let b := fun i => π.mean (reward G X i)
  have hb (i : I) : c i ≤ b i := by simpa [b] using h.pay i
  refine ⟨b,hb,⟨{
    x := fun s _ => X s
    μ := single π
    support := fun p hp => by
      have hs := h.support p.1 hp
      exact ⟨hs,h.pure p.1 hs,hazard_closed (h.exit p.1 hs)⟩
    invariant := fun f => by
      let R := ∑ t, |f t|
      have hR : 0 ≤ R := sum_nonneg fun _ _ => abs_nonneg _
      have bound (t : S) : |f t| ≤ R := single_le_sum (f := fun u => |f u|)
        (fun _ _ => abs_nonneg _) (mem_univ t)
      have bal := h.balance f R hR bound
      rw [mul_zero,abs_nonpos_iff,sub_eq_zero] at bal
      exact (single_mean π (next G X f)).trans (bal.trans (single_mean π f).symm)
    reward := fun i => single_mean π (reward G X i)
    floor := fun s hs i => by rw [hc s hs]; exact hb i
    connect := hg
  }⟩⟩

theorem cont_reward (i : I) (s : S) :
    Continuous (fun X : Table A => reward G X i s) :=
  (continuous_joint_mean (fun a => G.reward s a i)).comp (continuous_apply s)

theorem cont_next (f : S → ℝ) (s : S) :
    Continuous (fun X : Table A => next G X f s) := by
  simp only [next, transition_mean]
  exact (continuous_joint_mean _).comp (continuous_apply s)

theorem limit (h : ∀ e : ℝ, 0 < e → ∃ X π, Approx G m c C X π e) :
    ∃ X π, Approx G m c C X π 0 := by
  let e (n : ℕ) := 1 / ((n : ℝ)+1)
  have pe : ∀ n, 0 < e n := by intro n; dsimp [e]; positivity
  have tend : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose X π hx using fun n => h (e n) (pe n)
  let p := fun n => (X n,π n)
  obtain ⟨⟨Y,ν⟩,_,φ,hφ,t⟩ := isCompact_univ.tendsto_subseq
    (fun n => Set.mem_univ (p n))
  have hz := tend.comp hφ.tendsto_atTop
  have tx := continuous_fst.continuousAt.tendsto.comp t
  refine ⟨Y,ν,?_⟩
  constructor
  · intro s hs
    have hh := ((((continuous_mass s).comp continuous_snd).tendsto (Y,ν)).comp t)
    obtain ⟨n,hn⟩ := (hh.eventually (lt_mem_nhds hs)).exists
    exact (hx (φ n)).support s hn
  · intro s hs
    exact le_of_tendsto_of_tendsto' (((cont_next (G := G) (outside C) s).tendsto Y).comp tx)
      hz (fun n => (hx (φ n)).exit s hs)
  · intro s hs i d
    let f := fun a => (G.move s a).mean fun u => m u i
    have hv := ((continuous_play_mean i f d).tendsto (Y s)).comp
      (((continuous_apply s).tendsto Y).comp tx)
    exact le_of_tendsto_of_tendsto' hv (hz.const_add (m s i))
      (fun n => (hx (φ n)).pure s hs i d)
  · intro f R hR hb
    have hl := ((continuous_pair_mean (next G · f) (cont_next f)).tendsto (Y,ν)).comp t
    have hr :=
      ((continuous_pair_mean (fun _ : Table A => f)
        (fun _ => continuous_const)).tendsto (Y,ν)).comp t
    exact le_of_tendsto_of_tendsto' (hl.sub hr).abs (hz.const_mul R)
      (fun n => (hx (φ n)).balance f R hR hb)
  · intro i
    have hv := ((continuous_pair_mean (fun x => reward G x i) (cont_reward i)).tendsto (Y,ν)).comp t
    exact ge_of_tendsto' (hv.add hz) (fun n => (hx (φ n)).pay i)

end MathEconLib.GameTheory.Stochastic.Game.Top
end

section
/-! Interface between the index calculation and the top-level occupation. -/
namespace MathEconLib.GameTheory.Stochastic.Game.Top
open Topology Discounted Index
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

/-- Existence of nearby equilibria under small score perturbations. -/
def Robust (C : Finset S) (g : ∀ s, Score A s) (Z : ∀ s, Set (Mix A s)) : Prop :=
  ∀ U : ∀ s, Set (Mix A s), (∀ s ∈ C, ∀ x ∈ Z s, U s ∈ 𝓝 x) →
    ∃ η : ℝ, 0 < η ∧ ∀ Δ : (∀ s, Mix A s) → ∀ s i, A s i → ℝ,
      (∀ s i d, Continuous (fun X => Δ X s i d)) →
      (∀ X s i d, |Δ X s i d| ≤ η) →
      ∃ X : ∀ s, Mix A s, ∀ s ∈ C, X s ∈ U s ∧
        ∀ i, Best (X s i) (fun d => g s (X s) i d + Δ X s i d)

end MathEconLib.GameTheory.Stochastic.Game.Top
end

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Top

/-! Redirect departures to a reference state and use a finite Cesàro
occupation. It depends continuously on the products, and the stationarity
error is bounded by the exit frequency plus the reciprocal horizon. -/
section
open Finset Filter Topology Discounted Game.Occupation
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

/-- Redirect transitions leaving the set to a reference state. -/
def redirect (C : Finset S) (r t : S) := if t ∈ C then t else r

/-- Indicator of a single state. -/
def point (u : S) (s : S) : ℝ := if s = u then 1 else 0

/-- One step of the redirected state process. -/
def advance (G : Game A) (C : Finset S) (r : S) (X : Table A) (π : Law S) : Law S where
  val t := π.mean (next G X (point t ∘ redirect C r))
  property := ⟨fun t => Law.nonneg _ fun _ => Law.nonneg _ fun s => by
    simp only [Function.comp_apply,point]
    split <;> norm_num, by
    rw [Law.sum]
    simp only [next,Law.sum,Function.comp_apply,point]
    simp [Law.const]⟩

variable (G : Game A) (C : Finset S) (r : S) (X : Table A)

theorem advance_mean (π : Law S) (f : S → ℝ) :
    (advance G C r X π).mean f = π.mean (next G X (f ∘ redirect C r)) := by
  have move {T : Type} [Fintype T] (p : Law T) (g : T → ℝ) (c : ℝ) :
      p.mean g * c = p.mean (fun t => g t * c) := by
    simp only [Law.mean,sum_mul,mul_assoc]
  change (∑ t, π.mean (next G X (point t ∘ redirect C r)) * f t) = _
  simp only [next,move,Law.sum,Function.comp_apply,point,ite_mul,one_mul,zero_mul]
  simp
  rfl

/-- Successive state distributions under the redirected dynamics. -/
def flow : ℕ → Law S
  | 0 => pointMass r
  | n+1 => advance G C r X (flow n)

/-- Vanishing scale for the shortfall perturbation. -/
def scale (n : ℕ) := 1 / ((n : ℝ)+1)
theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
theorem scale_limit : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- Average state frequencies along the redirected process. -/
def visits (n : ℕ) : Law S where
  val t := scale n * ∑ k ∈ range (n + 1), (flow G C r X k).mass t
  property := ⟨fun t => mul_nonneg (scale_pos n).le (sum_nonneg fun _ _ => Law.pos _ t), by
    rw [← mul_sum,sum_comm]
    simp only [Law.total,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,scale]
    field_simp⟩

theorem visits_mass (n : ℕ) (s : S) :
    (visits G C r X n).mass s = scale n * ∑ k ∈ range (n + 1), (flow G C r X k).mass s :=
  rfl

theorem visits_mean (n : ℕ) (f : S → ℝ) :
    (visits G C r X n).mean f =
      scale n * ∑ k ∈ range (n + 1), (flow G C r X k).mean f := by
  simp only [Law.mean,visits_mass,mul_assoc,sum_mul,← mul_sum]
  exact congrArg (scale n * ·) sum_comm

theorem visits_support (hr : r ∈ C) (n : ℕ) (s : S) (h : 0 < (visits G C r X n).mass s) :
    s ∈ C := by
  by_contra hn
  have ne : r ≠ s := fun e => hn (e ▸ hr)
  have f (t : S) : point s (redirect C r t) = 0 := by
    by_cases ht : t ∈ C
    · have hne : t ≠ s := fun e => hn (e ▸ ht)
      simp [redirect,point,ht,hne]
    simp [redirect,point,ht,ne]
  have zero (k : ℕ) : (flow G C r X k).mass s = 0 := by
    cases k with
    | zero => simp [flow,pointMass,Ne.symm ne]
    | succ k =>
      have eq : next G X (point s ∘ redirect C r) = fun _ => 0 := by
        funext u
        exact (Law.congr_support _ (fun t _ => f t)).trans (Law.const _ _)
      change (flow G C r X k).mean (next G X (point s ∘ redirect C r)) = 0
      rw [eq, Law.const]
  simp [visits_mass,zero] at h

theorem flow_cont (n : ℕ) : Continuous (fun x : Table A => flow G C r x n) := by
  have ind : IsInducing (Law.mass (T := S)) := ⟨rfl⟩
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    apply ind.continuous_iff.mpr
    refine continuous_pi fun s => ?_
    change Continuous (fun x : Table A => (flow G C r x n).mean (next G x (point s ∘ redirect C r)))
    unfold Law.mean
    refine continuous_finsetSum univ fun u _ => ?_
    exact ((continuous_mass u).comp ih).mul (cont_next (G := G) (point s ∘ redirect C r) u)

theorem visits_cont (n : ℕ) : Continuous (fun x : Table A => visits G C r x n) := by
  have ind : IsInducing (Law.mass (T := S)) := ⟨rfl⟩
  apply ind.continuous_iff.mpr
  refine continuous_pi fun s => ?_
  change Continuous (fun x => scale n * ∑ k ∈ range (n + 1), (flow G C r x k).mass s)
  exact continuous_const.mul (continuous_finsetSum (range (n + 1)) fun k _ =>
    (continuous_mass s).comp (flow_cont G C r k))

theorem visits_drift (n : ℕ) (f : S → ℝ) :
    (visits G C r X n).mean (next G X (f ∘ redirect C r)) -
      (visits G C r X n).mean f =
      scale n * ((flow G C r X (n + 1)).mean f - (flow G C r X 0).mean f) := by
  have eq (k : ℕ) : (flow G C r X k).mean (next G X (f ∘ redirect C r)) =
      (flow G C r X (k + 1)).mean f := (advance_mean G C r X _ f).symm
  rw [visits_mean,visits_mean,← mul_sub]
  simp only [eq]
  rw [← sum_sub_distrib,sum_range_sub (fun k => (flow G C r X k).mean f)]

theorem visits_bound (n : ℕ) (f : S → ℝ) (R : ℝ) (hf : ∀ t, |f t| ≤ R) :
    |(visits G C r X n).mean (next G X f) - (visits G C r X n).mean f| ≤
      2 * R * (scale n + (visits G C r X n).mean (fun s => hazard G C (X s))) := by
  let π := visits G C r X n
  let g := f ∘ redirect C r
  have cmp (t : S) : |f t - g t| ≤ 2 * R * outside C t := by
    by_cases h : t ∈ C
    · simp [g,redirect,h,outside]
    simp only [g,Function.comp_apply,redirect,h,↓reduceIte,outside,mul_one]
    exact (abs_sub _ _).trans (by linarith only [hf t,hf r])
  have hs (s : S) : |next G X f s - next G X g s| ≤ 2 * R * hazard G C (X s) := by
    unfold next hazard
    rw [← Law.sub,← Law.smul]
    exact mean_abs_le _ cmp
  have h₁ := mean_abs_le π hs
  rw [Law.sub,Law.smul] at h₁
  have h₂ : |π.mean (next G X g) - π.mean f| ≤ scale n * (2 * R) := by
    rw [visits_drift,abs_mul,abs_of_pos (scale_pos _)]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (scale_pos n).le
    rw [two_mul]
    exact add_le_add (Law.bound _ hf) (Law.bound _ hf)
  exact (abs_sub_le (π.mean (next G X f)) (π.mean (next G X g)) (π.mean f)).trans
    (by change _ ≤ 2 * R * (scale n + π.mean _); linarith only [h₁,h₂])
end

/-! A discounted comparison at a parameter proportional to a player's
occupation shortfall. Subtract the entire vector of punishment values,
so the correction is uniformly small also at exterior successors. -/
section
open Finset Filter Topology Discounted Game.Occupation
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A) (C : Finset S) (r : S) (c : I → ℝ)

/-- Positive part of the difference between the floor and the average reward. -/
def short (n : ℕ) (X : Table A) (i : I) :=
  max 0 (c i - (visits G C r X n).mean (reward G X i))

theorem short_nonneg (n : ℕ) (X : Table A) (i : I) : 0 ≤ short G C r c n X i :=
  le_max_left _ _

theorem short_le (hc : ∀ i, |c i| ≤ G.B) (n : ℕ) (X : Table A) (i : I) :
    short G C r c n X i ≤ 2*G.B := by
  have h := (visits G C r X n).bound (reward_bound G X i)
  exact max_le (by linarith [G.nonneg]) (by linarith [(abs_le.mp h).1,(abs_le.mp (hc i)).2])

theorem short_cont (n : ℕ) (i : I) : Continuous (fun X => short G C r c n X i) := by
  unfold short Law.mean
  refine continuous_const.max (continuous_const.sub (continuous_finsetSum univ ?_))
  intro s _
  exact ((continuous_mass s).comp (visits_cont G C r n)).mul (cont_reward i s)

/-- Scale multiplied by the player's own reward shortfall. -/
def rate (n : ℕ) (X : Table A) (i : I) := scale n * short G C r c n X i

theorem rate_nonneg (n : ℕ) (X : Table A) (i : I) : 0 ≤ rate G C r c n X i :=
  mul_nonneg (scale_pos n).le (short_nonneg _ _ _ _ _ _ _)

theorem rate_cont (n : ℕ) (i : I) : Continuous (fun X => rate G C r c n X i) :=
  continuous_const.mul (short_cont _ _ _ _ n i)

theorem rate_excess (n : ℕ) (X : Table A) (i : I) :
    rate G C r c n X i * ((visits G C r X n).mean (reward G X i) - c i) =
      -(scale n * short G C r c n X i ^ 2) := by
  unfold rate short
  rcases le_total 0 (c i - (visits G C r X n).mean (reward G X i)) with h | h
  · rw [max_eq_right h]
    ring
  rw [max_eq_left h]
  ring

variable [∀ s i, Nonempty (A s i)]
variable (m : S → I → ℝ)
/-- Discounted minmax values converge to the indicated floors. -/
def Converges : Prop := ∀ i, Tendsto (value G i) (𝓝[>] 0) (𝓝 (fun s => m s i))

/-- Difference between discounted value and its limit, extended by zero. -/
def bias (i : I) (γ : ℝ) (s : S) : ℝ := if 0 < γ then value G i γ s - m s i else 0

theorem bias_cont (hm : Converges G m) (i : I) (s : S) :
    Continuous (fun γ => bias G m i γ s) := by
  apply continuous_iff_continuousAt.mpr
  intro γ
  rcases lt_trichotomy γ 0 with neg | rfl | pos
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [gt_mem_nhds neg] with δ hd
    exact (ite_eq_right (not_lt.mpr hd.le)).symm
  · apply Metric.continuousAt_iff.mpr
    intro e he
    obtain ⟨d,hd,h⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (tendsto_pi_nhds.mp (hm i) s) e he
    refine ⟨d,hd,?_⟩
    intro δ hδ
    simp only [bias,lt_self_iff_false,↓reduceIte,Real.dist_eq,sub_zero]
    split
    · next hpos =>
      simpa only [Real.dist_eq] using h (show δ ∈ Set.Ioi (0 : ℝ) from hpos) hδ
    simpa using he
  · have h := (((continuous_apply s).continuousAt.comp
      (continuousAt_value G i pos))).sub (continuousAt_const (y := m s i))
    refine h.congr ?_
    filter_upwards [lt_mem_nhds pos] with δ hd
    exact (ite_eq_left hd).symm

theorem bias_small (hm : Converges G m) (hc : ∀ i, |c i| ≤ G.B)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ X i s, |bias G m i (rate G C r c n X i) s| ≤ e := by
  have hh : ∀ᶠ n : ℕ in atTop, ∀ i s, ∀ X,
      |bias G m i (rate G C r c n X i) s| ≤ e := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun s => ?_
    obtain ⟨δ,pδ,hd⟩ := Metric.continuousAt_iff.mp
      ((bias_cont G m hm i s).continuousAt (x := 0)) e he
    have tend : Tendsto (fun n => scale n * (2*G.B)) atTop (𝓝 0) := by
      simpa using scale_limit.mul_const (2*G.B)
    filter_upwards [tend.eventually (gt_mem_nhds pδ)] with n hn X
    have h : dist (rate G C r c n X i) 0 < δ := by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (rate_nonneg _ _ _ _ _ _ _)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (short_le G C r c hc n X i)
        (scale_pos n).le) hn
    have hz : bias G m i 0 s = 0 := by simp [bias]
    simpa only [hz,Real.dist_eq,sub_zero] using (hd h).le
  exact hh.mono fun _ h X i s => h i s X

/-- Successor bias plus the weighted current reward difference. -/
def adjustment (s : S) (i : I) (γ : ℝ) (a : Joint A s) :=
  (G.move s a).mean (bias G m i γ) + γ * (G.reward s a i - c i)

theorem adjustment_small (hm : Converges G m) (hc : ∀ i, |c i| ≤ G.B)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ X s i a,
      |adjustment G c m s i (rate G C r c n X i) a| ≤ 2*e := by
  have tend : Tendsto (fun n => scale n * (2*G.B) * (2*G.B)) atTop (𝓝 0) := by
    simpa using (scale_limit.mul_const (2*G.B)).mul_const (2*G.B)
  filter_upwards [bias_small G C r c m hm hc he, tend.eventually (ge_mem_nhds he)]
    with n hn ht X s i a
  refine (abs_add_le _ _).trans ?_
  rw [two_mul e,abs_mul,abs_of_nonneg (rate_nonneg _ _ _ _ _ _ _)]
  refine add_le_add (Law.bound _ (hn X i)) (le_trans ?_ ht)
  have h := short_le G C r c hc n X i
  have hB := G.nonneg
  exact mul_le_mul (mul_le_mul_of_nonneg_left h (scale_pos n).le)
    ((abs_sub _ _).trans (by linarith [G.bounded s a i,hc i])) (abs_nonneg _)
    (mul_nonneg (scale_pos n).le (by positivity))

theorem comparison (hm : Converges G m) (s : S) (hs : m s = c)
    (i : I) (γ : ℝ) (hγ : 0 ≤ γ) (y : Mix A s) :
    ∃ d : A s i, (1+γ) * bias G m i γ s ≤
      (play i y d).mean (fun a => (G.move s a).mean (fun t => m t i)) - c i +
      (play i y d).mean (adjustment G c m s i γ) := by
  rcases hγ.eq_or_lt with rfl | hp
  · obtain ⟨d,hd⟩ := (row_of_tendsto G i (hm i) s).2 y
    rw [hs] at hd
    refine ⟨d,?_⟩
    unfold adjustment bias
    simp only [lt_self_iff_false,↓reduceIte,zero_mul,add_zero,one_mul,Law.const]
    exact sub_nonneg.mpr hd
  obtain ⟨d,hd⟩ := (value_row G i hp s).2 y
  refine ⟨d,?_⟩
  have eq : bias G m i γ = fun t => value G i γ t - m t i := by
    funext t
    exact ite_eq_left hp
  simp only [eq,hs]
  unfold payoff at hd
  unfold adjustment
  rw [eq]
  simp only [Law.add,Law.sub,Law.smul,Law.const] at hd ⊢
  linarith only [hd]
end

/-! Local input from the zero-set argument at a fixed positive cutoff.
The index is used only via Robust. Weighted losses and the density
comparison are imposed locally at the selected zero sets. -/
section
open Finset Filter Topology Discounted Game.Occupation Index
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}

/-- Every supported action is approximately optimal. -/
def Near {s : S} (g : Score A s) (x : Mix A s) (a : ℝ) :=
  ∀ i d, 0 < (x i).mass d → ∀ u, g x i u ≤ g x i d + a

/-- Estimate comparing modified and original profiles on exit. -/
def TiltBound (G : Game A) (C : Finset S) {s : S} (x y : Mix A s) (K : ℝ) :=
  ∀ (f : Joint A s → ℝ) (B : ℝ), 0 ≤ B → (∀ a, |f a| ≤ B) →
    |(joint y).mean f - (joint x).mean f| ≤ K * B * hazard G C x

/-- Local score tests and weights for obtaining safe frequencies. -/
structure Family (G : Game A) (m : S → I → ℝ) (c : I → ℝ) (C : Finset S) where
  common : ∀ s ∈ C, m s = c
  bounded : ∀ i, |c i| ≤ G.B
  /-- Scores of the auxiliary game at each state. -/
  g : ∀ s, Score A s
  /-- Selected sets of equilibria. -/
  Z : ∀ s, Set (Mix A s)
  safe : ∀ s ∈ C, ∀ x ∈ Z s, Good G m C 0 s x
  /-- Modified profiles used for each player's deviation tests. -/
  tilt : ∀ s, Mix A s → I → Mix A s
  continuous : ∀ s i, Continuous (fun x => tilt s x i)
  own : ∀ s ∈ C, ∀ x i, tilt s x i i = x i
  dominates : ∀ s ∈ C, ∀ x i d, (play i (tilt s x i) d).mean
    (fun z => (G.move s z).mean fun t => m t i) - c i ≤ g s x i d
  /-- Positive weights for combining players' inequalities. -/
  l : I → ℝ
  pos : ∀ i, 0 < l i
  /-- Coefficient of the loss on exit. -/
  d : ℝ
  dpos : 0 < d
  /-- Tolerance for approximate optimality. -/
  a : ℝ
  apos : 0 < a
  /-- Bound on the effect of changing the opponents' choices. -/
  K : ℝ
  nonneg : 0 ≤ K
  localTest : ∀ s ∈ C, ∀ x ∈ Z s, ∀ᶠ y in 𝓝 x,
    (∀ i, TiltBound G C y (tilt s y i) K) ∧
    (Near (g s) y a → ∑ i, l i * (y i).mean (g s y i) ≤ -d * hazard G C y)

/-- A robust family on a communicating set of states. -/
structure Rows (G : Game A) (m : S → I → ℝ) (c : I → ℝ) (C : Finset S)
    extends Family G m c C where
  stable : Robust C g Z
  connect : ∀ s ∈ C, ∀ t ∈ C, Relation.ReflTransGen (SafeEdge G m C) s t

namespace Rows
variable (R : Rows G m c C)

/-- Neighborhood specified by approximate safety and loss bounds. -/
def U (e : ℝ) (s : S) : Set (Mix A s) := {y |
  hazard G C y ≤ e ∧
  (∀ i d, (play i y d).mean (fun z => (G.move s z).mean fun t => m t i) ≤ m s i + e) ∧
  (∀ i, TiltBound G C y (R.tilt s y i) R.K) ∧
  (Near (R.g s) y R.a →
    ∑ i, R.l i * (y i).mean (R.g s y i) ≤ -R.d * hazard G C y)}

theorem neighborhood {e : ℝ} (he : 0 < e) (s : S) (hs : s ∈ C) (x : Mix A s)
    (hx : x ∈ R.Z s) : R.U e s ∈ 𝓝 x := by
  have good := R.safe s hs x hx
  have hv : Continuous (fun y : Mix A s => hazard G C y) := by
    simp only [hazard,transition_mean]
    exact continuous_joint_mean _
  have small := (hv.tendsto x).eventually
    (ge_mem_nhds (show hazard G C x < e by rw [hazard_zero good.2]; exact he))
  have dev : ∀ᶠ y in 𝓝 x, ∀ i d, (play i y d).mean
      (fun z => (G.move s z).mean fun t => m t i) ≤ m s i + e := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun d => ?_
    let f := fun z => (G.move s z).mean fun t => m t i
    exact ((continuous_play_mean i f d).tendsto x).eventually
      (ge_mem_nhds ((good.1 i d).trans_lt (add_lt_add_right he _)))
  exact small.and (dev.and (R.localTest s hs x hx))

variable [∀ s i, Nonempty (A s i)]
variable (r : S)

/-- Perturbation of the response scores at the current shortfall rates. -/
def shift (n : ℕ) (X : Table A) (s : S) (i : I) (d : A s i) :=
  (play i (R.tilt s (X s) i) d).mean
    (adjustment G c m s i (rate G C r c n X i))

theorem shift_cont (hm : Converges G m) (n : ℕ) (s : S) (i : I) (d : A s i) :
    Continuous (fun X => R.shift r n X s i d) := by
  unfold shift Law.mean
  refine continuous_finsetSum univ fun z _ => Continuous.mul ?_ ?_
  · let t := fun X : Table A => Function.update (R.tilt s (X s) i) i (pointMass d)
    have ht : Continuous t :=
      ((R.continuous s i).comp (continuous_apply s)).update i continuous_const
    change Continuous (fun X => ∏ j, (t X j).mass (z j))
    exact continuous_finsetProd _ fun j _ =>
      (continuous_mass _).comp ((continuous_apply j).comp ht)
  · unfold adjustment Law.mean
    refine Continuous.add (continuous_finsetSum _ fun t _ => continuous_const.mul ?_)
      ((rate_cont _ _ _ _ _ _).mul continuous_const)
    exact (bias_cont G m hm i t).comp (rate_cont _ _ _ _ _ _)

/-- Optimal response conditions for the perturbed table. -/
def Optimal (n : ℕ) (X : Table A) (s : S) :=
  ∀ i, Best (X s i) (fun d => R.g s (X s) i d + R.shift r n X s i d)

theorem near {n : ℕ} {X : Table A} {s : S} (ho : R.Optimal r n X s)
    (hsmall : ∀ i d, |R.shift r n X s i d| ≤ R.a / 2) :
    Near (R.g s) (X s) R.a := by
  intro i d hd u
  linarith only [ho i d hd u,(abs_le.mp (hsmall i d)).2,(abs_le.mp (hsmall i u)).1]

theorem fixed (hm : Converges G m) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∃ X : Table A, ∀ s ∈ C,
      X s ∈ R.U e s ∧ R.Optimal r n X s ∧ Near (R.g s) (X s) R.a := by
  obtain ⟨η,hη,ok⟩ := R.stable (R.U e) (R.neighborhood he)
  let u := min η (R.a / 2)
  have hu : 0 < u := lt_min hη (half_pos R.apos)
  filter_upwards [adjustment_small G C r c m hm R.bounded (half_pos hu)] with n hn
  have hs (X : Table A) (s : S) (i : I) (d : A s i) : |R.shift r n X s i d| ≤ u :=
    (Law.bound _ (hn X s i)).trans_eq (mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0))
  obtain ⟨X,hX⟩ := ok (R.shift r n) (R.shift_cont r hm n)
    (fun X s i d => (hs X s i d).trans (min_le_left _ _))
  exact ⟨X,fun s h => ⟨(hX s h).1,(hX s h).2,R.near r (hX s h).2
    (fun i d => (hs X s i d).trans (min_le_right _ _))⟩⟩

theorem corrected (hm : Converges G m) {n : ℕ} {X : Table A} {s : S} (hs : s ∈ C)
    (ho : R.Optimal r n X s) (i : I) :
    (1+rate G C r c n X i) * bias G m i (rate G C r c n X i) s ≤
      (X s i).mean (R.g s (X s) i) + (joint (R.tilt s (X s) i)).mean
      (adjustment G c m s i (rate G C r c n X i)) := by
  obtain ⟨d,hd⟩ := comparison G c m hm s (R.common s hs) i _
    (rate_nonneg G C r c n X i) (R.tilt s (X s) i)
  refine hd.trans ((add_le_add_left (R.dominates s hs (X s) i d) _).trans ?_)
  rw [disintegrate i,R.own s hs (X s) i, ← Law.add]
  exact (best_iff _ _).mp (ho i) d

end Rows
end

/-! Localize the fixed-cutoff tests before perturbing. At a bottom
component the support rectangle criterion bounds its total escape
probability by a fixed multiple of the original hazard. -/
section
open Finset Filter Topology Discounted Game.Occupation Index

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C B : Finset S}

/-- Chance of exit given a pure joint action. -/
def Esc (G : Game A) (C : Finset S) (s : S) (z : Joint A s) :=
  (G.move s z).mean (outside C)

open Classical in
omit [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)] in
theorem esc_nonneg (s : S) (z : Joint A s) : 0 ≤ Esc G C s z :=
  Law.nonneg _ fun t => by unfold outside; split <;> norm_num

omit [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)] in
theorem esc_pos (s : S) (z : Joint A s) :
    0 < Esc G C s z ↔ ∃ t, 0 < (G.move s z).mass t ∧ t ∉ C := by
  classical
  constructor
  · intro h
    by_contra! h'
    have hz : Esc G C s z = 0 :=
      (Law.congr_support _ fun t ht => ite_eq_left (h' t ht)).trans (Law.const _ _)
    exact h.ne' hz
  rintro ⟨t,ht,hn⟩
  have h := single_le_sum (f := fun u => (G.move s z).mass u * outside C u)
    (fun u _ => mul_nonneg ((G.move s z).pos _) (show 0 ≤ outside C u by
      unfold outside; split <;> norm_num)) (mem_univ t)
  exact lt_of_lt_of_le (by simpa [outside,hn] using ht) h

/-- Array of the marginal action probabilities. -/
def raw {s : S} (x : Mix A s) : ExitRatio.Marginals (A s) := fun i => (x i).mass

omit [Fintype S] [Fintype I] [DecidableEq I] in
theorem raw_cont {s : S} : Continuous (raw (A := A) (s := s)) :=
  continuous_pi fun i => continuous_pi fun d => (continuous_mass d).comp (continuous_apply i)

omit [Fintype S] [Fintype I] [DecidableEq I] in
theorem raw_box {s : S} (x : Mix A s) : ExitRatio.InBox (raw x) :=
  fun i a => ⟨(x i).pos a,mass_le_one _ _⟩

theorem hazard_prob (s : S) (x : Mix A s) :
    hazard G C x = ExitRatio.prob (Esc G C s) (raw x) :=
  transition_mean _ _

theorem hazard_mono (sub : B ⊆ C) (s : S) (x : Mix A s) :
    hazard G C x ≤ hazard G B x := by
  refine Law.mono _ fun t => ?_
  unfold outside
  by_cases hb : t ∈ B
  · simp [hb,sub hb]
  simp only [hb,↓reduceIte]
  split <;> norm_num

namespace Family
variable (F : Family G m c C)

/-- The graph uses the actual zero sets, including their support enlargements. -/
def edge (s t : S) : Prop :=
  s ∈ C ∧ t ∈ C ∧ ∃ x ∈ F.Z s, ∃ a : Joint A s, 0 < (G.move s a).mass t ∧
    ∀ z : Joint A s, (∀ i, 0 < (x i).mass (z i) ∨ z i = a i) →
      ∀ u, 0 < (G.move s z).mass u → u ∈ C

theorem bottom (hc : C.Nonempty) : ∃ B, FiniteGraph.BottomIn F.edge C B :=
  FiniteGraph.exists_bottomIn F.edge (fun _ _ h => h.2.1) hc

variable (hB : FiniteGraph.BottomIn F.edge C B)
include hB

theorem rectangle (s : S) (hs : s ∈ B) (x : Mix A s) (hx : x ∈ F.Z s) :
    ExitRatio.Rectangle (Esc G B s) (Esc G C s) (raw x) := by
  intro a ha
  obtain ⟨t,ht,hn⟩ := (esc_pos _ _).mp ha
  by_contra! h
  have stay (z : Joint A s) (hz : ∀ i, 0 < (x i).mass (z i) ∨ z i = a i)
      (u : S) (hu : 0 < (G.move s z).mass u) : u ∈ C := by
    by_contra notin
    have bad := h z ((esc_pos _ _).mpr ⟨u,hu,notin⟩)
    obtain ⟨i,hi,hl⟩ := bad
    exact (hz i).elim (fun p => p.not_ge hl) hi
  have hc := stay a (fun _ => Or.inr rfl) t ht
  exact hn (hB.2.2.1 s hs t ⟨hB.2.1 hs,hc,x,hx,a,ht,stay⟩)

theorem ratios (compact : ∀ s ∈ C, IsCompact (F.Z s)) :
    ∃ k : ℝ, 0 < k ∧ ∀ s ∈ B, ∀ x ∈ F.Z s, ∀ᶠ y in 𝓝 x,
      hazard G B y ≤ k * hazard G C y := by
  have local' (s : S) : ∃ k : ℝ, 0 ≤ k ∧
      (s ∈ B → ∀ x ∈ F.Z s, ∀ᶠ y in 𝓝 x, hazard G B y ≤ k * hazard G C y) := by
    by_cases hs : s ∈ B
    · have h := (compact s (hB.2.1 hs)).image raw_cont
      obtain ⟨k,hk,h'⟩ := ExitRatio.uniform_ratio (f := Esc G B s) (g := Esc G C s)
        h (esc_nonneg s) (by
          rintro _ ⟨x,hx,rfl⟩
          exact F.rectangle hB s hs x hx)
      refine ⟨k,hk,?_⟩
      intro _ x hx
      filter_upwards [(raw_cont.tendsto x).eventually (h' (raw x) ⟨x,hx,rfl⟩)] with y hy
      rw [hazard_prob,hazard_prob]
      exact hy (raw_box y)
    exact ⟨0,le_rfl,fun h => (hs h).elim⟩
  choose k hk ok using local'
  have sk := sum_nonneg (s := univ) (fun s _ => hk s)
  refine ⟨(∑ s, k s) + 1,by positivity,?_⟩
  intro s hs x hx
  filter_upwards [ok s hs x hx] with y hy
  exact hy.trans (mul_le_mul_of_nonneg_right
    ((single_le_sum (f := k) (fun t _ => hk t) (mem_univ s)).trans
      (le_add_of_nonneg_right zero_le_one)) (hazard_nonneg _))

theorem connected : ∀ s ∈ B, ∀ t ∈ B, Relation.ReflTransGen (SafeEdge G m B) s t := by
  intro s hs t ht
  have move (u v : S) (hu : u ∈ B) (e : F.edge u v) : SafeEdge G m B u v := by
    have hv := hB.2.2.1 u hu v e
    obtain ⟨hc,_,x,hx,a,ha,stay⟩ := e
    have safe (z : Joint A u) (hz : ∀ i, 0 < (x i).mass (z i) ∨ z i = a i)
        (y : S) (hy : 0 < (G.move u z).mass y) : y ∈ B := by
      have hh (q : Joint A u) (hq : ∀ i, 0 < (x i).mass (q i) ∨ q i = z i) :
          ∀ y, 0 < (G.move u q).mass y → y ∈ C := by
        apply stay
        intro i
        rcases hq i with h | h
        · exact Or.inl h
        rw [h]
        exact hz i
      exact hB.2.2.1 u hu y ⟨hc,stay z hz y hy,x,hx,z,hy,hh⟩
    have good : Good G m B 0 u x := by
      refine ⟨(F.safe u hc _ hx).1,?_⟩
      intro y hy
      by_contra hn
      have zero : (joint x).mean (fun z => (G.move u z).mass y) ≤
          (joint x).mean (fun _ => 0) := by
        exact Law.mono_support _ fun z hz => le_of_not_gt fun h =>
          hn (safe z (fun i => Or.inl (action_of_pos hz i)) y h)
      rw [Law.const] at zero
      exact hy.not_ge zero
    exact ⟨hu,hv,x,a,good,ha,safe⟩
  have pass (u : S) (p : Relation.ReflTransGen F.edge s u) :
      u ∈ B ∧ Relation.ReflTransGen (SafeEdge G m B) s u := by
    induction p with
    | refl => exact ⟨hs,.refl⟩
    | tail _ e ih => exact ⟨hB.2.2.1 _ ih.1 _ e,ih.2.tail (move _ _ ih.1 e)⟩
  exact (pass t (hB.2.2.2 s hs t ht)).2

theorem restrict_stable (stable : Robust C F.g F.Z) : Robust B F.g F.Z := by
  classical
  intro U hu
  let V (s : S) : Set (Mix A s) := if s ∈ B then U s else Set.univ
  have hv (s : S) (_ : s ∈ C) (x : Mix A s) (hx : x ∈ F.Z s) : V s ∈ 𝓝 x := by
    unfold V
    split
    · next hs => exact hu s hs x hx
    exact univ_mem
  obtain ⟨η,hη,ok⟩ := stable V hv
  refine ⟨η,hη,?_⟩
  intro Δ hc hd
  obtain ⟨X,hX⟩ := ok Δ hc hd
  exact ⟨X,fun s hs => ⟨by simpa [V,hs] using (hX s (hB.2.1 hs)).1,
    (hX s (hB.2.1 hs)).2⟩⟩

theorem rows (stable : Robust C F.g F.Z) (compact : ∀ s ∈ C, IsCompact (F.Z s)) :
    Nonempty (Rows G m c B) := by
  obtain ⟨k,hk,h⟩ := F.ratios hB compact
  have safe (s : S) (hs : s ∈ B) (x : Mix A s) (hx : x ∈ F.Z s) : Good G m B 0 s x := by
    have good := F.safe s (hB.2.1 hs) x hx
    refine ⟨good.1,hazard_closed ?_⟩
    have bound := (h s hs x hx).self_of_nhds
    rwa [hazard_zero good.2,mul_zero] at bound
  refine ⟨{
    common := fun s hs => F.common s (hB.2.1 hs)
    bounded := F.bounded
    g := F.g
    Z := F.Z
    safe := safe
    stable := F.restrict_stable hB stable
    connect := F.connected hB
    tilt := F.tilt
    continuous := F.continuous
    own := fun s hs => F.own s (hB.2.1 hs)
    dominates := fun s hs => F.dominates s (hB.2.1 hs)
    l := F.l
    pos := F.pos
    d := F.d / k
    dpos := div_pos F.dpos hk
    a := F.a
    apos := F.apos
    K := F.K
    nonneg := F.nonneg
    localTest := ?_
  }⟩
  intro s hs x hx
  filter_upwards [F.localTest s (hB.2.1 hs) x hx,h s hs x hx] with y hy hb
  constructor
  · intro i f Y hY hf
    exact (hy.1 i f Y hY hf).trans (mul_le_mul_of_nonneg_left
      (hazard_mono hB.2.1 s y) (mul_nonneg F.nonneg hY))
  · intro near
    refine (hy.2 near).trans ?_
    have ratio := mul_le_mul_of_nonneg_left hb (div_pos F.dpos hk).le
    rw [← mul_assoc,div_mul_cancel₀ _ hk.ne'] at ratio
    linarith only [ratio]

end Family
end

end MathEconLib.GameTheory.Stochastic.Game.Top
end
