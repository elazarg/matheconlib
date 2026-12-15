/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Continuation
public import MathEconLib.Probability.Detection

/-!
# Punishments, conditional offers and the cost of a promise

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Filter
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

/-- A separate punishment profile may be chosen at each public state and
for each identified player. The horizon cutoff is independent of the deviation. -/
def Cap (G : Game A) (m : S → I → ℝ) : Prop :=
  ∀ (s : S) (i : I) (e : ℝ), 0 < e → ∃ σ : Profile A, ∀ᶠ n : ℕ in atTop,
    ∀ τ, Deviation σ τ i → avg (G.stream s τ i) n ≤ m s i + e

/-- Payoffs attainable against any fixed opposing profile up to arbitrary error. -/
def Floor (G : Game A) (m : S → I → ℝ) : Prop :=
  ∀ (s : S) (i : I) (e : ℝ), 0 < e → ∀ σ : Profile A, ∃ τ, Deviation σ τ i ∧
    ∀ᶠ n : ℕ in atTop, m s i - e ≤ avg (G.stream s τ i) n

theorem Floor.le_target {G : Game A} {m : S → I → ℝ} (h : G.Floor m)
    {s : S} {v : I → ℝ} (hv : ∀ e : ℝ, 0 < e → G.Anchor s v e) (i : I) :
    m s i ≤ v i := by
  by_contra! hgt
  let e := (m s i - v i) / 3
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨σ, N, _, hσ⟩ := hv e he
  obtain ⟨τ, hd, hτ⟩ := h s i e he σ
  obtain ⟨n, hn, hl⟩ := ((eventually_ge_atTop N).and hτ).exists
  have hu := (hσ n hn i).2 τ hd
  dsimp [e] at hl hu
  linarith

end MathEconLib.GameTheory.Stochastic.Game
end

/-! Composition of a public test through a simultaneous stage and its
random successor. The selector can be chosen after the entire tree is built. -/

noncomputable section
namespace MathEconLib.GameTheory.Stochastic
open Finset Detection Discounted

namespace Game
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable (A : S → I → Type) [∀ s i, Fintype (A s i)]

/-- Public observation of a state or a player's action. -/
abbrev Symbol := S ⊕ (Σ s, Σ i, A s i)
/-- Finite test on public observations. -/
abbrev Test := Tree I (Symbol A)
/-- Rule assigning a suspected deviator to an observed path. -/
abbrev Judge := List (Symbol A) → I
/-- Sampling rule indexed by the public observations. -/
abbrev Sampling := List (Symbol A) → Law (Symbol A)

variable {A} (G : Game A) {s : S}

/-- Expectation over the joint action and successor state. -/
def forecast (x : Mix A s) (f : Joint A s → S → ℝ) : ℝ :=
  (joint x).mean fun a => (G.move s a).mean (f a)

omit [Fintype S] in
theorem reveal_joint (x : Mix A s) (f : Joint A s → ℝ)
    (js : List I) (hn : js.Nodup) (hall : ∀ j, j ∈ js) (a : Joint A s) :
    reveal x f js a = (joint x).mean f := by
  have hu : js.toFinset = univ := by ext j; simp [hall]
  rw [reveal_partial _ _ js hn]
  simp [hall, hu, Law.mean, joint_mass]

variable [∀ t i, Nonempty (A t i)]

/-- The probability and the loss under *any* continuation resampling law
are both propagated by conditional expectation. Only the deviating player's
first marginal is changed. -/
theorem stage_tree (x : Mix A s) (T : Joint A s → S → Test A) :
    ∃ R : Test A, R.prob = G.forecast x (fun a t => (T a t).prob) ∧
      ∀ b : Judge A, ∃ c : Joint A s → S → Judge A,
        ∀ (i : I) (y : Mix A s), (∀ j, j ≠ i → y j = x j) →
        ∀ ν : Joint A s → S → Sampling A, ∃ μ : Sampling A,
          R.loss b i μ = G.forecast y (fun a t => (T a t).loss (c a t) i (ν a t)) := by
  let emit : ∀ j, A s j → Symbol A := fun j d => .inr ⟨s,j,d⟩
  let read := fun j => Function.invFun (emit j)
  have he (j) (d) : read j (emit j d) = d := by
    apply Function.leftInverse_invFun
    exact Sum.inr_injective.comp (sigma_mk_injective.comp sigma_mk_injective)
  let send : S → Symbol A := Sum.inl
  let back : Symbol A → S := Sum.elim id (fun _ => s)
  have hs (t) : back (send t) = t := rfl
  let U : Joint A s → Test A :=
    fun a => .node none (Tree.encode send (G.move s a)) (fun z => T a (back z))
  let js : List I := univ.toList
  have hn : js.Nodup := nodup_toList _
  have hall (j : I) : j ∈ js := by simp [js]
  let a₀ : Joint A s := fun j => Classical.ofNonempty
  have hagree (d : Joint A s) (j : I) (hj : j ∉ js) : a₀ j = d j := (hj (hall j)).elim
  refine ⟨Tree.block emit read x U js a₀, ?_, ?_⟩
  · rw [Tree.block_prob emit read he, reveal_joint x _ _ hn hall]
    simp only [U, Tree.prob, Tree.encode_mean, hs, forecast]
  intro b
  refine ⟨fun a t xs => b (js.map (fun j => emit j (a j)) ++ send t :: xs), ?_⟩
  intro i y hy ν
  let future : Joint A s → Sampling A := fun a xs =>
    match xs with
    | [] => Tree.encode send (G.move s a)
    | z :: zs => ν a (back z) zs
  refine ⟨Tree.blockPlan emit read y future js a₀, ?_⟩
  unfold Tree.loss
  rw [Tree.block_expect emit read he _ _ _ hy _ _ _ hn, reveal_joint y _ _ hn hall]
  simp only [Tree.block_event emit read he _ _ js a₀ _ (hagree _)]
  simp only [U, Tree.expect, Tree.draw, reduceCtorEq, ↓reduceIte,
    Tree.encode_mean, future, Tree.event, hs, forecast]

end Game
end MathEconLib.GameTheory.Stochastic
end

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Filter Finset Detection Discounted

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

/-!
The comparisons at the root of a finite test. A single prescribed profile
works at all sufficiently long horizons. Its choice may depend on the
selector. Only the auxiliary resampling law may depend on the deviation
and the actual horizon.
-/
section
variable (G : Game A)

/-- Penalty scale for abandoning an offered plan. -/
def penalty : ℝ := 2 * G.B + 6

omit [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)] in
theorem penalty_pos : 0 < G.penalty := by
  unfold penalty
  linarith [G.nonneg]

/-- Approximate implementation of a promise monitored by a public test. -/
def Offer (s : S) (u : I → ℝ) (e : ℝ) (T : Test A) : Prop :=
  ∀ b : Judge A, ∃ σ : Profile A, ∀ᶠ n : ℕ in atTop, ∀ i,
    u i - e - G.penalty * T.prob ≤ avg (G.stream s σ i) n ∧
    ∀ τ, Deviation σ τ i → ∃ ν : Sampling A,
      avg (G.stream s τ i) n ≤ u i + e + G.penalty * T.loss b i ν

variable {G} {s : S} {u w : I → ℝ} {e f : ℝ} {T : Test A}

theorem Offer.shift (h : G.Offer s u e T) (hw : ∀ i, |w i - u i| + e ≤ f) :
    G.Offer s w f T := by
  intro b
  obtain ⟨σ, ok⟩ := h b
  refine ⟨σ, ?_⟩
  filter_upwards [ok] with n hn i
  obtain ⟨hl, hh⟩ := hn i
  have ha := hw i
  refine ⟨by linarith only [hl, ha, le_abs_self (w i - u i)], ?_⟩
  intro τ hd
  obtain ⟨ν, hu⟩ := hh τ hd
  exact ⟨ν, by linarith only [hu, ha, neg_le_abs (w i - u i)]⟩

/-- Default sampling rule for an inactive test. -/
def idle (A : S → I → Type) [∀ s i, Fintype (A s i)] (s : S) : Sampling A :=
  fun _ => pointMass (.inl s)

theorem Anchor.offer (h : G.Anchor s u e) : G.Offer s u e (.leaf false) := by
  intro b
  obtain ⟨σ, N, _, ok⟩ := h
  refine ⟨σ, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn i
  obtain ⟨hl, hu⟩ := ok n hn i
  refine ⟨by simpa [Tree.prob, sub_le_iff_le_add] using hl, fun τ hd => ⟨idle A s, ?_⟩⟩
  simpa [Tree.loss, Tree.expect, Tree.event] using hu τ hd

theorem Cap.stop {m : S → I → ℝ} (h : G.Cap m) {ξ : ℝ} (hξ : 0 < ξ)
    (he : 0 ≤ e) (hw : ∀ i, |u i| ≤ G.B + 5)
    (hm : ∀ i, m s i + ξ ≤ u i + e) :
    G.Offer s u e (.leaf true) := by
  intro b
  obtain ⟨σ, ok⟩ := h s (b []) ξ hξ
  refine ⟨σ, ?_⟩
  filter_upwards [ok, eventually_gt_atTop 0] with n hn pn i
  obtain ⟨hl, hu⟩ := abs_le.mp (hw i)
  constructor
  · have hb := (abs_le.mp (avg_bound (G.stream_bound s σ i) pn)).1
    simp only [Tree.prob, ↓reduceIte, mul_one, penalty]
    linarith
  intro τ hd
  refine ⟨idle A s, ?_⟩
  by_cases eq : b [] = i
  · subst i
    simpa [Tree.loss, Tree.expect, Tree.event] using (hn τ hd).trans (hm (b []))
  · have hb := (abs_le.mp (avg_bound (G.stream_bound s τ i) pn)).2
    simp [Tree.loss, Tree.expect, Tree.event, eq, penalty]
    linarith

variable [Nonempty I]

/-- Payoff error allowance as a function of the alarm probability. -/
def err (G : Game A) (p : ℝ) : ℝ :=
  G.penalty * (p + Real.sqrt (((Fintype.card I : ℝ) - 1) * p))

theorem Offer.anchor (h : G.Offer s u e T) :
    ∃ v, (∀ i, |v i| ≤ G.B) ∧ G.Anchor s v (2*e + G.err T.prob) := by
  obtain ⟨b, hb⟩ := T.exists_selector
  obtain ⟨σ, ok⟩ := h b
  obtain ⟨N, pn⟩ := eventually_atTop.mp (ok.and (eventually_gt_atTop 0))
  refine ⟨fun i => avg (G.stream s σ i) N,
    fun i => avg_bound (G.stream_bound s σ i) (pn _ le_rfl).2,
    σ, N, (pn _ le_rfl).2, ?_⟩
  have upper (n) (hn : N ≤ n) (i) (τ) (hd : Deviation σ τ i) :
      avg (G.stream s τ i) n ≤ u i + e +
        G.penalty * Real.sqrt (((Fintype.card I : ℝ) - 1) * T.prob) := by
    obtain ⟨ν, hu⟩ := ((pn n hn).1 i).2 τ hd
    exact hu.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hb i ν)
      G.penalty_pos.le) _)
  intro n hn i
  unfold err
  constructor
  · linarith only [upper N le_rfl i σ (fun _ _ => rfl), ((pn n hn).1 i).1]
  intro τ hd
  linarith only [upper n hn i τ hd, ((pn N le_rfl).1 i).1]
end

/-! Composition lemma for continuation payoffs. Unsupported actions are
punished from the actual successor state, including solved states. -/
section
variable (G : Game A) {s : S}

theorem forecast_add (x : Mix A s) (f g : Joint A s → S → ℝ) :
    G.forecast x (fun a t => f a t + g a t) = G.forecast x f + G.forecast x g := by
  simp only [forecast, Law.add]
theorem forecast_sub (x : Mix A s) (f g : Joint A s → S → ℝ) :
    G.forecast x (fun a t => f a t - g a t) = G.forecast x f - G.forecast x g := by
  simp only [forecast, Law.sub]
theorem forecast_const (x : Mix A s) (c : ℝ) :
    G.forecast x (fun _ _ => c) = c := by
  simp only [forecast, Law.const]
theorem forecast_mul (x : Mix A s) (c : ℝ) (f : Joint A s → S → ℝ) :
    G.forecast x (fun a t => c * f a t) = c * G.forecast x f := by
  simp only [forecast, Law.smul]
theorem forecast_mono (x : Mix A s) {f g : Joint A s → S → ℝ}
    (h : ∀ a, 0 < (joint x).mass a → ∀ t, f a t ≤ g a t) :
    G.forecast x f ≤ G.forecast x g :=
  Law.mono_support _ fun a ha => (G.move s a).mono (h a ha)

theorem forecast_congr (x : Mix A s) {f g : Joint A s → S → ℝ}
    (h : ∀ a, 0 < (joint x).mass a → ∀ t, f a t = g a t) :
    G.forecast x f = G.forecast x g :=
  Law.congr_support _ fun a ha => congrArg (G.move s a).mean (funext (h a ha))

theorem future_eq (s : S) (ρ : Profile A) (i : I) (n : ℕ) :
    G.future s ρ i n = G.forecast (s := s) (fun j => ρ j [] s)
      (fun a t => avg (G.stream t (after ρ s a) i) n) := rfl

variable {G}

omit [Fintype S] in
theorem unsupported_owner (x : Mix A s) (a : Joint A s) (h : ¬ 0 < (joint x).mass a) :
    ∃ k : I, ∀ i (y : Mix A s), (∀ j, j ≠ i → y j = x j) →
      0 < (joint y).mass a → k = i := by
  have hz : (joint x).mass a = 0 := le_antisymm (le_of_not_gt h) ((joint x).pos _)
  obtain ⟨k, _, hk⟩ := prod_eq_zero_iff.mp hz
  refine ⟨k, fun i y hy hp => ?_⟩
  by_contra ne
  exact hp.ne' (prod_eq_zero (mem_univ k) (by rw [hy k ne]; exact hk))

/-- The upper comparison at a child is needed only for a player who could
have reached the observed joint action unilaterally. -/
theorem child_profiles {x : Mix A s} {a : Joint A s} {t : S} {w : I → ℝ}
    {m : S → I → ℝ} {e ξ : ℝ} {T : Test A}
    (cap : G.Cap m) (hξ : 0 < ξ)
    (hon : 0 < (joint x).mass a → G.Offer t w e T)
    (hoff : ¬ 0 < (joint x).mass a → ∀ i, m t i + ξ ≤ w i + e)
    (b : Judge A) :
    ∃ σ : Profile A, ∀ᶠ n : ℕ in atTop, ∀ i,
      (0 < (joint x).mass a →
        w i - e - G.penalty * T.prob ≤ avg (G.stream t σ i) n) ∧
      ∀ y : Mix A s, (∀ j, j ≠ i → y j = x j) → 0 < (joint y).mass a →
      ∀ τ, Deviation σ τ i → ∃ ν : Sampling A,
          avg (G.stream t τ i) n ≤ w i + e + G.penalty * T.loss b i ν := by
  by_cases ha : 0 < (joint x).mass a
  · obtain ⟨σ, ok⟩ := hon ha b
    refine ⟨σ, ?_⟩
    filter_upwards [ok] with n hn i
    exact ⟨fun _ => (hn i).1, fun _ _ _ => (hn i).2⟩
  obtain ⟨k, hk⟩ := unsupported_owner x a ha
  obtain ⟨σ, ok⟩ := cap t k ξ hξ
  refine ⟨σ, ?_⟩
  filter_upwards [ok] with n hn i
  refine ⟨fun h => (ha h).elim, ?_⟩
  intro y hy hp τ hd
  have eq := hk i y hy hp
  subst i
  exact ⟨idle A t, (hn τ hd).trans ((hoff ha k).trans (le_add_of_nonneg_right
    (mul_nonneg G.penalty_pos.le (T.loss_nonneg _ _ _))))⟩

private theorem next_eventually {P : ℕ → Prop} (h : ∀ᶠ n : ℕ in atTop, P (n + 1)) :
    ∀ᶠ n : ℕ in atTop, P n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_gt_atTop N] with n hn
  cases n with
  | zero => omega
  | succ k => exact hN k (by omega)

variable [∀ t i, Nonempty (A t i)]

/-- A common test for all selector-dependent strategies. There is no
dependence of the test on the precision lost on the first stage. -/
theorem offer_join {x : Mix A s} {m : S → I → ℝ} (cap : G.Cap m)
    (W : Joint A s → S → I → ℝ) (Y : I → ℝ) (T : Joint A s → S → Test A)
    {e ξ : ℝ} (hξ : 0 < ξ)
    (hon : ∀ a, 0 < (joint x).mass a → ∀ t, G.Offer t (W a t) e (T a t))
    (hoff : ∀ a, ¬ 0 < (joint x).mass a → ∀ t i, m t i + ξ ≤ W a t i + e)
    (hme : ∀ i, G.forecast x (fun a t => W a t i) = Y i)
    (hbest : ∀ i (d : A s i), G.forecast (Function.update x i (pointMass d))
      (fun a t => W a t i) ≤ Y i) :
    ∃ R : Test A, R.prob = G.forecast x (fun a t => (T a t).prob) ∧
      G.Offer s Y (e + ξ) R := by
  obtain ⟨R, hp, pick⟩ := G.stage_tree x T
  refine ⟨R, hp, fun b => ?_⟩
  obtain ⟨c, hc⟩ := pick b
  choose F hF using fun a t => child_profiles (G := G) (x := x) (a := a)
    (w := W a t) (T := T a t) (t := t) (e := e) cap hξ
    (fun ha => hon a ha t) (fun ha => hoff a ha t) (c a t)
  obtain ⟨σ, hσ, ht⟩ := assemble x F
  refine ⟨σ, next_eventually ?_⟩
  filter_upwards [eventually_all.mpr (fun a => eventually_all.mpr (hF a)),
    G.future_close hξ] with n hn close i
  constructor
  · have low : Y i - e - G.penalty * R.prob ≤ G.future s σ i n := by
      rw [future_eq]
      have eq : (fun j => σ j [] s) = x := funext hσ
      rw [eq, hp, ← hme i]
      have h := G.forecast_mono x
        (f := fun a t => W a t i - e - G.penalty * (T a t).prob)
        (g := fun a t => avg (G.stream t (after σ s a) i) n)
        (fun a ha t => by
          rw [ht, G.continuation_eq]
          exact (hn a t i).1 ha)
      simpa only [forecast_sub, forecast_const, forecast_mul] using h
    linarith only [low, (abs_le.mp (close s σ i)).1]
  intro τ hd
  let y : Mix A s := fun j => τ j [] s
  have hy : ∀ j, j ≠ i → y j = x j := by
    intro j hj
    unfold y
    rw [hd j hj, hσ]
  have next (a : Joint A s) (t : S) :
      ∃ ν : Sampling A, 0 < (joint y).mass a →
        avg (G.stream t (after τ s a) i) n ≤ W a t i + e +
          G.penalty * (T a t).loss (c a t) i ν := by
    by_cases ha : 0 < (joint y).mass a
    · have hdev := dev_after hd s a
      rw [ht] at hdev
      obtain ⟨ρ, hρ, eq⟩ := G.continuation_dev (F a) hdev t
      obtain ⟨ν, ok⟩ := (hn a t i).2 y hy ha ρ hρ
      exact ⟨ν, fun _ => by rw [eq]; exact ok⟩
    exact ⟨idle A s, fun h => (ha h).elim⟩
  choose ν hν using next
  obtain ⟨μ, hμ⟩ := hc i y hy ν
  refine ⟨μ, ?_⟩
  have hu := G.forecast_mono y
    (f := fun a t => avg (G.stream t (after τ s a) i) n)
    (g := fun a t => W a t i + e + G.penalty * (T a t).loss (c a t) i (ν a t))
    (fun a ha t => hν a t ha)
  rw [forecast_add, forecast_add, forecast_const, forecast_mul, ← hμ] at hu
  have bd : G.forecast y (fun a t => W a t i) ≤ Y i :=
    mixed_le i hy (f := fun a => (G.move s a).mean (fun t => W a t i)) (hbest i)
  have hc' : avg (G.stream s τ i) (n + 1) - G.forecast y
      (fun a t => avg (G.stream t (after τ s a) i) n) ≤ ξ :=
    (abs_le.mp (close s τ i)).2
  linarith only [hu, bd, hc']
end

end MathEconLib.GameTheory.Stochastic.Game
end

/-!
Cost of an initial payoff quote. The stop probability is charged under
the prescription. The inductive invariant is the guarantee obtainable
at every larger tolerance, which avoids recording accumulated errors at
off-path histories.
-/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic
open Filter Finset Detection Topology

namespace Game
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A)

/-- A quote at cost d permits a tree with probability at most d/δ
for every tolerance δ in (d,1]. -/
def HasCost (η : ℝ) (s : S) (u : I → ℝ) (d : ℝ) : Prop :=
  0 ≤ d ∧ ∀ δ : ℝ, d < δ → δ ≤ 1 → ∀ ξ : ℝ, 0 < ξ →
    ∃ T : Test A, δ * T.prob ≤ d ∧ G.Offer s u (δ + 7 * η + ξ) T

/-- Infimum cost of offering the proposed payoff. -/
def cost (η : ℝ) (s : S) (u : I → ℝ) : ℝ := sInf {d | G.HasCost η s u d}

theorem cost_set_nonempty (η : ℝ) (s : S) (u : I → ℝ) :
    {d | G.HasCost η s u d}.Nonempty :=
  ⟨1, zero_le_one, fun _ h h' => (not_lt.mpr h' h).elim⟩

theorem cost_nonneg (η : ℝ) (s : S) (u : I → ℝ) : 0 ≤ G.cost η s u :=
  le_csInf (G.cost_set_nonempty η s u) (fun _ hd => hd.1)

theorem cost_approx (η : ℝ) (s : S) (u : I → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ d, G.HasCost η s u d ∧ d < G.cost η s u + r :=
  exists_lt_of_csInf_lt (G.cost_set_nonempty η s u) (lt_add_of_pos_right _ hr)

variable {G} {s : S} {η d : ℝ} {u : I → ℝ}

theorem HasCost.bound (h : G.HasCost η s u d) : G.cost η s u ≤ d :=
  csInf_le (show BddBelow {d | G.HasCost η s u d} from ⟨0, fun _ ha => ha.1⟩) h

theorem HasCost.shift (h : G.HasCost η s u d) (v : I → ℝ) :
    G.HasCost η s v (d + dist v u) := by
  refine ⟨add_nonneg h.1 dist_nonneg, ?_⟩
  intro δ hd hδ ξ hξ
  obtain ⟨T, hp, ok⟩ := h.2 (δ - dist v u) (by linarith)
    (by linarith [dist_nonneg (x := v) (y := u)]) ξ hξ
  refine ⟨T, ?_, ok.shift ?_⟩
  · linarith only [hp, mul_le_mul_of_nonneg_left T.prob_le_one
      (show 0 ≤ dist v u from dist_nonneg)]
  intro i
  have hi := dist_le_pi_dist v u i
  rw [Real.dist_eq] at hi
  linarith

variable (G)
theorem cost_dist (η : ℝ) (s : S) (u v : I → ℝ) :
    G.cost η s v ≤ G.cost η s u + dist v u := by
  apply le_of_forall_pos_le_add
  intro r hr
  obtain ⟨d, hc, hd⟩ := G.cost_approx η s u hr
  linarith only [(hc.shift v).bound, hd]

theorem cost_lipschitz (η : ℝ) (s : S) : LipschitzWith 1 (G.cost η s) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  have h := G.cost_dist η s u v
  rw [dist_comm] at h
  exact abs_le.mpr ⟨by linarith only [h], by linarith only [G.cost_dist η s v u]⟩

theorem cost_le_one (η : ℝ) (s : S) (u : I → ℝ) : G.cost η s u ≤ 1 :=
  HasCost.bound ⟨zero_le_one, fun _ h h' => (not_lt.mpr h' h).elim⟩

variable [Nonempty I]
omit [DecidableEq I] [∀ s i, Fintype (A s i)] in
theorem err_mono : Monotone G.err := by
  have hi : 0 ≤ (Fintype.card I : ℝ) - 1 := sub_nonneg.mpr (by
    exact_mod_cast Fintype.card_pos (α := I))
  intro p q hpq
  exact mul_le_mul_of_nonneg_left
    (add_le_add hpq (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hpq hi))) G.penalty_pos.le

omit [Nonempty I] [DecidableEq I] [∀ s i, Fintype (A s i)] in
theorem err_continuous : Continuous G.err := by
  unfold err
  fun_prop

theorem cost_gap_at (s : S) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ¬ G.Statewise s → ∀ η, η ≤ δ → ∀ u, δ^2 ≤ G.cost η s u := by
  by_cases solved : G.Statewise s
  · exact Eventually.of_forall fun _ h => (h solved).elim
  unfold Statewise at solved
  push Not at solved
  obtain ⟨e, he, bad⟩ := solved
  let L : ℝ → ℝ := fun δ => 2 * (δ + 7 * δ + δ) + G.err δ
  have lim : Tendsto L (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous L := by
      unfold L
      exact (show Continuous (fun δ : ℝ => 2 * (δ + 7 * δ + δ)) by fun_prop).add G.err_continuous
    have hz : L 0 = 0 := by simp [L, err]
    simpa only [hz] using (show Tendsto L (𝓝[>] 0) (𝓝 (L 0)) from hc.continuousWithinAt)
  filter_upwards [lim.eventually (gt_mem_nhds he), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with δ hL hp hδ _ η hη u
  change 0 < δ at hp
  change δ < 1 at hδ
  change L δ < e at hL
  apply le_csInf (G.cost_set_nonempty η s u)
  intro d hd
  by_contra! hsmall
  have hdδ : d < δ := by nlinarith
  obtain ⟨T, ht, ok⟩ := hd.2 δ hdδ hδ.le δ hp
  have hprob : T.prob ≤ δ := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [ht, hsmall]
  obtain ⟨v, bv, σ, N, pn, works⟩ := ok.anchor
  have hle : 2 * (δ + 7 * η + δ) + G.err T.prob ≤ e := by
    dsimp [L] at hL
    linarith only [hη, hL, G.err_mono hprob]
  refine bad v bv ⟨σ, N, pn, fun n hn i => ?_⟩
  obtain ⟨hl, hh⟩ := works n hn i
  exact ⟨hl.trans (by linarith), fun τ hd' => (hh τ hd').trans (by linarith)⟩

/-- All unsolved states share the same lower bound, even for quotes
outside the payoff boxes. -/
theorem cost_gap :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ s, ¬ G.Statewise s → ∀ η, η ≤ δ →
      ∀ u, δ^2 ≤ G.cost η s u := by
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < 1 ∧
      ∀ s, ¬ G.Statewise s → ∀ η, η ≤ δ → ∀ u, δ^2 ≤ G.cost η s u := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)), eventually_all.mpr G.cost_gap_at]
        with δ hp hl hδ
    exact ⟨hp, hl, hδ⟩
  exact h.exists

end Game
end MathEconLib.GameTheory.Stochastic
end

/-! The dynamic inequality for the cost. The next quote may depend on
the entire public outcome. A common shift of all active quotes cancels
from comparisons between supported actions. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Filter Finset Detection Discounted
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A) {s : S}

/-- A label meets the enlarged reward bounds at an unresolved state.
At a solved state it is a fixed solution. -/
def Label (m : S → I → ℝ) (η : ℝ) (s : S) (w : I → ℝ) : Prop :=
  (G.Statewise s → ∀ e : ℝ, 0 < e → G.Anchor s w e) ∧
  (¬ G.Statewise s → ∀ i, m s i - 3 * η ≤ w i ∧ |w i| ≤ G.B + 3)

/-- The only one-stage conditions used by the dynamic inequality. -/
structure Feasible (m : S → I → ℝ) (η : ℝ) (x : Mix A s)
    (W : Joint A s → S → I → ℝ) (Y : I → ℝ) : Prop where
  label : ∀ a, 0 < (joint x).mass a → ∀ t, G.Label m η t (W a t)
  indiff : ∀ i d, 0 < (x i).mass d →
    (play i x d).mean (fun a => (G.move s a).mean (fun t => W a t i)) = Y i
  omitted : ∀ i d, (x i).mass d = 0 →
    (play i x d).mean (fun a => (G.move s a).mean (fun t => m t i)) ≤ Y i + 6 * η

/-- Potential extended by zero at solved states. -/
def live (F : S → (I → ℝ) → ℝ) (s : S) (u : I → ℝ) : ℝ :=
  if G.Statewise s then 0 else F s u

theorem live_nonneg {F : S → (I → ℝ) → ℝ} (h : ∀ t v, 0 ≤ F t v)
    (s : S) (u : I → ℝ) : 0 ≤ G.live F s u := by
  unfold live
  split
  · exact le_rfl
  · exact h s u

variable {G} {m : S → I → ℝ} {η : ℝ} {x : Mix A s}
    {W : Joint A s → S → I → ℝ} {Y : I → ℝ}

theorem Feasible.mean (h : G.Feasible m η x W Y) (i : I) :
    G.forecast x (fun a t => W a t i) = Y i := by
  rw [forecast, disintegrate i]
  exact ((x i).congr_support (g := fun _ => Y i) (h.indiff i)).trans ((x i).const _)

omit [Fintype S] in
theorem supported_play {i : I} {d : A s i} {a : Joint A s} (ha : 0 < (play i x d).mass a) :
    a i = d ∧ (0 < (joint x).mass a ↔ 0 < (x i).mass d) := by
  rw [play_mass] at ha
  have he : a i = d := by
    by_contra hn
    simp [hn] at ha
  rw [ite_eq_left he, one_mul] at ha
  refine ⟨he, ?_⟩
  change 0 < ∏ j, (x j).mass (a j) ↔ _
  rw [← mul_prod_erase _ _ (mem_univ i), he, mul_pos_iff_of_pos_right ha]

/-- At unsupported outcomes use the cap less the full common allowance.
The cap is needed only for the unique owner of an unsupported action
reachable by a unilateral deviation. -/
def shifted (m : S → I → ℝ) (η : ℝ) (x : Mix A s) (W : Joint A s → S → I → ℝ)
    (z : I → ℝ) (a : Joint A s) (t : S) (i : I) : ℝ :=
  if 0 < (joint x).mass a then W a t i + z i else m t i - 7 * η

theorem Feasible.shifted_mean (h : G.Feasible m η x W Y) (z : I → ℝ) (i : I) :
    G.forecast x (fun a t => shifted m η x W z a t i) = (Y + z) i := by
  rw [G.forecast_congr x (g := fun a t => W a t i + z i)
    (fun a ha _ => by simp [shifted, ha]), forecast_add, forecast_const, h.mean]
  rfl

theorem Feasible.shifted_best (h : G.Feasible m η x W Y)
    {z : I → ℝ} (hz : ∀ i, |z i| ≤ η) (i : I) (d : A s i) :
    G.forecast (Function.update x i (pointMass d))
      (fun a t => shifted m η x W z a t i) ≤ (Y + z) i := by
  by_cases hd : 0 < (x i).mass d
  · rw [G.forecast_congr _ (g := fun a t => W a t i + z i)
        (fun a ha _ => by
          have hp := (supported_play (x := x) (i := i) (d := d) ha).2.mpr hd
          simp [shifted, hp]), forecast_add, forecast_const]
    exact (add_le_add_left (h.indiff i d hd).le _)
  rw [G.forecast_congr _ (g := fun _ t => m t i - 7 * η)
      (fun a ha _ => by
        have hp := mt (supported_play (x := x) (i := i) (d := d) ha).2.mp hd
        simp [shifted, hp]), forecast_sub, forecast_const]
  have hb : G.forecast (Function.update x i (pointMass d))
      (fun _ t => m t i) ≤ Y i + 6 * η :=
    h.omitted i d (le_antisymm (le_of_not_gt hd) ((x i).pos d))
  rw [Pi.add_apply]
  linarith only [hb, (abs_le.mp (hz i)).1]

theorem Label.offer {u : I → ℝ} (hu : G.Label m η s u) (cap : G.Cap m)
    (hη : 0 ≤ η) (ltη : η ≤ 1) {z : I → ℝ} (hz : ∀ i, |z i| ≤ η)
    {δ ξ r : ℝ} (hδ : 0 < δ) (ltδ : δ ≤ 1) (hξ : 0 < ξ) (hr : 0 < r) :
    ∃ T : Test A, δ * T.prob ≤ G.live (G.cost η) s (u + z) + r ∧
      G.Offer s (u + z) (δ + 7 * η + ξ) T := by
  by_cases hs : G.Statewise s
  · refine ⟨.leaf false, by simpa [Tree.prob, live, hs] using hr.le,
      (hu.1 hs ξ hξ).offer.shift ?_⟩
    intro i
    rw [Pi.add_apply, add_sub_cancel_left]
    linarith only [hη, hz i, hδ]
  rw [live, ite_eq_right hs]
  obtain ⟨d, hc, hd⟩ := G.cost_approx η s (u + z) hr
  by_cases small : d < δ
  · obtain ⟨T, ht, ok⟩ := hc.2 δ small ltδ ξ hξ
    exact ⟨T, ht.trans hd.le, ok⟩
  refine ⟨.leaf true, by simp only [Tree.prob, ↓reduceIte, mul_one]; linarith,
    cap.stop hξ (by positivity) ?_ ?_⟩
  · intro i
    rw [Pi.add_apply]
    exact (abs_add_le _ _).trans (by linarith only [(hu.2 hs i).2, hz i, ltη])
  intro i
  rw [Pi.add_apply]
  linarith only [(hu.2 hs i).1, (abs_le.mp (hz i)).1, hδ, hη]

variable [∀ t i, Nonempty (A t i)]
theorem Feasible.shifted_cost (h : G.Feasible m η x W Y) (cap : G.Cap m)
    (hη : 0 ≤ η) (ltη : η ≤ 1) {z : I → ℝ} (hz : ∀ i, |z i| ≤ η) :
    G.cost η s (Y + z) ≤
      G.forecast x (fun a t => G.live (G.cost η) t (W a t + z)) := by
  let D := fun a t => G.live (G.cost η) t (W a t + z)
  have pd (a t) : 0 ≤ D a t := G.live_nonneg (G.cost_nonneg η) _ _
  apply le_of_forall_pos_le_add
  intro r hr
  apply HasCost.bound
  have p : 0 ≤ G.forecast x D :=
    Law.nonneg _ fun a => (G.move s a).nonneg (pd a)
  refine ⟨add_nonneg p hr.le, ?_⟩
  intro δ hd lδ ξ hξ
  have hδ : 0 < δ := lt_trans (add_pos_of_nonneg_of_pos p hr) hd
  let L := shifted m η x W z
  have child (a : Joint A s) (t : S) : ∃ T : Test A, δ * T.prob ≤ D a t + r ∧
      (0 < (joint x).mass a → G.Offer t (L a t) (δ + 7 * η + ξ / 2) T) := by
    by_cases ha : 0 < (joint x).mass a
    · obtain ⟨T, ht, ok⟩ := (h.label a ha t).offer cap hη ltη hz hδ lδ (half_pos hξ) hr
      have eq : L a t = W a t + z := by ext i; simp [L, shifted, ha]
      exact ⟨T, ht, fun _ => eq.symm ▸ ok⟩
    exact ⟨.leaf false, by simpa [Tree.prob] using add_nonneg (pd a t) hr.le,
      fun hp => (ha hp).elim⟩
  choose T hT using child
  obtain ⟨R, hp, ok⟩ := offer_join cap L (Y + z) T (half_pos hξ)
    (fun a ha t => (hT a t).2 ha)
    (fun a ha t i => by simp only [L, shifted, ite_eq_right ha]; linarith only [hδ])
    (h.shifted_mean z) (h.shifted_best hz)
  refine ⟨R, ?_, ?_⟩
  · rw [hp, ← forecast_mul]
    have hb := G.forecast_mono x (f := fun a t => δ * (T a t).prob)
      (g := fun a t => D a t + r) (fun a _ t => (hT a t).1)
    rw [forecast_add, forecast_const] at hb
    exact hb
  rwa [show δ + 7 * η + ξ = δ + 7 * η + ξ / 2 + ξ / 2 by ring]

end MathEconLib.GameTheory.Stochastic.Game
end
