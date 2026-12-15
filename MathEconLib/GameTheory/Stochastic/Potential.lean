/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Combinatorics.BottomComponent
public import MathEconLib.GameTheory.Stochastic.Index.Projection
public import MathEconLib.Probability.FinDist.LawIntegral
public import MathEconLib.ForMathlib.Analysis.Morse.Basic
public import MathEconLib.GameTheory.Stochastic.Occupation.Basic
public import MathEconLib.ForMathlib.Analysis.QuadraticBounds
public import MathEconLib.GameTheory.Stochastic.Discounted.Variation

/-!
# The potential inequality and the maximum principle

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

open MeasureTheory Finset
open scoped ContDiff

/-! Smoothing with a common nonnegative kernel preserves the one-stage
inequality, even if some of the successors have already been solved. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic

namespace Game
open Discounted

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A) {s : S}

theorem integral_comparison {X : Type} [MeasurableSpace X] {μ : Measure X}
    (x : Mix A s) {f : X → ℝ} {g : Joint A s → S → X → ℝ}
    (hf : Integrable f μ) (hg : ∀ a t, Integrable (g a t) μ)
    (h : ∀ z, f z ≤ G.forecast x (fun a t => g a t z)) :
    (∫ z, f z ∂μ) ≤ G.forecast x (fun a t => ∫ z, g a t z ∂μ) := by
  let k := fun a z => (G.move s a).mean (fun t => g a t z)
  have hk (a) : Integrable (k a) μ := Law.integrable_mean _ (hg a)
  have he := integral_mono hf ((joint x).integrable_mean hk) h
  rw [Law.integral_mean _ hk] at he
  simpa only [k, Law.integral_mean _ (hg _), forecast] using he

variable [∀ t i, Nonempty (A t i)]

/-- A common smooth positive subsolution at all unresolved states, before
the quadratic correction. -/
theorem smooth_cost {m : S → I → ℝ} (cap : G.Cap m) {η b : ℝ} (hη : 0 < η) (ltη : η ≤ 1)
    (hgap : ∀ t, ¬ G.Statewise t → ∀ u, b ≤ G.cost η t u) :
    ∃ U : S → (I → ℝ) → ℝ, (∀ t, ContDiff ℝ ∞ (U t)) ∧
      (∀ t, ¬ G.Statewise t → ∀ u, b ≤ U t u) ∧
      ∀ (s : S) (x : Mix A s) W Y, G.Feasible m η x W Y →
        U s Y ≤ G.forecast x (fun a t => G.live U t (W a t)) := by
  let φ : ContDiffBump (0 : I → ℝ) := ⟨η/2, η, half_pos hη, half_lt_self hη⟩
  let ψ := φ.normed volume
  let U := fun t => convolution ψ (G.cost η t) (ContinuousLinearMap.lsmul ℝ ℝ) volume
  let f := fun t u z => ψ z * G.cost η t (u - z)
  have eq (t u) : U t u = ∫ z, f t u z := by
    simp only [U, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, f]
  have hc (t) := (G.cost_lipschitz η t).continuous
  have hint (t u) : Integrable (f t u) volume :=
    (φ.continuous_normed.mul ((hc t).comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (φ.hasCompactSupport_normed.mul_right)
  refine ⟨U, fun t => φ.hasCompactSupport_normed.contDiff_convolution_left _
    φ.contDiff_normed (hc t).locallyIntegrable, ?_, ?_⟩
  · intro t ht u
    calc
      b = ∫ z, ψ z * b := by rw [integral_mul_const, φ.integral_normed, one_mul]
      _ ≤ U t u := by
        rw [eq]
        exact integral_mono (φ.integrable_normed.mul_const _) (hint t u)
          (fun z => mul_le_mul_of_nonneg_left (hgap t ht _) (φ.nonneg_normed z))
  intro t x W Y ok
  let g := fun a v z => ψ z * G.live (G.cost η) v (W a v - z)
  have hg (a v) : Integrable (g a v) volume := by
    by_cases h : G.Statewise v
    · simp [g, live, h]
    simpa only [g, live, h, ↓reduceIte] using hint v (W a v)
  have eg (a v) : G.live U v (W a v) = ∫ z, g a v z := by
    by_cases h : G.Statewise v
    · simp [g, live, h]
    simpa only [g, live, h, ↓reduceIte] using eq v (W a v)
  simp only [eg, eq]
  apply G.integral_comparison x (hint _ _) hg
  intro z
  dsimp only [g, f]
  rw [forecast_mul]
  by_cases hz : ψ z = 0
  · simp [hz]
  have hs : z ∈ Function.support ψ := hz
  rw [φ.support_normed_eq, Metric.mem_ball, dist_zero_right] at hs
  have hz' (i : I) : |(-z) i| ≤ η := by
    rw [Pi.neg_apply, abs_neg, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm z i).trans hs.le
  have sub := ok.shifted_cost cap hη.le ltη hz'
  simp only [← sub_eq_add_neg] at sub
  exact mul_le_mul_of_nonneg_left sub (φ.nonneg_normed z)

end Game
end MathEconLib.GameTheory.Stochastic
end

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game

/-! Quadratic gain for a public lottery with a known vector of means. -/
section
open Finset Discounted

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A) {s : S}

theorem forecast_sum {J : Type} (x : Mix A s) (D : Finset J) (f : J → Joint A s → S → ℝ) :
    G.forecast x (fun a t => ∑ j ∈ D, f j a t) =
      ∑ j ∈ D, G.forecast x (f j) := by
  unfold forecast
  rw [Law.sum _ D (fun j a => (G.move s a).mean (f j a))]
  simp only [Law.sum _ D (fun j => f j _)]

open Classical in
/-- Indicator of a solved state. -/
def killed (t : S) : ℝ := if G.Statewise t then 1 else 0
variable {G}
theorem Feasible.variance {m : S → I → ℝ} {η : ℝ} {x : Mix A s}
    {W : Joint A s → S → I → ℝ} {Y : I → ℝ} (h : G.Feasible m η x W Y)
    (c : ℝ) (p : I → ℝ) :
    G.forecast x (fun a t => quad c p (W a t)) =
      quad c p Y + c * G.forecast x (fun a t => sq (W a t - Y)) := by
  have eq (a : Joint A s) (t : S) :
      quad c p (W a t) = quad c p Y + c * sq (W a t - Y) +
      (∑ i, (2 * c * Y i + p i) * (W a t i - Y i)) := by
    simp only [quad, sq, tilt, Pi.sub_apply, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  simp only [eq]
  rw [forecast_add, forecast_add, forecast_const, forecast_mul,
    forecast_sum _ _ _ (fun i a t => (2 * c * Y i + p i) * (W a t i - Y i))]
  simp only [forecast_mul, forecast_sub, forecast_const, h.mean, sub_self, mul_zero,
    sum_const_zero, add_zero]

theorem Label.solved_bound {m : S → I → ℝ} {η : ℝ} {u : I → ℝ}
    (hu : G.Label m η s u) (hs : G.Statewise s) (i : I) : |u i| ≤ G.B := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨σ, N, pn, ok⟩ := hu.1 hs ε hε
  obtain ⟨hl, hh⟩ := ok N le_rfl i
  obtain ⟨hb, ht⟩ := abs_le.mp (avg_bound (G.stream_bound s σ i) pn)
  exact abs_le.mpr ⟨by linarith [hh σ (fun _ _ => rfl)], by linarith⟩
end

/-!
The potential principle. The coefficient of the common linear perturbation
can still be chosen in a full neighborhood of zero. It cancels in the
expectation except for transitions to solved states.
-/
section
open Finset Discounted
open scoped ContDiff
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A)

open Classical in
/-- Smooth difficulty functions satisfying the strict one-step inequality. -/
structure Potential (m : S → I → ℝ) (η c : ℝ) (V : S → (I → ℝ) → ℝ) : Prop where
  positive : 0 < c
  smooth : ∀ t, ContDiff ℝ ∞ (V t)
  pos : ∀ t, ¬ G.Statewise t → ∀ u, 0 < V t u
  drop : ∀ (s : S) (x : Mix A s) W Y, G.Feasible m η x W Y →
    V s Y + c * G.forecast x (fun a t => G.killed t + sq (W a t - Y)) ≤
      G.forecast x (fun a t => G.live V t (W a t))

omit [DecidableEq I] [∀ s i, Fintype (A s i)] in
private theorem choose_margin {b : ℝ} (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ Fintype.card I * c < b / 2 ∧
      c + Fintype.card I * (c * (G.B ^ 2 + G.B)) ≤ b / 2 := by
  let K := 1 + (Fintype.card I : ℝ) * (G.B ^ 2 + G.B + 1)
  have hB := G.nonneg
  have Kpos : 0 < K := by unfold K; positivity
  let c := (b / 2) / K
  have hc : 0 < c := by unfold c; positivity
  have eq : c * (1 + (Fintype.card I : ℝ) * (G.B ^ 2 + G.B + 1)) = b / 2 :=
    div_mul_cancel₀ _ Kpos.ne'
  have pp : 0 ≤ (Fintype.card I : ℝ) * (c * (G.B ^ 2 + G.B)) := by positivity
  have pp' : 0 ≤ (Fintype.card I : ℝ) * c := by positivity
  exact ⟨c, hc, by linarith only [eq, hc, pp], by linarith only [eq, pp']⟩

private theorem correct {m : S → I → ℝ} {η b c : ℝ}
    (hc : 0 < c) (hl : Fintype.card I * c < b / 2)
    (hu : c + Fintype.card I * (c * (G.B ^ 2 + G.B)) ≤ b / 2)
    {U : S → (I → ℝ) → ℝ} (hU : ∀ t, ContDiff ℝ ∞ (U t))
    (hgap : ∀ t, ¬ G.Statewise t → ∀ u, b ≤ U t u)
    (hsub : ∀ (s : S) (x : Mix A s) W Y, G.Feasible m η x W Y →
      U s Y ≤ G.forecast x (fun a t => G.live U t (W a t)))
    (p : I → ℝ) (hp : ∀ i, |p i| ≤ c) :
    G.Potential m η c (fun t u => U t u - b / 2 + c * sq u + tilt p u) := by
  classical
  let V := fun t u => U t u - b / 2 + c * sq u + tilt p u
  have eq (t u) : V t u = U t u - b/2 + quad c p u := by unfold V quad; ring
  refine ⟨hc, ?_, ?_, ?_⟩
  · intro t
    unfold sq tilt
    have hu' := hU t
    fun_prop
  · intro t ht u
    change 0 < V t u
    rw [eq]
    linarith only [hgap t ht u, quad_lower hc hp u, hl]
  intro s x W Y h
  change V s Y + c * _ ≤ G.forecast x (fun a t => G.live V t (W a t))
  have comp : G.forecast x (fun a t => G.live U t (W a t) - b/2 +
      quad c p (W a t) + c * G.killed t) ≤
      G.forecast x (fun a t => G.live V t (W a t)) := by
    refine G.forecast_mono x ?_
    intro a ha t
    by_cases ht : G.Statewise t
    · simp only [live, killed, ht, ↓reduceIte]
      linarith only [hu, quad_upper hc hp ((h.label a ha t).solved_bound ht)]
    simp only [live, killed, ht, ↓reduceIte, eq, mul_zero, add_zero, le_refl]
  rw [forecast_add, forecast_add, forecast_sub, forecast_const, h.variance, forecast_mul] at comp
  rw [eq, forecast_add]
  linarith only [comp, hsub s x W Y h]

variable [Nonempty I] [∀ t i, Nonempty (A t i)]

/-- A common positive margin and a whole family of perturbations, for
every sufficiently small positive slack. -/
theorem potentials {m : S → I → ℝ} (cap : G.Cap m) :
    ∃ δ c : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < c ∧ ∀ η, 0 < η → η ≤ δ →
      ∃ U : S → (I → ℝ) → ℝ, (∀ t, ContDiff ℝ ∞ (U t)) ∧
      ∀ p : I → ℝ, (∀ i, |p i| ≤ c) →
        G.Potential m η c (fun t u => U t u + tilt p u) := by
  obtain ⟨δ, pd, ld, gap⟩ := G.cost_gap
  obtain ⟨c, pc, cl, cu⟩ := G.choose_margin (pow_pos pd 2)
  refine ⟨δ, c, pd, ld, pc, fun η pe le => ?_⟩
  obtain ⟨U, hU, bg, sub⟩ := G.smooth_cost cap pe (le.trans ld.le)
    (fun t ht => gap t ht η le)
  refine ⟨fun t u => U t u - δ^2 / 2 + c * sq u, ?_, G.correct pc cl cu hU bg sub⟩
  intro t
  have h := hU t
  unfold sq
  fun_prop
end

/-!
For an arbitrary game we obtain caps, one-stage recursion, public
continuations on solved states and a family of smooth potentials. No
selection or regularity hypotheses on the game are required.
-/
section
open Discounted Finset Filter Topology
open scoped ContDiff
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A)

/-- A fixed choice of punishment values and solutions where they exist. -/
structure Data where
  /-- Punishment values indexed by initial state. -/
  m : S → I → ℝ
  /-- Chosen continuation targets at solved states. -/
  v : S → I → ℝ
  caps : G.Cap m
  floors : G.Floor m
  recur : ∀ s i, Row i (fun a : Joint A s => (G.move s a).mean (fun t => m t i)) (m s i)
  bound : ∀ s i, |m s i| ≤ G.B
  vbound : ∀ s i, |v s i| ≤ G.B
  solved : ∀ s, G.Statewise s → ∀ e : ℝ, 0 < e → G.Anchor s (v s) e

variable [∀ t i, Nonempty (A t i)]
theorem exists_data : Nonempty G.Data := by
  obtain ⟨m, cm, fm, _, bm, rm⟩ := punishment G
  have aux (s : S) : ∃ v, (∀ i, |v i| ≤ G.B) ∧
      (G.Statewise s → ∀ e : ℝ, 0 < e → G.Anchor s v e) := by
    by_cases h : G.Statewise s
    · obtain ⟨v, bv, hv⟩ := G.fixed_target h
      exact ⟨v, bv, fun _ => hv⟩
    exact ⟨m s, bm s, fun hs => (h hs).elim⟩
  choose v bv ok using aux
  exact ⟨⟨m, v, cm, fm, rm, bm, bv, ok⟩⟩

theorem foundation [Nonempty I] :
    ∃ (D : G.Data) (δ c : ℝ), 0 < δ ∧ δ < 1 ∧ 0 < c ∧
      ∀ η, 0 < η → η ≤ δ → ∃ U : S → (I → ℝ) → ℝ,
        (∀ t, ContDiff ℝ ∞ (U t)) ∧ ∀ p : I → ℝ, (∀ i, |p i| ≤ c) →
          G.Potential D.m η c (fun t u => U t u + tilt p u) := by
  obtain ⟨D⟩ := G.exists_data
  exact ⟨D, G.potentials D.caps⟩
end

/-! Ordinary continuation games at one public state. -/
section
open Finset Discounted Index Occupation

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A) {s : S}

/-- Scores are expected continuation rewards, with the current reward
omitted. -/
def ordinary (s : S) (u : S → I → ℝ) : Score A s :=
  fun x i d => (play i x d).mean (fun a => (G.move s a).mean (fun t => u t i))

/-- Expected vector of continuation payoffs. -/
def output (u : S → I → ℝ) (x : Mix A s) (i : I) : ℝ :=
  (transition G x).mean fun t => u t i

theorem output_mean (u : S → I → ℝ) (x : Mix A s) (i : I) :
    G.output u x i = (x i).mean (G.ordinary s u x i) := by
  rw [output, transition_mean, disintegrate i]
  rfl

theorem no_improvement {u : S → I → ℝ} {x : Mix A s}
    (h : x ∈ eqSet (G.ordinary s u)) (i : I) (d : A s i) :
    G.ordinary s u x i d ≤ G.output u x i := by
  rw [output_mean]
  exact (eqSet_iff _ _).mp h i d

theorem indifferent {u : S → I → ℝ} {x : Mix A s}
    (h : x ∈ eqSet (G.ordinary s u)) (i : I) (d : A s i) (hd : 0 < (x i).mass d) :
    G.ordinary s u x i d = G.output u x i := by
  refine le_antisymm (G.no_improvement h i d) ?_
  rw [output_mean]
  exact ((x i).mono (g := fun _ => G.ordinary s u x i d) (h i d hd)).trans_eq ((x i).const _)

theorem continuous_ordinary (s : S) :
    Continuous (fun p : (S → I → ℝ) × Mix A s => G.ordinary s p.1 p.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro d
  simp only [ordinary, Law.mean, play_mass]
  apply continuous_finsetSum
  intro a _
  refine Continuous.mul (continuous_const.mul (continuous_finsetProd _ ?_)) ?_
  · intro j _
    exact (continuous_mass (a j)).comp ((continuous_apply j).comp continuous_snd)
  apply continuous_finsetSum
  intro t _
  exact continuous_const.mul ((continuous_apply i).comp ((continuous_apply t).comp continuous_fst))

theorem continuous_output (s : S) :
    Continuous (fun p : (S → I → ℝ) × Mix A s => G.output p.1 p.2) := by
  apply continuous_pi
  intro i
  simp only [output_mean, Law.mean]
  apply continuous_finsetSum
  intro d _
  exact ((continuous_mass d).comp ((continuous_apply i).comp continuous_snd)).mul
    ((continuous_apply d).comp ((continuous_apply i).comp (G.continuous_ordinary s)))

variable {G}
namespace Data
variable (D : G.Data)

/-- Box of permissible promises at the given slack. -/
def box (η : ℝ) (t : S) : Set (I → ℝ) :=
  {u | ∀ i, D.m t i - η ≤ u i ∧ u i ≤ G.B + 1}

/-- Fixed solutions at solved states and promises in the boxes elsewhere. -/
def Inputs (η : ℝ) (u : S → I → ℝ) : Prop :=
  ∀ t, (G.Statewise t → u t = D.v t) ∧ (¬ G.Statewise t → u t ∈ D.box η t)

theorem box_compact (η : ℝ) (t : S) : IsCompact (D.box η t) := by
  have eq : D.box η t =
      Set.univ.pi (fun i => Set.Icc (D.m t i - η) (G.B + 1)) := by
    ext w
    exact ⟨fun h i _ => h i, fun h i => h i (Set.mem_univ _)⟩
  rw [eq]
  exact isCompact_univ_pi (fun i => isCompact_Icc)

theorem box_abs {η : ℝ} {t : S} {w : I → ℝ} (lη : η ≤ 1) (hw : w ∈ D.box η t)
    (i : I) : |w i| ≤ G.B + 1 := by
  obtain ⟨hl, hh⟩ := hw i
  exact abs_le.mpr ⟨by linarith only [hl, lη, (abs_le.mp (D.bound t i)).1], hh⟩

theorem floor_le (t : S) (ht : G.Statewise t) (i : I) : D.m t i ≤ D.v t i :=
  D.floors.le_target (D.solved t ht) i

variable {D} {η : ℝ} {u : S → I → ℝ} {x : Mix A s}

theorem Inputs.box (h : D.Inputs η u) (hη : 0 ≤ η) (t : S) : u t ∈ D.box η t := by
  by_cases ht : G.Statewise t
  · rw [(h t).1 ht]
    intro i
    exact ⟨by linarith only [D.floor_le t ht i, hη],
      by linarith only [(abs_le.mp (D.vbound t i)).2]⟩
  exact (h t).2 ht

theorem Inputs.label (h : D.Inputs η u) (hη : 0 ≤ η) (lη : η ≤ 1) (t : S) :
    G.Label D.m η t (u t) := by
  constructor
  · intro ht
    rw [(h t).1 ht]
    exact D.solved t ht
  intro ht i
  have hw := (h t).2 ht
  exact ⟨by linarith only [(hw i).1, hη], by linarith only [D.box_abs lη hw i]⟩

theorem Inputs.safe (h : D.Inputs η u) (hη : 0 ≤ η)
    (he : x ∈ eqSet (G.ordinary s u)) (i : I) (d : A s i) :
    G.ordinary s D.m x i d ≤ G.output u x i + η := by
  have cmp : G.ordinary s D.m x i d ≤
      (play i x d).mean (fun a => (G.move s a).mean (fun t => u t i + η)) :=
    Law.mono _ fun a => Law.mono _ fun t => by linarith only [((h.box hη t) i).1]
  simp only [Law.add, Law.const] at cmp
  exact cmp.trans (add_le_add_left (G.no_improvement he i d) η)

theorem Inputs.output (h : D.Inputs η u) (hη : 0 ≤ η)
    (he : x ∈ eqSet (G.ordinary s u)) : G.output u x ∈ D.box η s := by
  intro i
  obtain ⟨d, hd⟩ := (D.recur s i).2 x
  have he' : D.m s i ≤ G.output u x i + η := hd.trans (h.safe hη he i d)
  exact ⟨by linarith only [he'], ((transition G x).mono
    (f := fun t => u t i) (g := fun _ => G.B + 1)
    (fun t => ((h.box hη t) i).2)).trans_eq ((transition G x).const _)⟩

theorem Inputs.feasible (h : D.Inputs η u) (hη : 0 ≤ η) (lη : η ≤ 1)
    (he : x ∈ eqSet (G.ordinary s u)) :
    G.Feasible D.m η x (fun _ => u) (G.output u x) := by
  refine ⟨fun _ _ => h.label hη lη, G.indifferent he, fun i d _ => ?_⟩
  exact (h.safe hη he i d).trans (by linarith only [hη])

end Data
end

end MathEconLib.GameTheory.Stochastic.Game
end

/-!
The maximum principle for ordinary equilibrium outputs. Equality at
a positive height forces every successor of positive probability to
be unresolved, at that height, and to have precisely the output label.
-/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic
open Finset
namespace Game
open Discounted Index Occupation

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S}

variable {η c : ℝ} {V : S → (I → ℝ) → ℝ}
    {x : Mix A s} {u : S → I → ℝ} {D : G.Data} {a : ℝ}

open Classical in
theorem Potential.le_forecast {m : S → I → ℝ} (hV : G.Potential m η c V)
    {W : Joint A s → S → I → ℝ} {Y : I → ℝ} (h : G.Feasible m η x W Y) :
    V s Y ≤ G.forecast x (fun a t => G.live V t (W a t)) := by
  refine le_trans (le_add_of_nonneg_right (mul_nonneg hV.positive.le ?_)) (hV.drop s x W Y h)
  exact Law.nonneg _ fun _ => Law.nonneg _ fun _ =>
    add_nonneg (by unfold killed; split <;> norm_num) (sq_pos _)

open Classical in
theorem Potential.ordinary (hV : G.Potential D.m η c V)
    (hη : 0 ≤ η) (lη : η ≤ 1) (hu : D.Inputs η u) (hx : x ∈ eqSet (G.ordinary s u)) :
    V s (G.output u x) ≤ (transition G x).mean
      (fun t => G.live V t (u t) - c * (G.killed t + sq (u t - G.output u x))) := by
  rw [Law.sub, Law.smul, transition_mean, transition_mean, le_sub_iff_add_le]
  exact hV.drop s x _ _ (hu.feasible hη lη hx)

theorem Potential.strict (hV : G.Potential D.m η c V)
    (hη : 0 ≤ η) (lη : η ≤ 1) (hu : D.Inputs η u) (hx : x ∈ eqSet (G.ordinary s u))
    (ha : 0 < a) (h : ∀ t, ¬ G.Statewise t → V t (u t) < a) :
    V s (G.output u x) < a := by
  classical
  refine (hV.ordinary hη lη hu hx).trans_lt (Law.below _ ?_)
  intro t _
  have kp : 0 ≤ G.killed t := by unfold killed; split <;> norm_num
  have hl : G.live V t (u t) < a := by
    unfold live
    split
    · exact ha
    · exact h t ‹_›
  exact lt_of_le_of_lt (sub_le_self _
    (mul_nonneg hV.positive.le (add_nonneg kp (sq_pos _)))) hl

theorem Potential.closed (hV : G.Potential D.m η c V)
    (hη : 0 ≤ η) (lη : η ≤ 1) (hu : D.Inputs η u) (hx : x ∈ eqSet (G.ordinary s u))
    (ha : 0 < a) (h : ∀ t, ¬ G.Statewise t → V t (u t) ≤ a) :
    V s (G.output u x) ≤ a ∧
    (a ≤ V s (G.output u x) → ∀ t, 0 < (transition G x).mass t →
      ¬ G.Statewise t ∧ V t (u t) = a ∧ u t = G.output u x) := by
  classical
  let f := fun t => G.live V t (u t) - c * (G.killed t + sq (u t - G.output u x))
  have hl (t) : G.live V t (u t) ≤ a := by
    unfold live
    split
    · exact ha.le
    · exact h t ‹_›
  have kp (t) : 0 ≤ G.killed t := by unfold killed; split <;> norm_num
  have hf (t) : f t ≤ G.live V t (u t) :=
    sub_le_self _ (mul_nonneg hV.positive.le (add_nonneg (kp t) (sq_pos _)))
  have cap (t) : f t ≤ a := (hf t).trans (hl t)
  have bd := hV.ordinary hη lη hu hx
  refine ⟨bd.trans (((transition G x).mono cap).trans_eq ((transition G x).const _)), ?_⟩
  intro hy t ht
  have eq : f t = a := (transition G x).at_ceiling (hy.trans bd) (fun v _ => cap v) t ht
  have top := le_antisymm (hl t) (eq.ge.trans (hf t))
  have nt : ¬ G.Statewise t := by
    intro hs
    simp only [live, hs, ↓reduceIte] at top
    exact ha.ne top
  have vanish : c * (G.killed t + sq (u t - G.output u x)) ≤ 0 := by
    dsimp only [f] at eq
    linarith only [eq, top]
  have zero := nonpos_of_mul_nonpos_right vanish hV.positive
  exact ⟨nt, by simpa [live, nt] using top,
    sub_eq_zero.mp (sq_eq_zero (by linarith only [zero, kp t]))⟩

end Game
end MathEconLib.GameTheory.Stochastic
end

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game

/-! Communication under products that keep play inside a class forces
all of its state potentials to agree on a full neighborhood. -/
section
open Finset Filter Topology Discounted Occupation

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A) {s t : S}

/-- All successors of positive probability stay inside the set. -/
def Stays (C : Finset S) (x : Mix A s) : Prop :=
  ∀ t, 0 < (transition G x).mass t → t ∈ C

/-- The profile stays inside and all pure responses respect the payoff bound. -/
def Admits (m : S → I → ℝ) (w : I → ℝ) (r : ℝ) (C : Finset S) (x : Mix A s) : Prop :=
  G.Stays C x ∧ ∀ i d, G.ordinary s m x i d ≤ w i + r

/-- Possible transition under an admissible profile. -/
def Edge (m : S → I → ℝ) (w : I → ℝ) (r : ℝ) (C : Finset S) (s t : S) : Prop :=
  s ∈ C ∧ ∃ x : Mix A s, G.Admits m w r C x ∧ 0 < (transition G x).mass t

/-- Mutual reachability by admissible transitions. -/
def Communicates (m : S → I → ℝ) (w : I → ℝ) (r : ℝ) (C : Finset S) : Prop :=
  ∀ s ∈ C, ∀ t ∈ C, Relation.ReflTransGen (G.Edge m w r C) s t

variable {G} {C : Finset S} {x : Mix A s} {y w : I → ℝ} {D : G.Data}
    {η c : ℝ} {V : S → (I → ℝ) → ℝ}

section
variable {m : S → I → ℝ} {α : I → ℝ} {B : Finset S} {κ : ℝ}

theorem Communicates.raise {x : I → ℝ} {r r' : ℝ}
    (h : G.Communicates m α r C) (hα : ∀ i, α i + r ≤ x i + r') :
    G.Communicates m x r' C := by
  intro s hs t ht
  have he : Relation.ReflTransGen (G.Edge m α r C) s t := h s hs t ht
  refine Relation.ReflTransGen.mono ?_ s t he
  rintro a v ⟨ha,y,hy,hv⟩
  exact ⟨ha,y,⟨hy.1,fun i d => (hy.2 i d).trans (hα i)⟩,hv⟩

/-- A bottom class of a graph communicates for its own smaller
internal-state requirement. -/
theorem communicates_bottom (h : FiniteGraph.BottomIn (G.Edge m α κ C) C B) :
    G.Communicates m α κ B := by
  intro s hs t ht
  have step {v : S} (p : Relation.ReflTransGen (G.Edge m α κ C) s v) :
      v ∈ B ∧ Relation.ReflTransGen (G.Edge m α κ B) s v := by
    induction p with
    | refl => exact ⟨hs,.refl⟩
    | @tail a v _ he ih =>
      obtain ⟨ha,y,hy,hv⟩ := he
      have inside : G.Stays B y := fun z hz => h.2.2.1 a ih.1 z ⟨ha,y,hy,hz⟩
      exact ⟨inside v hv,ih.2.tail ⟨ih.1,y,⟨inside,hy.2⟩,hv⟩⟩
  exact (step (h.2.2.2 s hs t ht)).2

theorem neutral_stay (bot : FiniteGraph.BottomIn (G.Edge m α κ C) C B)
    (lt : η < κ) (hs : s ∈ B) (hx : G.Admits m α η C x) : G.Stays B x :=
  fun t ht => bot.2.2.1 s hs t
    ⟨bot.2.1 hs,x,⟨hx.1,fun i d => (hx.2 i d).trans (add_le_add_right lt.le _)⟩,ht⟩

/-- There are only finitely many bottom classes. Choose one that occurs for
arbitrarily small positive slack. Its routes may depend on the slack. -/
theorem bottom_routes (G : Game A) (m : S → I → ℝ) (α : I → ℝ)
    (η : ℝ) (ne : C.Nonempty) :
    ∃ B, (∀ ρ, 0 < ρ → G.Communicates m (fun i => α i + η) ρ B) ∧
      ∃ κ, η < κ ∧ FiniteGraph.BottomIn (G.Edge m α κ C) C B := by
  have ev : ∀ᶠ κ : ℝ in 𝓝[>] η, ∃ B, FiniteGraph.BottomIn (G.Edge m α κ C) C B :=
    Eventually.of_forall fun κ => FiniteGraph.exists_bottomIn (G.Edge m α κ C)
      (fun s t he => by obtain ⟨_,x,hx,hp⟩ := he; exact hx.1 t hp) ne
  obtain ⟨B,hB⟩ := frequently_exists.mp ev.frequently
  obtain ⟨κ,bot,hκ⟩ := (hB.and_eventually self_mem_nhdsWithin).exists
  refine ⟨B,?_,κ,hκ,bot⟩
  intro ρ hp
  have small : ∀ᶠ r in 𝓝[>] η, r < η + ρ :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith))
  obtain ⟨r,hr,lt⟩ := (hB.and_eventually small).exists
  exact (communicates_bottom hr).raise fun i => by
    rw [add_assoc]
    exact add_le_add_right lt.le _

end

theorem reachable {a : Joint A s} (ha : 0 < (joint x).mass a) (ht : 0 < (G.move s a).mass t) :
    0 < (transition G x).mass t :=
  lt_of_lt_of_le (mul_pos ha ht)
    (single_le_sum (f := fun b => (joint x).mass b * (G.move s b).mass t)
      (fun b _ => mul_nonneg ((joint x).pos b) ((G.move s b).pos t)) (mem_univ a))

theorem Stays.on_path {u : S → I → ℝ} (h : G.Stays C x) (hu : ∀ t ∈ C, u t = y)
    (i : I) (d : A s i) (hd : 0 < (x i).mass d) : G.ordinary s u x i d = y i := by
  refine ((play i x d).congr_support (g := fun _ => y i) ?_).trans ((play i x d).const _)
  intro a ha
  have hp := (supported_play ha).2.mpr hd
  refine ((G.move s a).congr_support (g := fun _ => y i) ?_).trans ((G.move s a).const _)
  intro t ht
  rw [hu t (h _ (reachable hp ht))]

/-- Outside C any legal labels can be used, since none of those states
is reached under any supported individual action. -/
theorem Admits.nearby {u : S → I → ℝ} (h : G.Admits D.m w (3 * η) C x)
    (hη : 0 ≤ η) (ly : ∀ i, |y i - w i| ≤ η)
    (hu : ∀ t ∈ C, u t = y) (lab : ∀ t, G.Label D.m η t (u t)) :
    G.Feasible D.m η x (fun _ => u) y := by
  refine ⟨fun _ _ => lab, h.1.on_path hu, fun i d _ => ?_⟩
  have hi := h.2 i d
  exact hi.trans (by linarith only [hη, (abs_le.mp (ly i)).1])

theorem Potential.below_mean (hV : G.Potential D.m η c V)
    (ha : ∀ t ∈ C, ¬ G.Statewise t) (hbox : ∀ t ∈ C, w ∈ D.box η t)
    (hη : 0 ≤ η) (lη : η ≤ 1) (ly : ∀ i, |y i - w i| ≤ η)
    (h : G.Admits D.m w (3 * η) C x) :
    V s y ≤ (transition G x).mean (fun t => V t y) := by
  classical
  let u := fun t => if t ∈ C then y else if G.Statewise t then D.v t else D.m t
  have hu (t) (ht : t ∈ C) : u t = y := by simp [u, ht]
  have lab (t) : G.Label D.m η t (u t) := by
    by_cases ht : t ∈ C
    · rw [hu t ht]
      refine ⟨fun hs => (ha t ht hs).elim, fun _ i => ?_⟩
      have hw := D.box_abs lη (hbox t ht) i
      obtain ⟨hl, hh⟩ := abs_le.mp (ly i)
      have := abs_le.mp hw
      exact ⟨by linarith only [hl, (hbox t ht i).1, hη],
        abs_le.mpr ⟨by linarith, by linarith⟩⟩
    constructor
    · intro hs
      simp only [u, ht, hs, ↓reduceIte]
      exact D.solved t hs
    intro hs i
    simp only [u, ht, hs, ↓reduceIte]
    exact ⟨by linarith, by linarith [D.bound t i]⟩
  have drop := hV.le_forecast (h.nearby hη ly hu lab)
  have he (f : S → ℝ) : G.forecast x (fun _ => f) = (transition G x).mean f :=
    (transition_mean _ _).symm
  refine drop.trans ?_
  rw [he (fun t => G.live V t (u t))]
  refine (Law.congr_support _ ?_).le
  intro t ht
  have ht' := h.1 _ ht
  simp [live, ha t ht', hu t ht']

theorem Potential.common_at (hV : G.Potential D.m η c V)
    (ha : ∀ t ∈ C, ¬ G.Statewise t) (hbox : ∀ t ∈ C, w ∈ D.box η t)
    (hη : 0 ≤ η) (lη : η ≤ 1) (ly : ∀ i, |y i - w i| ≤ η)
    (conn : G.Communicates D.m w (3 * η) C)
    (hs : s ∈ C) (ht : t ∈ C) : V s y = V t y := by
  obtain ⟨r, hr, hm⟩ := C.exists_max_image (fun u => V u y) ⟨s, hs⟩
  have eq (u : S) (p : Relation.ReflTransGen (G.Edge D.m w (3 * η) C) r u) :
      V u y = V r y := by
    induction p with
    | refl => rfl
    | @tail a b _ edge ih =>
      obtain ⟨_, x, hx, hp⟩ := edge
      refine (transition G x).at_ceiling (f := fun t => V t y)
        (ih.ge.trans (hV.below_mean ha hbox hη lη ly hx))
        (fun v hv => hm v (hx.1 v hv)) b hp
  exact (eq s (conn r hr s hs)).trans (eq t (conn r hr t ht)).symm

theorem Potential.common (hV : G.Potential D.m η c V)
    (ha : ∀ t ∈ C, ¬ G.Statewise t) (hbox : ∀ t ∈ C, w ∈ D.box η t)
    (hη : 0 < η) (lη : η ≤ 1) (conn : G.Communicates D.m w (3 * η) C)
    (hs : s ∈ C) (ht : t ∈ C) : V s =ᶠ[𝓝 w] V t := by
  filter_upwards [Metric.ball_mem_nhds w hη] with y hy
  exact hV.common_at ha hbox hη.le lη (fun i => by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist y w i).trans (Metric.mem_ball.mp hy).le) conn hs ht
end

/-! A choice of the caps, boxes and a common generic perturbation. -/
section
open Finset Filter Topology

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A}

/-- Lower endpoints of the box of promises. -/
def Data.lo (D : G.Data) (η : ℝ) (s : S) (i : I) := D.m s i - η
/-- Common upper endpoint of the box of promises. -/
def high (G : Game A) (_s : S) (_i : I) := G.B + 1

theorem Data.box_eq (D : G.Data) (η : ℝ) (s : S) :
    D.box η s = Set.Icc (D.lo η s) (G.high s) := by
  ext u
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩,
    fun h i => ⟨h.1 i, h.2 i⟩⟩

theorem Data.nondegenerate (D : G.Data) {η : ℝ} (hη : 0 ≤ η) (s : S) (i : I) :
    D.lo η s i < G.high s i := by
  unfold lo high
  linarith only [hη, (abs_le.mp (D.bound s i)).2]

/-- Potential with a generic perturbation at a small positive slack. -/
structure Landscape (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ) : Prop where
  small : 0 < η ∧ η < 1
  potential : G.Potential D.m η c V
  generic : Morse.Generic V (D.lo η) G.high

theorem landscape (G : Game A) [Nonempty I] [∀ t i, Nonempty (A t i)] :
    ∃ (D : G.Data) (δ c : ℝ), 0 < δ ∧ δ < 1 ∧ 0 < c ∧
      ∀ η, 0 < η → η ≤ δ → ∃ V, Landscape D η c V := by
  obtain ⟨D, δ, c, hd, ld, hc, h⟩ := G.foundation
  refine ⟨D, δ, c, hd, ld, hc, ?_⟩
  intro η hη lη
  obtain ⟨U, hU, ht⟩ := h η hη lη
  obtain ⟨p, hp, regular⟩ := Morse.exists_generic hU (D.lo η) G.high hc
  exact ⟨_, ⟨hη, lη.trans_lt ld⟩, ht p (fun i => by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm p i).trans hp.le), regular⟩
end

end MathEconLib.GameTheory.Stochastic.Game
end
