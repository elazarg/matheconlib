/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Branch.Basic
public import MathEconLib.GameTheory.Stochastic.Nested.Basic

/-!
# Branch Direction

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

/-! The directional inequality only needs the potentials to agree
near the inherited contact. This allows a contraction to remove states
from a communicating family before new labels are selected. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Filter Topology Finset Correction Discounted Occupation

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C : Finset S} {η c : ℝ} {D : G.Data}
    {ρ : Law S} {w : I → ℝ} {u : S → I → ℝ} {V : S → (I → ℝ) → ℝ}

theorem Potential.direction_common (hV : G.Potential D.m η c V)
    (ha : ∀ t ∈ C, ¬ G.Statewise t) (hbox : ∀ t ∈ C, w ∈ D.box η t)
    (hη : 0 < η) (lη : η ≤ 1) (hu : D.Inputs η u)
    (same : ∀ t ∈ C, V t =ᶠ[𝓝 w] V s) (hs : s ∈ C)
    (dep : G.Departure D η C s w u ρ) :
    (∑ i, gradient (V s) w i * ρ.mean (offset w u i)) +
      c * (ρ.mean G.killed + ρ.mean (fun t => sq (u t - w))) ≤
        ρ.mean (fun t => G.live V t (u t)) - V s w := by
  let B := 2 * (G.B + 1)
  have bp : 0 < B := by unfold B; linarith [G.nonneg]
  have bd (i t) : |offset w u i t| ≤ B :=
    (abs_sub _ _).trans (by
      unfold B
      linarith only [D.box_abs lη (hu.box hη.le t) i, D.box_abs lη (hbox s hs) i])
  have all : ∀ᶠ z in 𝓝 w, ∀ t ∈ C, V t z = V s z :=
    eventually_all.mpr fun t => eventually_all.mpr fun ht => same t ht
  obtain ⟨d,pd,agree⟩ := Metric.mem_nhds_iff.mp all
  obtain ⟨r₀, L, pr₀, pl, taylor⟩ := local_taylor (hV.smooth s) w
  let r := min r₀ (d/2)
  have pr : 0 < r := lt_min pr₀ (half_pos pd)
  refine Correction.directional (D := A s) (V := V s w) hV.positive.le pl ρ
    (fun t => G.live V t (u t)) G.killed (gradient (V s) w) (offset w u) bd ?_
  intro ε hp he
  let b := min η r / (4 * B)
  have hb : 0 < b := div_pos (lt_min hη pr) (by positivity)
  obtain ⟨x, q, δ, hd, hx⟩ := dep (min ε b) (lt_min hp hb)
  have de := hd.trans (min_le_left _ _)
  have tiny : 4 * B * δ ≤ min η r := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 4 * B)).mp (hd.trans (min_le_right _ _))
  have small := tiny.trans (min_le_right _ _)
  let Y := V s (w + G.shiftMean C x w u)
  let S' := G.staysMean C x (fun a => V s (w + G.adjust C x w u a))
  have adj (a) (pa : 0 < (joint x).mass a) : ‖G.adjust C x w u a‖ ≤ r :=
    (pi_norm_le_iff_of_nonneg pr.le).mpr fun i => by
      rw [Real.norm_eq_abs]
      exact (hx.adjust_bound bp.le bd pa i).trans small
  have common (a) (hp : 0 < (joint x).mass a) (t) (ht : t ∈ C) :
      V t (w + G.adjust C x w u a) = V s (w + G.adjust C x w u a) := by
    apply agree _ t ht
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact ((adj a hp).trans (min_le_right _ _)).trans_lt (half_lt_self pd)
  have drop := hV.drop s x _ _ (hx.feasible ha hbox hη.le lη hu bp.le bd
    (tiny.trans (min_le_left _ _)))
  rw [forecast_add, hx.law.killed ha, corrected_variance, hx.law.corrected_mean ha common] at drop
  refine ⟨G.kernel C x, q, Y, S', hx.positive, hx.upper.trans de, hx.law.law,
    (hx.enlarge de he).adm, ?_, ?_,
    drop⟩
  · have hy : ‖G.shiftMean C x w u‖ ≤ r :=
      (pi_norm_le_iff_of_nonneg pr.le).mpr fun i => by
        rw [Real.norm_eq_abs]
        exact (hx.shift_bound bp.le bd i).trans small
    have low := (abs_le.mp (taylor _ (hy.trans (min_le_left _ _)))).1
    change V s w + tilt (gradient (V s) w) (G.shiftMean C x w u) -
      L * sq (G.shiftMean C x w u) ≤ V s (w + G.shiftMean C x w u)
    linarith only [low]
  apply hx.law.taylor
  intro a pa
  linarith only [(abs_le.mp (taylor _ ((adj a pa).trans (min_le_left _ _)))).2]

/-- A fixed contact with its original agreement neighborhood. -/
structure SharedContact (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ)
    (C : Finset S) (w : I → ℝ) : Prop where
  land : Landscape D η c V
  unsolved : ∀ t ∈ C, ¬ G.Statewise t
  box : ∀ t ∈ C, w ∈ D.box η t
  agree : ∀ s ∈ C, ∀ t ∈ C, V t =ᶠ[𝓝 w] V s

theorem Region.contact (R : Region D η c V C w) : SharedContact D η c V C w :=
  ⟨R.land,R.unsolved,R.box,fun _ hs _ ht => R.land.potential.common R.unsolved R.box
    R.land.small.1 R.land.small.2.le R.comm ht hs⟩

namespace SharedContact
variable (R : SharedContact D η c V C w)
    {α : I → ℝ} {x : Mix A s} {a : Joint A s} {J : Finset I} {q : ℝ}
include R

theorem restrict {B : Finset S} (h : B ⊆ C) : SharedContact D η c V B w :=
  ⟨R.land,fun t ht => R.unsolved t (h ht),fun t ht => R.box t (h ht),
    fun s hs t ht => R.agree s (h hs) t (h ht)⟩

theorem exit_deriv (hs : s ∈ C) (hu : D.Inputs η u) (ha : α ≤ w)
    (safe : G.Admits D.m α η C x) (ex : G.MinimalExit C x a J q ρ)
    (neutral : ∀ i, J = {i} → ρ.mean (offset w u i) = 0) :
    fderiv ℝ (V s) w ((fun i => ρ.mean (fun t => u t i)) - w) ≤
      ρ.mean (fun t => G.live V t (u t) - V s w) := by
  have hp := R.land.small.1
  have safe' : G.Admits D.m w (3 * η) C x :=
    ⟨safe.1,fun i d => (safe.2 i d).trans (by linarith only [ha i,hp])⟩
  have hd := R.land.potential.direction_common R.unsolved R.box hp R.land.small.2.le hu
    (R.agree s hs) hs (ex.departure hp safe' neutral)
  have hz : 0 ≤ ρ.mean G.killed :=
    ρ.nonneg fun t => by unfold killed; split <;> norm_num
  have hv := ρ.nonneg (f := fun t => sq (u t - w)) fun t => sq_pos _
  have h := (le_add_of_nonneg_right
    (mul_nonneg R.land.potential.positive.le (add_nonneg hz hv))).trans hd
  rw [Morse.expand]
  have ho (i : I) : ρ.mean (offset w u i) = ρ.mean (fun t => u t i) - w i := by
    unfold offset
    rw [Law.sub,Law.const]
  simpa only [gradient,ho,Law.sub,Law.const,Pi.sub_apply] using h

theorem mean_bound (hu : D.Inputs η u) (ρ : Law S) (s : S) :
    (fun i => ρ.mean (fun t => u t i)) ≤ G.high s := by
  intro i
  exact (ρ.mono (f := fun t => u t i) (g := fun _ => G.B + 1)
    (fun t => ((hu.box R.land.small.1.le t) i).2)).trans_eq (ρ.const _)

end SharedContact
end MathEconLib.GameTheory.Stochastic.Game
end

/-! Quantitative estimates for unconditioned transitions. The owner
identity is imposed only on the unilateral action being tested. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.SharedContact
open Filter Topology Finset Discounted Occupation Nested Morse Game.Top

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C : Finset S} {η c : ℝ} {D : G.Data}
    {ρ : Law S} {w α seed : I → ℝ} {u : S → I → ℝ} {V : S → (I → ℝ) → ℝ}
    {x : Mix A s} {a : Joint A s} {J : Finset I} {q : ℝ}
    {k : I} {d : A s k} {f : I → S → ℝ}
variable (R : SharedContact D η c V C w)

omit [Fintype I] [DecidableEq I] in
private theorem coord_le (hu : ∀ t, 0 < ρ.mass t → f k t ≤ u t k - α k) :
    ρ.mean (f k) ≤ ρ.mean (fun t => u t k) - α k := by
  simpa only [Law.sub,Law.const] using ρ.mono_support hu

include R

/-- Seed estimate, conditioned on an actual minimal joint departure.
There is no indifference condition in this case. -/
theorem seed_raw (hs : s ∈ C) (hu : D.Inputs η u) (ha : α ≤ w)
    (hl : D.lo η s ≤ α) (hstat : Stationary (V s) (D.lo η s) (G.high s) w)
    (hf : ∀ i, seedWeights (V s) w i ≠ 0 → ∀ t ∉ C, f i t ≤ u t i - α i)
    (safe : G.Admits D.m α η C x) (ex : G.MinimalExit C x a J q ρ)
    (joint : ∀ i, J ≠ {i}) :
    ∑ i, seedWeights (V s) w i * ρ.mean (f i) ≤
      ρ.mean (fun t => G.live V t (u t) - V s w) := by
  have hd := R.exit_deriv hs hu ha safe ex (fun i h => (joint i h).elim)
  refine le_trans ?_ ((hstat.seed_le_deriv (fun i => (R.box s hs i).2) hl ha
    (R.mean_bound hu ρ s)).trans hd)
  refine sum_le_sum (fun i _ => ?_)
  by_cases hz : seedWeights (V s) w i = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (coord_le (fun t ht =>
    hf i hz t (ex.exit.outside ex.positive t ht))) (seedWeights_nonneg _ _ _)

/-- The conditional inequality remains valid with any inherited
diagonal value, since the owner's mean is zero. -/
theorem owner_conditional (hs : s ∈ C) (hu : D.Inputs η u) (ha : α ≤ w)
    (hl : D.lo η s ≤ α) (hw : Facing (V s) (D.lo η s) (G.high s) k w)
    (hk : w k = α k)
    (hfk : ∀ t ∉ C, f k t = u t k - α k)
    (hf : ∀ i, i ≠ k → weights (V s) w k seed i ≠ 0 → ∀ t ∉ C, f i t ≤ u t i - α i)
    (safe : G.Admits D.m α η C x) (ex : G.MinimalExit C x a {k} q ρ)
    (zero : ρ.mean (f k) = 0) :
    ∑ i, weights (V s) w k seed i * ρ.mean (f i) ≤
      ρ.mean (fun t => G.live V t (u t) - V s w) := by
  have he : ρ.mean (fun t => u t k) = α k := by
    have hh := ρ.congr_support (f := f k) (g := fun t => u t k - α k)
      (fun t ht => hfk t (ex.exit.outside ex.positive t ht))
    rw [zero,Law.sub,Law.const] at hh
    exact sub_eq_zero.mp hh.symm
  have hd := R.exit_deriv hs hu ha safe ex (by
    intro i hi
    have eq := singleton_inj.mp hi
    subst i
    unfold offset
    rw [Law.sub,Law.const,hk,he,sub_self])
  refine le_trans ?_ ((hw.weights_le_deriv hl ha (R.mean_bound hu ρ s) hk he seed).trans hd)
  refine sum_le_sum (fun i _ => ?_)
  by_cases hi : i = k
  · subst i
    simp [zero,he]
  by_cases hz : weights (V s) w k seed i = 0
  · simp [hz]
  have hp : 0 ≤ weights (V s) w k seed i := by
    rw [weights,ite_eq_right hi]
    exact seedWeights_nonneg _ _ _
  exact mul_le_mul_of_nonneg_left (coord_le (fun t ht =>
    hf i hi hz t (ex.exit.outside ex.positive t ht))) hp

open Classical in
omit R in
theorem uncondition {μ : I → ℝ} {g : S → ℝ} {y : Mix A s}
    (hex : G.Exit C y q ρ) (hq : 0 ≤ q)
    (hf : ∀ i, μ i ≠ 0 → ∀ t ∈ C, f i t = 0)
    (h : ∑ i, μ i * ρ.mean (f i) ≤ ρ.mean g) :
    ∑ i, μ i * (transition G y).mean (f i) ≤
      (transition G y).mean (fun t => if t ∈ C then 0 else g t) := by
  rw [expect hex g]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hq)
  rw [mul_sum]
  refine sum_le_sum (fun i _ => ?_)
  by_cases hi : μ i = 0
  · simp [hi]
  rw [expect_zero hex (hf i hi),mul_left_comm]

open Classical in
theorem seed_unconditional (hs : s ∈ C) (hu : D.Inputs η u) (ha : α ≤ w)
    (hl : D.lo η s ≤ α) (hstat : Stationary (V s) (D.lo η s) (G.high s) w)
    (hz : ∀ i, seedWeights (V s) w i ≠ 0 → ∀ t ∈ C, f i t = 0)
    (hf : ∀ i, seedWeights (V s) w i ≠ 0 → ∀ t ∉ C, f i t ≤ u t i - α i)
    (safe : G.Admits D.m α η C x) (ex : G.MinimalExit C x a J q ρ)
    (joint : ∀ i, J ≠ {i}) :
    ∑ i, seedWeights (V s) w i * (transition G (force x a J)).mean (f i) ≤
      (transition G (force x a J)).mean (fun t =>
        if t ∈ C then 0 else G.live V t (u t) - V s w) :=
  uncondition ex.exit ex.positive.le hz (R.seed_raw hs hu ha hl hstat hf safe ex joint)

open Classical in
/-- Owner estimate on the actual unconditioned transition. It also
applies at zero hazard. -/
theorem owner_raw (hs : s ∈ C) (hu : D.Inputs η u) (ha : α ≤ w)
    (hl : D.lo η s ≤ α) (hw : Facing (V s) (D.lo η s) (G.high s) k w)
    (hk : w k = α k)
    (hfk : f k = fun t => if t ∈ C then 0 else u t k - α k)
    (hz : ∀ i, i ≠ k → weights (V s) w k seed i ≠ 0 → ∀ t ∈ C, f i t = 0)
    (hf : ∀ i, i ≠ k → weights (V s) w k seed i ≠ 0 → ∀ t ∉ C, f i t ≤ u t i - α i)
    (safe : G.Admits D.m α η C x) (zero : (G.response x k d).mean (f k) = 0) :
    ∑ i, weights (V s) w k seed i * (G.response x k d).mean (f i) ≤
      (G.response x k d).mean (fun t => if t ∈ C then 0 else G.live V t (u t) - V s w) := by
  obtain ⟨z,_⟩ := (joint x).some_mass
  let a := Function.update z k d
  have he : G.response x k d = transition G (force x a {k}) := by
    rw [response,force_one,show a k = d from Function.update_self _ _ _]
  have hi (t : S) (ht : t ∈ C) : f k t = 0 := by simp [hfk,ht]
  have hz' (i : I) (hn : weights (V s) w k seed i ≠ 0) (t : S) (ht : t ∈ C) :
      f i t = 0 := by
    by_cases h : i = k
    · exact h.symm ▸ hi t ht
    exact hz i h hn t ht
  rw [he] at zero ⊢
  by_cases hp : 0 < hazard G C (force x a {k})
  · have stay : ∀ K, K ⊂ ({k} : Finset I) → G.Stays C (force x a K) := by
      intro K hK
      have h₀ : K = ∅ := by
        apply card_eq_zero.mp
        have h₁ := card_lt_card hK
        rw [card_singleton] at h₁
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h₁)
      rw [h₀,show force x a ∅ = x by funext j; simp [force]]
      exact safe.1
    obtain ⟨π,ex⟩ := larger stay (singleton_nonempty k) hp
    rw [expect_zero ex.exit hi] at zero
    have hc := R.owner_conditional hs hu ha hl hw hk (fun t ht => by simp [hfk,ht])
      hf safe ex ((mul_eq_zero.mp zero).resolve_left hp.ne')
    exact uncondition ex.exit hp.le hz' hc
  have st := hazard_closed (le_of_not_gt hp)
  rw [zero_off (fun t ht => by simp only [ht,↓reduceIte]) st]
  apply sum_nonpos
  intro i _
  by_cases hn : weights (V s) w k seed i = 0
  · simp [hn]
  rw [zero_off (hz' i hn) st,mul_zero]

end MathEconLib.GameTheory.Stochastic.Game.SharedContact
end

/-! Uniform contact gaps. New exterior labels can start at the contact
itself. At a simultaneous birth the loss on exits from the entire pending
set absorbs a small overshoot by newly exterior siblings. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.SharedContact
open Filter Topology Finset Discounted Occupation Nested Morse Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C H : Finset S} {η c b g κ : ℝ} {D : G.Data}
    {ρ : Law S} {w α seed : I → ℝ} {u : S → I → ℝ} {V : S → (I → ℝ) → ℝ}
    {x : Mix A s} {a : Joint A s} {J : Finset I} {q : ℝ}
    {k : I} {d : A s k} {f : I → S → ℝ}

theorem finite_gap {v : S → ℝ} (h : ∀ t ∉ H, v t < b) :
    ∃ g : ℝ, 0 < g ∧ ∀ t ∉ H, v t < b - g := by
  have he : ∀ᶠ g : ℝ in 𝓝 0, ∀ t ∉ H, v t < b - g := by
    refine eventually_all.mpr fun t => eventually_all.mpr fun ht => ?_
    filter_upwards [eventually_lt_nhds (sub_pos.mpr (h t ht))] with r hr
    linarith only [hr]
  exact ((show ∀ᶠ g : ℝ in 𝓝[>] 0, 0 < g from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists

/-- Direct bound with the hazard measured on the old, possibly
larger, class. -/
theorem exterior_gap {v : S → ℝ} (p : Law S) (sub : C ⊆ H)
    (low : ∀ t ∉ C, v t ≤ b) (gap : ∀ t ∉ H, v t ≤ b - g) :
    p.mean (fun t => if t ∈ C then 0 else v t - b) ≤ -g * p.mean (outside H) := by
  rw [← Law.smul]
  apply Law.mono
  intro t
  by_cases ht : t ∈ C
  · simp [ht,outside,sub ht]
  by_cases hm : t ∈ H
  · simp [ht,outside,hm,low t ht]
  simp only [outside,ht,hm,↓reduceIte,mul_one]
  linarith only [gap t hm]

theorem direct_gap {v : S → ℝ} (p : Law S) (gap : ∀ t ∉ C, v t ≤ b - g) :
    p.mean (fun t => if t ∈ C then 0 else v t - b) ≤ -g * p.mean (outside C) := by
  rw [← Law.smul]
  apply Law.mono
  intro t
  by_cases ht : t ∈ C
  · simp [ht,outside]
  simp only [outside,ht,↓reduceIte,mul_one]
  linarith only [gap t ht]

theorem sibling_gap {v : S → ℝ} (p : Law S) (sub : C ⊆ H)
    (hg : 0 < g) (ratio : p.mean (outside C) ≤ κ * p.mean (outside H))
    (near : ∀ t ∈ H, t ∉ C → v t ≤ b + g)
    (low : ∀ t ∉ H, v t ≤ b - 2 * κ * g) :
    p.mean (fun t => if t ∈ C then 0 else v t - b) ≤ -g * p.mean (outside C) := by
  have ht : p.mean (fun t => if t ∈ C then 0 else v t - b) ≤
      p.mean (fun t => g * outside C t - (2*κ*g) * outside H t) := by
    apply Law.mono
    intro t
    by_cases hc : t ∈ C
    · simp [hc,outside,sub hc]
    by_cases hh : t ∈ H
    · simp only [hc,hh,outside,↓reduceIte,mul_one,mul_zero,sub_zero]
      linarith only [near t hh hc]
    simp only [hc,hh,outside,↓reduceIte,mul_one]
    linarith only [low t hh,hg]
  rw [Law.sub,Law.smul,Law.smul] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left ratio hg.le]

/-- At the seed the lower bound is retained for every later admissible
product with no higher coordinate minima. -/
def SeedGap (G : Game A) (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ)
    (C : Finset S) (w : I → ℝ) (u : S → I → ℝ) (b g : ℝ) : Prop :=
  ∀ α ≤ w, ∀ s ∈ C, ∀ x : Mix A s, G.Admits D.m α η C x →
    (∀ k d, (G.response x k d).mean (fun t =>
      if t ∈ C then 0 else G.live V t (u t) - b) ≤ -g * chance G C x k d) ∧
    ∀ a J q π, G.MinimalExit C x a J q π →
      π.mean (fun t => G.live V t (u t) - b) ≤ -g

theorem seed_gap_of_ratio
    (sub : C ⊆ H) (hg : 0 < g)
    (ratio : ∀ s ∈ C, ∀ x : Mix A s, G.Admits D.m w η H x →
      ∀ a J, (∀ K, K ⊂ J → G.Stays C (force x a K)) →
      hazard G C (force x a J) ≤ κ * hazard G H (force x a J))
    (near : ∀ t ∈ H, t ∉ C → G.live V t (u t) ≤ b + g)
    (low : ∀ t ∉ H, G.live V t (u t) ≤ b - 2 * κ * g) :
    SeedGap G D η V C w u b g := by
  intro α ha s hs x hx
  have safe : G.Admits D.m w η H x := ⟨hx.1.mono sub,
    fun i d => (hx.2 i d).trans (add_le_add_left (ha i) _)⟩
  have h (a : Joint A s) (J : Finset I) (st : ∀ K, K ⊂ J → G.Stays C (force x a K)) :=
    sibling_gap (transition G (force x a J)) sub hg (ratio s hs x safe a J st) near low
  constructor
  · intro k d
    obtain ⟨z,_⟩ := (joint x).some_mass
    let a := Function.update z k d
    have stay : ∀ K, K ⊂ ({k} : Finset I) → G.Stays C (force x a K) := by
      intro K hK
      have h₀ : K = ∅ := by
        apply card_eq_zero.mp
        have h₁ := card_lt_card hK
        rw [card_singleton] at h₁
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h₁)
      rw [h₀,show force x a ∅ = x by funext j; simp [force]]
      exact hx.1
    have he := h a {k} stay
    rw [force_one,show a k = d from Function.update_self _ _ _] at he
    exact he
  intro a J q π ex
  have he := h a J ex.stay
  rw [expect ex.exit,show (transition G (force x a J)).mean (outside C) = q from
    hazard_eq ex.exit,mul_comm (-g)] at he
  exact le_of_mul_le_mul_left he ex.positive

theorem seed_gap_near (P : Landscape D η c V)
    (bot : FiniteGraph.BottomIn (G.Edge D.m w (3 * η) H) H C)
    (near : ∀ t ∈ H, t ∉ C → G.live V t (u t) ≤ b)
    (low : ∀ t ∉ H, G.live V t (u t) < b) :
    ∃ g : ℝ, 0 < g ∧ ∀ᶠ v in 𝓝 u, SeedGap G D η V C w v b g := by
  obtain ⟨κ,hκ,ratio⟩ := bottom_ratio bot (show η < 3*η by linarith only [P.small.1])
  obtain ⟨δ,hδ,hl⟩ := finite_gap low
  let g := δ / (2 * κ)
  have hg : 0 < g := div_pos hδ (by positivity)
  have he : 2 * κ * g = δ := mul_div_cancel₀ _ (by positivity)
  have hc (t : S) : Continuous (fun v : S → I → ℝ => G.live V t (v t)) := by
    by_cases ht : G.Statewise t
    · simp only [live,ht,↓reduceIte]
      exact continuous_const
    simp only [live,ht,↓reduceIte]
    exact (P.potential.smooth t).continuous.comp (continuous_apply t)
  have h₁ : ∀ᶠ v in 𝓝 u, ∀ t ∈ H, t ∉ C → G.live V t (v t) ≤ b + g := by
    refine eventually_all.mpr fun t => eventually_all.mpr fun ht =>
      eventually_all.mpr fun hn => ?_
    exact ((hc t).tendsto u).eventually
      (ge_mem_nhds ((near t ht hn).trans_lt (lt_add_of_pos_right _ hg)))
  have h₂ : ∀ᶠ v in 𝓝 u, ∀ t ∉ H, G.live V t (v t) ≤ b - 2*κ*g := by
    rw [he]
    refine eventually_all.mpr fun t => eventually_all.mpr fun ht => ?_
    exact ((hc t).tendsto u).eventually (ge_mem_nhds (hl t ht))
  refine ⟨g,hg,?_⟩
  filter_upwards [h₁,h₂] with v hv hv'
  exact seed_gap_of_ratio bot.2.1 hg ratio hv hv'

theorem seed_bound (R : SharedContact D η c V C w)
    (hs : s ∈ C) (hu : D.Inputs η u) (ha : α ≤ w)
    (hl : D.lo η s ≤ α) (hstat : Stationary (V s) (D.lo η s) (G.high s) w)
    (hf : ∀ i, seedWeights (V s) w i ≠ 0 → ∀ t ∉ C, f i t ≤ u t i - α i)
    (safe : G.Admits D.m α η C x) (ex : G.MinimalExit C x a J q ρ)
    (joint : ∀ i, J ≠ {i}) (gap : SeedGap G D η V C w u (V s w) g) :
    ∑ i, seedWeights (V s) w i * ρ.mean (f i) ≤ -g :=
  (R.seed_raw hs hu ha hl hstat hf safe ex joint).trans ((gap α ha s hs x safe).2 a J q ρ ex)

theorem owner_bound (R : SharedContact D η c V C w)
    (hs : s ∈ C) (hu : D.Inputs η u) (ha : α ≤ w)
    (hl : D.lo η s ≤ α) (hw : Facing (V s) (D.lo η s) (G.high s) k w)
    (hk : w k = α k)
    (hfk : f k = fun t => if t ∈ C then 0 else u t k - α k)
    (hz : ∀ i, i ≠ k → weights (V s) w k seed i ≠ 0 → ∀ t ∈ C, f i t = 0)
    (hf : ∀ i, i ≠ k → weights (V s) w k seed i ≠ 0 → ∀ t ∉ C, f i t ≤ u t i - α i)
    (safe : G.Admits D.m α η C x) (zero : (G.response x k d).mean (f k) = 0)
    (gap : SeedGap G D η V C w u (V s w) g) :
    ∑ i, weights (V s) w k seed i * (G.response x k d).mean (f i) ≤
      -g * chance G C x k d :=
  (R.owner_raw hs hu ha hl hw hk hfk hz hf safe zero).trans ((gap α ha s hs x safe).1 k d)

/-- This applies throughout the replacement of the newly exterior
labels, including the initial endpoint on the old contact level. -/
theorem owner_moving (R : SharedContact D η c V C w)
    (hs : s ∈ C) (hu : D.Inputs η u) (ha : α ≤ w)
    (hl : D.lo η s ≤ α) (hw : Facing (V s) (D.lo η s) (G.high s) k w)
    (hk : w k = α k)
    (hfk : f k = fun t => if t ∈ C then 0 else u t k - α k)
    (hz : ∀ i, i ≠ k → weights (V s) w k seed i ≠ 0 → ∀ t ∈ C, f i t = 0)
    (hf : ∀ i, i ≠ k → weights (V s) w k seed i ≠ 0 → ∀ t ∉ C, f i t ≤ u t i - α i)
    (safe : G.Admits D.m α η C x) (zero : (G.response x k d).mean (f k) = 0)
    (sub : C ⊆ H) (low : ∀ t ∉ C, G.live V t (u t) ≤ V s w)
    (gap : ∀ t ∉ H, G.live V t (u t) ≤ V s w - g) :
    ∑ i, weights (V s) w k seed i * (G.response x k d).mean (f i) ≤
      -g * chance G H x k d :=
  (R.owner_raw hs hu ha hl hw hk hfk hz hf safe zero).trans
    (exterior_gap (G.response x k d) sub low gap)

end MathEconLib.GameTheory.Stochastic.Game.SharedContact

namespace MathEconLib.GameTheory.Stochastic.Game.Block
open Filter Topology SharedContact

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {C H : Finset S} {η c b : ℝ} {D : G.Data}
    {w : I → ℝ} {u : S → I → ℝ} {V : S → (I → ℝ) → ℝ}

theorem seed_gap (B : Block D η c V H C b w u) :
    ∃ g : ℝ, 0 < g ∧ ∀ᶠ v in 𝓝 u, SeedGap G D η V C w v b g := by
  refine seed_gap_near B.land B.bottom (fun t ht _ => ?_) B.low
  simp [live,B.unsolved t ht,B.fixed t ht,B.level t ht]

end MathEconLib.GameTheory.Stochastic.Game.Block
end

/-! The birth contact has a stationary gradient. Its diagonal
need not vanish, even when it is used as an owner contact. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.SharedContact
open Filter Topology Finset Discounted Occupation Nested Morse Game.Top

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C H : Finset S} {η c b g κ : ℝ} {D : G.Data}
    {ρ : Law S} {w α seed : I → ℝ} {u : S → I → ℝ} {V : S → (I → ℝ) → ℝ}
    {x : Mix A s} {a : Joint A s} {J : Finset I} {q : ℝ}
    {k : I} {d : A s k} {f : I → S → ℝ}

theorem direct_seed_gap (h : ∀ t ∉ C, G.live V t (u t) ≤ b - g) :
    SeedGap G D η V C w u b g := by
  intro α ha s hs x hx
  refine ⟨fun i d => direct_gap (G.response x i d) h,fun a J q π ex => ?_⟩
  have he := direct_gap (transition G (force x a J)) h
  rw [expect ex.exit,show (transition G (force x a J)).mean (outside C) = q from
    hazard_eq ex.exit,mul_comm (-g)] at he
  exact le_of_mul_le_mul_left he ex.positive

variable (R : SharedContact D η c V C w)
include R

open Classical in
theorem seed_owner_bound
    (hs : s ∈ C) (hu : D.Inputs η u) (ha : α ≤ w)
    (hl : D.lo η s ≤ α) (hstat : Stationary (V s) (D.lo η s) (G.high s) w)
    (hk : w k = α k)
    (hfk : f k = fun t => if t ∈ C then 0 else u t k - α k)
    (hz : ∀ i, i ≠ k → seedWeights (V s) w i ≠ 0 → ∀ t ∈ C, f i t = 0)
    (hf : ∀ i, i ≠ k → seedWeights (V s) w i ≠ 0 → ∀ t ∉ C, f i t ≤ u t i - α i)
    (safe : G.Admits D.m α η C x) (zero : (G.response x k d).mean (f k) = 0)
    (gap : SeedGap G D η V C w u (V s w) g) :
    ∑ i, seedWeights (V s) w i * (G.response x k d).mean (f i) ≤
      -g * chance G C x k d := by
  refine le_trans ?_ ((gap α ha s hs x safe).1 k d)
  obtain ⟨z,_⟩ := (joint x).some_mass
  let a := Function.update z k d
  have he : G.response x k d = transition G (force x a {k}) := by
    rw [response,force_one,show a k = d from Function.update_self _ _ _]
  have hi (t : S) (ht : t ∈ C) : f k t = 0 := by simp [hfk,ht]
  have hz' (i : I) (hn : seedWeights (V s) w i ≠ 0) (t : S) (ht : t ∈ C) : f i t = 0 := by
    by_cases h : i = k
    · exact h.symm ▸ hi t ht
    exact hz i h hn t ht
  rw [he] at zero ⊢
  by_cases hp : 0 < hazard G C (force x a {k})
  · have stay : ∀ K, K ⊂ ({k} : Finset I) → G.Stays C (force x a K) := by
      intro K hK
      have h₀ : K = ∅ := by
        apply card_eq_zero.mp
        have h₁ := card_lt_card hK
        rw [card_singleton] at h₁
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h₁)
      rw [h₀,show force x a ∅ = x by funext j; simp [force]]
      exact safe.1
    obtain ⟨π,ex⟩ := larger stay (singleton_nonempty k) hp
    rw [expect_zero ex.exit hi] at zero
    have neutral (i : I) (h : ({k} : Finset I) = {i}) : π.mean (offset w u i) = 0 := by
      have eq := singleton_inj.mp h
      subst i
      refine (π.congr_support (g := f k) ?_).trans ((mul_eq_zero.mp zero).resolve_left hp.ne')
      intro t ht
      simp [offset,hk,hfk,ex.exit.outside hp t ht]
    have hd := R.exit_deriv hs hu ha safe ex neutral
    refine uncondition ex.exit hp.le hz' (le_trans ?_
      ((hstat.seed_le_deriv (fun i => (R.box s hs i).2) hl ha (R.mean_bound hu π s)).trans hd))
    refine sum_le_sum fun i _ => ?_
    by_cases hi' : seedWeights (V s) w i = 0
    · simp [hi']
    have huv : π.mean (f i) ≤ π.mean (fun t => u t i - α i) := by
      apply Law.mono_support
      intro t ht
      by_cases h : i = k
      · subst i
        simp [hfk,ex.exit.outside hp t ht]
      exact hf i h hi' t (ex.exit.outside hp t ht)
    rw [Law.sub,Law.const] at huv
    exact mul_le_mul_of_nonneg_left huv (seedWeights_nonneg _ _ _)
  have st := hazard_closed (le_of_not_gt hp)
  rw [zero_off (fun t ht => by simp only [ht,↓reduceIte]) st]
  apply sum_nonpos
  intro i _
  by_cases hn : seedWeights (V s) w i = 0
  · simp [hn]
  rw [zero_off (hz' i hn) st,mul_zero]

theorem joint_loss {L : Finset I}
    (hs : s ∈ C) (hu : D.Inputs η u) (ha : α ≤ w)
    (hl : D.lo η s ≤ α) (hstat : Stationary (V s) (D.lo η s) (G.high s) w)
    (support : ∀ i, seedWeights (V s) w i ≠ 0 → i ∈ L)
    (hf : ∀ i, seedWeights (V s) w i ≠ 0 → ∀ t ∉ C, f i t ≤ u t i - α i)
    (safe : G.Admits D.m α η C x)
    (gap : SeedGap G D η V C w u (V s w) g) (hg : 0 < g) :
    JointLoss G C s (fun t => ∑ i ∈ L, seedWeights (V s) w i * f i t) x := by
  intro a J q π ex hj
  rw [mean_linear]
  have eq : ∑ i ∈ L, seedWeights (V s) w i * π.mean (f i) =
      ∑ i, seedWeights (V s) w i * π.mean (f i) := by
    apply sum_subset (subset_univ L)
    intro i _ hi
    have h : seedWeights (V s) w i = 0 := by_contra (fun hn => hi (support i hn))
    rw [h,zero_mul]
  rw [eq]
  exact (R.seed_bound hs hu ha hl hstat hf safe ex hj gap).trans_lt (neg_neg_of_pos hg)

end MathEconLib.GameTheory.Stochastic.Game.SharedContact
end
