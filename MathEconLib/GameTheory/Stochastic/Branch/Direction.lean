/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Branch.Basic
public import MathEconLib.GameTheory.Stochastic.Nested.Basic

/-!
# Exit directions after a restriction of the state set

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

/-! The directional inequality only needs the potentials to agree
near the inherited contact. This allows a contraction to remove states
from a communicating family before new labels are selected. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Filter Topology Finset Correction Discounted Occupation Nested Morse Game.Top

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C H : Finset S} {η c b g : ℝ} {D : G.Data}
    {ρ : Law S} {w α seed : I → ℝ} {u : S → I → ℝ} {V : S → (I → ℝ) → ℝ}
    {x : Mix A s} {a : Joint A s} {J : Finset I} {q : ℝ}
    {k : I} {d : A s k} {f : I → S → ℝ}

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
  have hd := R.land.potential.direction R.unsolved R.box hp R.land.small.2.le hu
    (R.agree s hs) hs (ex.departure hp safe' neutral)
  have ho (i : I) : ρ.mean (offset w u i) = ρ.mean (fun t => u t i) - w i := by
    unfold offset
    rw [Law.sub,Law.const]
  rw [Law.sub, Law.const]
  simp_rw [ho] at hd
  exact hd

theorem mean_bound (hu : D.Inputs η u) (ρ : Law S) (s : S) :
    (fun i => ρ.mean (fun t => u t i)) ≤ G.high s := by
  intro i
  exact (ρ.mono (f := fun t => u t i) (g := fun _ => G.B + 1)
    (fun t => ((hu.box R.land.small.1.le t) i).2)).trans_eq (ρ.const _)

/-! Quantitative estimates for unconditioned transitions. The owner
identity is imposed only on the unilateral action being tested. -/

omit R [Fintype I] [DecidableEq I] in
private theorem coord_le (hu : ∀ t, 0 < ρ.mass t → f k t ≤ u t k - α k) :
    ρ.mean (f k) ≤ ρ.mean (fun t => u t k) - α k := by
  simpa only [Law.sub,Law.const] using ρ.mono_support hu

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
  · obtain ⟨π,ex⟩ := larger (safe.1.proper_singleton a k) (singleton_nonempty k) hp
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

end SharedContact

/-! Uniform contact gaps. New exterior labels can start at the contact
itself. At a simultaneous birth the loss on exits from the entire pending
set absorbs a small overshoot by newly exterior siblings. -/
namespace SharedContact

open Classical in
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

open Classical in
theorem direct_gap {v : S → ℝ} (p : Law S) (gap : ∀ t ∉ C, v t ≤ b - g) :
    p.mean (fun t => if t ∈ C then 0 else v t - b) ≤ -g * p.mean (outside C) := by
  rw [← Law.smul]
  apply Law.mono
  intro t
  by_cases ht : t ∈ C
  · simp [ht,outside]
  simp only [outside,ht,↓reduceIte,mul_one]
  linarith only [gap t ht]

open Classical in
/-- At the seed the lower bound is retained for every later admissible
product with no higher coordinate minima. -/
def SeedGap (G : Game A) (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ)
    (C : Finset S) (w : I → ℝ) (u : S → I → ℝ) (b g : ℝ) : Prop :=
  ∀ α ≤ w, ∀ s ∈ C, ∀ x : Mix A s, G.Admits D.m α η C x →
    (∀ k d, (G.response x k d).mean (fun t =>
      if t ∈ C then 0 else G.live V t (u t) - b) ≤ -g * chance G C x k d) ∧
    ∀ a J q π, G.MinimalExit C x a J q π →
      π.mean (fun t => G.live V t (u t) - b) ≤ -g

theorem seed_bound (R : SharedContact D η c V C w)
    (hs : s ∈ C) (hu : D.Inputs η u) (ha : α ≤ w)
    (hl : D.lo η s ≤ α) (hstat : Stationary (V s) (D.lo η s) (G.high s) w)
    (hf : ∀ i, seedWeights (V s) w i ≠ 0 → ∀ t ∉ C, f i t ≤ u t i - α i)
    (safe : G.Admits D.m α η C x) (ex : G.MinimalExit C x a J q ρ)
    (joint : ∀ i, J ≠ {i}) (gap : SeedGap G D η V C w u (V s w) g) :
    ∑ i, seedWeights (V s) w i * ρ.mean (f i) ≤ -g :=
  (R.seed_raw hs hu ha hl hstat hf safe ex joint).trans ((gap α ha s hs x safe).2 a J q ρ ex)

end SharedContact

namespace Block
open SharedContact

open Classical in
theorem seed_gap (B : Block D η c V H C b w u) :
    ∃ g : ℝ, 0 < g ∧ ∀ᶠ v in 𝓝 u, SeedGap G D η V C w v b g := by
  let f (t : S) := G.live V t (u t) - b
  have zero (t : S) (ht : t ∈ H) : f t = 0 := by
    simp [f, live, B.unsolved t ht, B.fixed t ht, B.level t ht]
  obtain ⟨d,hd,loss⟩ := bottom_loss B.bottom
    (show η < 3 * η by linarith only [B.land.small.1]) f zero
    (fun t ht => sub_neg.mpr (B.low t ht))
  have near : ∀ᶠ v in 𝓝 u, ∀ t, G.live V t (v t) - b ≤ f t + d/2 := by
    refine eventually_all.mpr fun t => ?_
    have cont : Continuous (fun v : S → I → ℝ => G.live V t (v t)) := by
      by_cases ht : G.Statewise t
      · simp only [live,ht,↓reduceIte]
        exact continuous_const
      simp only [live,ht,↓reduceIte]
      exact (B.land.potential.smooth t).continuous.comp (continuous_apply t)
    exact ((cont.sub continuous_const).tendsto u).eventually
      (ge_mem_nhds (lt_add_of_pos_right (f t) (half_pos hd)))
  refine ⟨d/2,half_pos hd,?_⟩
  filter_upwards [near] with v hv
  intro α ha s hs x hx
  have safe : G.Admits D.m w η C x :=
    ⟨hx.1, fun i z => (hx.2 i z).trans (add_le_add_left (ha i) _)⟩
  have bound (a : Joint A s) (J : Finset I) (st : ∀ K, K ⊂ J → G.Stays C (force x a K)) :
      (transition G (force x a J)).mean
        (fun t => if t ∈ C then 0 else G.live V t (v t) - b) ≤
      -(d/2) * hazard G C (force x a J) := by
    have point (t) : (if t ∈ C then 0 else G.live V t (v t) - b) ≤ f t + d/2 * outside C t := by
      by_cases ht : t ∈ C
      · simp [ht, outside, zero t (B.sub ht)]
      simpa [outside, ht] using hv t
    have av := (transition G (force x a J)).mono point
    rw [Law.add, Law.smul] at av
    unfold hazard at *
    linarith only [av, loss s hs x safe a J st]
  constructor
  · intro k z
    obtain ⟨y,_⟩ := (joint x).some_mass
    let a := Function.update y k z
    have h := bound a {k} (hx.1.proper_singleton a k)
    rw [force_one,show a k = z from Function.update_self _ _ _] at h
    exact h
  intro a J q π ex
  have h := bound a J ex.stay
  rw [expect ex.exit,hazard_eq ex.exit,mul_comm (-(d/2))] at h
  exact le_of_mul_le_mul_left h ex.positive

end Block

/-! The birth contact has a stationary gradient. Its diagonal
need not vanish, even when it is used as an owner contact. -/
namespace SharedContact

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
  · obtain ⟨π,ex⟩ := larger (safe.1.proper_singleton a k) (singleton_nonempty k) hp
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

end SharedContact

end MathEconLib.GameTheory.Stochastic.Game
end
