/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.Probability.ProductLoss

/-!
# Isolation

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

/-! The neighborhood inference of Nested tests §5. Parameters can include
the mixed profile, labels and a positive cutoff. Continuity of the corner
scores is a hypothesis, so taking the cutoff through zero is not automatic. -/
noncomputable section
namespace MathEconLib.Probability.Isolation
open Filter Finset Topology ExitRatio RareGroups
variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)]
variable {P : Type} [MetricSpace P]

/-- At each corner g is the probability of exit and F the unnormalized
weighted excess, including any density factors. The regret function is
evaluated for every pure action of each player. -/
structure Model (A : I → Type) (P : Type) [MetricSpace P] where
  /-- Parameter-dependent array of marginal weights. -/
  x : P → Marginals A
  /-- Nonnegative exit weight on each joint outcome. -/
  g : Corner A → ℝ
  /-- Contribution of an outcome to the quantity being bounded. -/
  F : P → Corner A → ℝ
  /-- Gap associated with each coordinate choice. -/
  gap : P → (Σ i, A i) → ℝ
  box : ∀ z, InBox (x z)
  pos : ∀ q, 0 ≤ g q
  inactive : ∀ z q, g q = 0 → F z q = 0
  cx : ∀ i d, Continuous fun z => x z i d
  cf : ∀ q, Continuous fun z => F z q
  cg : ∀ u, Continuous fun z => gap z u

namespace Model
variable (m : Model A P)

/-- Every active coordinate choice has small gap. -/
def Near (z : P) (e : ℝ) : Prop :=
  ∀ u : Σ i, A i, m.x z u.1 u.2 ≠ 0 → m.gap z u ≤ e

/-- Only minimal exits whose changed actions are optimal need to be tested. -/
def Tested (z : P) : Prop :=
  ∀ s ∈ groups (m.x z) m.g, Minimal (groups (m.x z) m.g) s →
    (∀ u ∈ s, m.gap z u ≤ 0) → coeff (m.x z) m.g (m.x z) (m.F z) s < 0

/-- Product-weighted exit mass. -/
def hazard (z : P) := prob m.g (m.x z)
/-- Product-weighted excess. -/
def excess (z : P) := prob (m.F z) (m.x z)

theorem sequence {z : P} (test : m.Tested z) {y : ℕ → P} {e : ℕ → ℝ}
    (ly : Tendsto y atTop (𝓝 z)) (le : Tendsto e atTop (𝓝 0)) (br : ∀ k, m.Near (y k) (e k)) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ k in atTop, m.excess (y k) ≤ -b * m.hazard (y k) := by
  refine product_loss (m.x z) (fun k => m.x (y k)) m.g (m.box z) (fun _ => m.box _) m.pos
    (fun i d => ((m.cx i d).tendsto z).comp ly) (fun k => m.F (y k)) (m.F z)
    (fun q => ((m.cf q).tendsto z).comp ly) (fun k => m.inactive (y k)) ?_
  intro s hs minimal
  by_cases all : ∀ u ∈ s, m.gap z u ≤ 0
  · exact Or.inl (test s hs minimal all)
  · push Not at all
    obtain ⟨u, hu, pos⟩ := all
    right
    have tend : Tendsto (fun k => m.gap (y k) u - e k) atTop (𝓝 (m.gap z u - 0)) :=
      (((m.cg u).tendsto z).comp ly).sub le
    filter_upwards [tend.eventually (lt_mem_nhds (sub_pos.mpr pos))] with k hk
    have hz : m.x (y k) u.1 u.2 = 0 := by
      by_contra hn
      exact (not_lt_of_ge (br k u hn)) (sub_pos.mp hk)
    exact prod_eq_zero hu (by simp [factors, hz])

/-- Local bound on excess in terms of exit mass. -/
def Local (z : P) (b : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 z, m.Near y b → m.excess y ≤ -b * m.hazard y

theorem shrink {z : P} {a b : ℝ} (ab : a ≤ b) (h : m.Local z b) : m.Local z a := by
  apply h.mono
  intro y hy n
  exact (hy (fun u hu => (n u hu).trans ab)).trans
    (mul_le_mul_of_nonneg_right (neg_le_neg ab) (prob_nonneg m.pos (m.box y)))

theorem local_bound {z : P} (test : m.Tested z) : ∃ b : ℝ, 0 < b ∧ m.Local z b := by
  by_contra fail
  let e (k : ℕ) := 1 / ((k : ℝ) + 1)
  have pe (k) : 0 < e k := by unfold e; positivity
  have le : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have bad (k : ℕ) : ∃ y : P, dist y z < e k ∧ m.Near y (e k) ∧
      -e k * m.hazard y < m.excess y := by
    by_contra hn
    refine fail ⟨e k, pe k, ?_⟩
    filter_upwards [Metric.ball_mem_nhds z (pe k)] with y hy
    intro n
    exact le_of_not_gt fun h => hn ⟨y, Metric.mem_ball.mp hy, n, h⟩
  choose y disty ny worse using bad
  have ly : Tendsto y atTop (𝓝 z) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    exact (le.eventually (gt_mem_nhds hδ)).mono fun k hk => (disty k).trans hk
  obtain ⟨b, pb, works⟩ := m.sequence test ly le ny
  obtain ⟨k, hk, ek⟩ := (works.and (le.eventually (gt_mem_nhds pb))).exists
  exact (not_lt_of_ge (hk.trans
    (mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt ek))
      (prob_nonneg m.pos (m.box (y k)))))) (worse k)

/-- Common strict loss per exit and common best-response tolerance in
a neighborhood of any compact family passing the minimal exit tests. -/
theorem neighborhood {Z : Set P} (hc : IsCompact Z) (tests : ∀ z ∈ Z, m.Tested z) :
    ∃ b : ℝ, 0 < b ∧ ∀ z ∈ Z, m.Local z b := by
  refine hc.induction_on (p := fun s => ∃ b : ℝ, 0 < b ∧ ∀ z ∈ s, m.Local z b)
    ⟨1, zero_lt_one, by simp⟩ ?_ ?_ ?_
  · rintro s t sub ⟨b, pb, h⟩
    exact ⟨b, pb, fun z hz => h z (sub hz)⟩
  · rintro s t ⟨b, pb, hs⟩ ⟨c, pc, ht⟩
    refine ⟨min b c, lt_min pb pc, ?_⟩
    rintro z (h | h)
    · exact m.shrink (min_le_left _ _) (hs z h)
    · exact m.shrink (min_le_right _ _) (ht z h)
  · intro z hz
    obtain ⟨b, pb, near⟩ := m.local_bound (tests z hz)
    obtain ⟨U, sub, op, mem⟩ := mem_nhds_iff.mp near
    exact ⟨U, mem_nhdsWithin_of_mem_nhds (op.mem_nhds mem), b, pb,
      fun y hy => mem_of_superset (op.mem_nhds hy) sub⟩

theorem isolation {Z : Set P} (hc : IsCompact Z) (tests : ∀ z ∈ Z, m.Tested z) :
    ∀ z ∈ Z, ∀ᶠ y in 𝓝 z, m.Near y 0 → 0 ≤ m.excess y → m.hazard y = 0 := by
  obtain ⟨b, pb, local'⟩ := m.neighborhood hc tests
  intro z hz
  filter_upwards [local' z hz] with y hy
  intro best pos
  have hi := pos.trans (hy fun u hu => (best u hu).trans pb.le)
  exact le_antisymm (le_of_not_gt fun t => not_lt_of_ge hi
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pb) t)) (prob_nonneg m.pos (m.box y))

end Model
end MathEconLib.Probability.Isolation
