/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.Probability.FinDist.Law

/-!
# A uniform loss bound from minimal departures

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).

Assign each outcome of positive exit weight to one minimal set of coordinates
that can cause an exit. Conditional on those coordinates, this part of the
payoff agrees with the full payoff at the reference distribution. Its strict
sign therefore persists nearby, even when other causes of exit overlap.
-/

@[expose] public section

noncomputable section
namespace MathEconLib.Probability.Isolation
open Filter Finset Topology
variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)]
variable {P : Type} [TopologicalSpace P]

/-- A continuous family of product distributions, with an exit weight,
a payoff supported on exits, and a tolerance test for each coordinate. -/
structure Model (A : I → Type) (P : Type) [TopologicalSpace P] [∀ i, Fintype (A i)] where
  /-- Independent marginal laws. -/
  x : P → ∀ i, Law (A i)
  /-- Nonnegative exit weight on each joint outcome. -/
  g : (∀ i, A i) → ℝ
  /-- Payoff before conditioning on exit. -/
  F : P → (∀ i, A i) → ℝ
  /-- Gap associated with each coordinate choice. -/
  gap : P → (Σ i, A i) → ℝ
  pos : ∀ q, 0 ≤ g q
  inactive : ∀ z q, g q = 0 → F z q = 0
  cx : Continuous x
  cf : Continuous F
  cg : ∀ u, Continuous fun z => gap z u

namespace Model
variable (m : Model A P)

/-- Every active coordinate choice has small gap. -/
def Near (z : P) (e : ℝ) : Prop :=
  ∀ u : Σ i, A i, (m.x z u.1).mass u.2 ≠ 0 → m.gap z u ≤ e

/-- Product-weighted exit mass. -/
def hazard (z : P) := Law.mean (FinDist.productD (m.x z)) m.g
/-- Product-weighted excess. -/
def excess (z : P) := Law.mean (FinDist.productD (m.x z)) (m.F z)

/-- These choices can cause an exit and no proper subset can. -/
def Trigger (z : P) (a : ∀ i, A i) (J : Finset I) :=
  (∀ i ∈ J, (m.x z i).mass (a i) = 0) ∧
  0 < Law.mean (FinDist.productD (pin (m.x z) a J)) m.g ∧
  ∀ K, K ⊂ J → Law.mean (FinDist.productD (pin (m.x z) a K)) m.g ≤ 0

/-- Only minimal exits using choices with nonpositive gaps need to be tested. -/
def Tested (z : P) : Prop :=
  ∀ a J, m.Trigger z a J → (∀ i ∈ J, m.gap z ⟨i,a i⟩ ≤ 0) →
    Law.mean (FinDist.productD (pin (m.x z) a J)) (m.F z) < 0

theorem assign (z : P) (a : ∀ i, A i) : ∃ J, 0 < m.g a → m.Trigger z a J := by
  classical
  by_cases ha : 0 < m.g a
  · let L := univ.filter fun i => (m.x z i).mass (a i) = 0
    let E := L.powerset.filter fun J => 0 < Law.mean (FinDist.productD (pin (m.x z) a J)) m.g
    have hp : 0 < Law.mass (FinDist.productD (pin (m.x z) a L)) a := by
      refine prod_pos fun i _ => ?_
      change 0 < (pin (m.x z) a L i).mass (a i)
      by_cases hi : i ∈ L
      · simp only [pin,hi,↓reduceIte,pointMass,Law.mass,zero_lt_one]
      rw [pin,ite_eq_right hi]
      exact ((m.x z i).pos _).lt_of_ne fun h => hi (mem_filter.mpr ⟨mem_univ _,h.symm⟩)
    have he : L ∈ E := mem_filter.mpr ⟨mem_powerset_self _, (mul_pos hp ha).trans_le
      (single_le_sum (f := fun b => Law.mass (FinDist.productD (pin (m.x z) a L)) b * m.g b)
        (fun _ _ => mul_nonneg (Law.pos _ _) (m.pos _)) (mem_univ a))⟩
    obtain ⟨J,hJ,hmin⟩ := exists_min_image E card ⟨_,he⟩
    obtain ⟨sub,pos⟩ := mem_filter.mp hJ
    have h := mem_powerset.mp sub
    refine ⟨J,fun _ => ⟨fun _ hi => (mem_filter.mp (h hi)).2,pos,fun K hk => ?_⟩⟩
    exact le_of_not_gt fun hk' => (card_lt_card hk).not_ge
      (hmin K (mem_filter.mpr ⟨mem_powerset.mpr (hk.1.trans h),hk'⟩))
  exact ⟨∅,fun h => (ha h).elim⟩

/-- Local bound on excess in terms of exit mass. -/
def Local (z : P) (b : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 z, m.Near y b → m.excess y ≤ -b * m.hazard y

theorem local_bound {z : P} (test : m.Tested z) :
    ∀ᶠ v : ℝ × P in 𝓝 (0, z), m.Near v.2 v.1 → m.excess v.2 ≤ -v.1 * m.hazard v.2 := by
  classical
  choose tag ht using m.assign z
  let part (J : Finset I) (v : ℝ × P) (q : ∀ i, A i) :=
    if tag q = J then m.F v.2 q + v.1 * m.g q else 0
  have bound : ∀ᶠ v : ℝ × P in 𝓝 (0, z), ∀ J a, m.Near v.2 v.1 →
      0 < Law.mass (FinDist.productD (m.x v.2)) a →
      Law.mean (FinDist.productD (pin (m.x v.2) a J)) (part J v) ≤ 0 := by
    refine eventually_all.mpr fun J => eventually_all.mpr fun a => ?_
    by_cases h : m.Trigger z a J
    · by_cases ok : ∀ i ∈ J, m.gap z ⟨i,a i⟩ ≤ 0
      · have strict : Law.mean (FinDist.productD (pin (m.x z) a J)) (part J (0,z)) < 0 := by
          refine lt_of_eq_of_lt (Law.congr_support _ ?_) (test a J h ok)
          intro q hq
          rcases (m.pos q).eq_or_lt with hz | hp
          · simp [part,m.inactive _ _ hz.symm]
          have tr := ht q hp
          have sub : tag q ⊆ J := by
            intro i hi
            by_contra hn
            have hpos := productD_pos hq i
            rw [pin,ite_eq_right hn,tr.1 i hi] at hpos
            exact lt_irrefl _ hpos
          have eq : tag q = J := by
            by_contra hn
            have pos := tr.2.1
            rw [pin_congr (pin_agree hq) _ sub] at pos
            exact pos.not_ge (h.2.2 _ (Finset.ssubset_iff_subset_ne.mpr ⟨sub,hn⟩))
          simp [part,eq]
        have cp : Continuous (fun v : ℝ × P => pin (m.x v.2) a J) := by
          refine continuous_pi fun i => ?_
          by_cases hi : i ∈ J
          · simp [pin,hi,continuous_const]
          simp only [pin,hi,↓reduceIte]
          exact (continuous_apply i).comp (m.cx.comp continuous_snd)
        have cf : Continuous (part J) := by
          refine continuous_pi fun q => ?_
          by_cases eq : tag q = J
          · simp only [part,eq,↓reduceIte]
            exact ((continuous_apply q).comp (m.cf.comp continuous_snd)).add
              (continuous_fst.mul continuous_const)
          simp [part,eq,continuous_const]
        exact (((cont_product_mean cp cf).tendsto (0,z)).eventually
          (gt_mem_nhds strict)).mono fun _ h _ _ => h.le
      push Not at ok
      obtain ⟨i,hi,lt⟩ := ok
      have cg := (m.cg ⟨i,a i⟩).comp (continuous_snd (X := ℝ))
      filter_upwards [(continuous_fst.tendsto (0,z)).eventually_lt (cg.tendsto (0,z)) lt]
        with v hv near ha
      exact (hv.not_ge (near ⟨i,a i⟩ (productD_pos ha i).ne')).elim
    refine Eventually.of_forall fun v _ _ => (Law.mono_support _ ?_).trans (Law.const _ 0).le
    intro q hq
    by_cases eq : tag q = J
    · rcases (m.pos q).eq_or_lt with hz | hp
      · simp [part,m.inactive _ _ hz.symm,hz.symm]
      have tr := ht q hp
      rw [eq] at tr
      have same := pin_agree hq
      refine (h ⟨fun i hi => by rw [← same i hi]; exact tr.1 i hi,?_,?_⟩).elim
      · rw [← pin_congr same _ (Subset.refl _)]
        exact tr.2.1
      intro K hk
      rw [← pin_congr same _ hk.1]
      exact tr.2.2 K hk
    simp [part,eq]
  filter_upwards [bound] with v hv near
  have sum := sum_nonpos (s := univ) (f := fun J =>
      Law.mean (FinDist.productD (m.x v.2)) (part J v)) (fun J _ => by
    rw [mean_resample _ J]
    exact (Law.mono_support _ (hv J · near)).trans (Law.const _ 0).le)
  rw [Law.sum _ _ (fun J => part J v)] at sum
  simp only [part,sum_ite_eq,mem_univ,↓reduceIte,Law.add,Law.smul] at sum
  rw [neg_mul]
  exact le_neg_iff_add_nonpos_right.mpr sum

theorem shrink {z : P} {a b : ℝ} (ab : a ≤ b) (h : m.Local z b) : m.Local z a := by
  apply h.mono
  intro y hy n
  exact (hy (fun u hu => (n u hu).trans ab)).trans
    (mul_le_mul_of_nonneg_right (neg_le_neg ab) (Law.nonneg _ m.pos))

/-- Common strict loss and common tolerance around a compact set of tested points. -/
theorem neighborhood {Z : Set P} (hc : IsCompact Z) (tests : ∀ z ∈ Z, m.Tested z) :
    ∃ b : ℝ, 0 < b ∧ ∀ z ∈ Z, m.Local z b := by
  have h : ∀ᶠ b in 𝓝 (0 : ℝ), ∀ z ∈ Z, m.Local z b := by
    refine hc.eventually_forall_of_forall_eventually fun z hz => ?_
    filter_upwards [(m.local_bound (tests z hz)).eventually_nhds] with v hv
    exact ((continuous_const.prodMk continuous_id).tendsto v.2).eventually
      (show ∀ᶠ w : ℝ × P in 𝓝 (v.1,v.2), m.Near w.2 w.1 →
        m.excess w.2 ≤ -w.1 * m.hazard w.2 from hv)
  exact ((show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from self_mem_nhdsWithin).and
    (h.filter_mono nhdsWithin_le_nhds)).exists

theorem isolation {Z : Set P} (hc : IsCompact Z) (tests : ∀ z ∈ Z, m.Tested z) :
    ∀ z ∈ Z, ∀ᶠ y in 𝓝 z, m.Near y 0 → 0 ≤ m.excess y → m.hazard y = 0 := by
  obtain ⟨b, pb, local'⟩ := m.neighborhood hc tests
  intro z hz
  filter_upwards [local' z hz] with y hy
  intro best pos
  have hi := pos.trans (hy fun u hu => (best u hu).trans pb.le)
  exact le_antisymm (le_of_not_gt fun t => not_lt_of_ge hi
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pb) t)) (Law.nonneg _ m.pos)

end Model
end MathEconLib.Probability.Isolation
