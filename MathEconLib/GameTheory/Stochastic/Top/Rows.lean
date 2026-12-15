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
# Local score perturbations and exit tests

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Top
open Finset Filter Topology Discounted Game.Occupation
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}

/-- Indicator of the complement of the state set. -/
def outside (C : Finset S) (t : S) : ℝ := if t ∈ C then 0 else 1

/-- Probability of leaving the set in one step. -/
def hazard (G : Game A) (C : Finset S) {s : S} (x : Mix A s) :=
  (transition G x).mean (outside C)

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

/-- A positive sequence decreasing to zero. -/
def scale (n : ℕ) := 1 / ((n : ℝ)+1)
theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
theorem scale_limit : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- Persistence in one state under a continuous one-parameter perturbation. -/
def Robust (C : Finset S) (g : ∀ s, Index.Score A s) (Z : ∀ s, Set (Mix A s)) : Prop :=
  ∀ s ∈ C, ∀ (U : Set (Mix A s)), (∀ x ∈ Z s, U ∈ 𝓝 x) →
    ∀ Δ : ℝ → Index.Score A s, Continuous (fun q : ℝ × Mix A s => Δ q.1 q.2) →
      Δ 0 = 0 → ∀ᶠ t in 𝓝 (0 : ℝ), ∃ x ∈ U, x ∈ Index.eqSet (g s + Δ t)

section
variable (G : Game A) (c : I → ℝ)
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

/-- Successor bias plus the weighted current reward difference. -/
def adjustment (s : S) (i : I) (γ : ℝ) (a : Joint A s) :=
  (G.move s a).mean (bias G m i γ) + γ * (G.reward s a i - c i)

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
  exact fun s hs => stable s (hB.2.1 hs)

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
