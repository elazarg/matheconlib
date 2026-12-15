/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Discounted.Uniform
public import MathEconLib.ForMathlib.Analysis.Variation.Crossings
public import MathEconLib.ForMathlib.Analysis.Variation.Motion

/-!
# Variation

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

/-! Bounded variation of the discounted independent-opponent values.
An algebraic derivation determines feasible directions in almost all of the
original real optimization problems. The discount forces every value direction
to vanish, giving a polynomial relation and then a variation bound. -/

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Discounted
open Filter Finset Topology Variation

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable (G : Game A) (i : I)

private theorem no_motion {γ : ℝ} (hγ : 0 < γ) (v : S → ℝ)
    (h : ∀ s : S, ∀ δ : ℝ, 0 < δ → ∀ᶠ t : ℝ in 𝓝 0,
      ∃ y : Mix A s, ∀ d, -(δ * |t|) ≤
        (1 + γ) * (value G i γ s + t * v s) -
        (play i y d).mean (payoff G i γ (fun r => value G i γ r + t * v r) s))
    (r : S) : v r = 0 := by
  by_contra hv
  obtain ⟨s, _, hs⟩ := exists_max_image univ (fun b => |v b|) ⟨r, mem_univ r⟩
  let M := |v s|
  have hm : 0 < M := (abs_pos.mpr hv).trans_le (hs r (mem_univ r))
  let δ := γ * M / 2
  have hd : 0 < δ := half_pos (mul_pos hγ hm)
  have he : ∀ᶠ t : ℝ in 𝓝 0,
      0 ≤ (1 + γ) * (t * v s) + (δ + M) * |t| := by
    filter_upwards [h s δ hd] with t ht
    obtain ⟨y, hy⟩ := ht
    obtain ⟨d, hl⟩ := (value_row G i hγ s).2 y
    have hb : |(play i y d).mean (payoff G i γ (value G i γ) s) -
        (play i y d).mean (payoff G i γ (fun b => value G i γ b + t * v b) s)| ≤
        |t| * M := by
      apply mean_dist
      intro a
      rw [payoff, payoff, add_sub_add_left_eq_sub]
      apply mean_dist
      intro b
      rw [sub_add_cancel_left, abs_neg, abs_mul]
      exact mul_le_mul_of_nonneg_left (hs b (mem_univ b)) (abs_nonneg t)
    linarith only [hl, hy d, (abs_le.mp hb).2]
  -- Choose the sign of the perturbation so the largest motion points down.
  have lim : Tendsto (fun t => -(t * v s)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (v s)).neg.mono_left
      nhdsWithin_le_nhds
  obtain ⟨t, ht, h⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (lim.eventually he)).exists
  rw [abs_neg, abs_mul, abs_of_pos ht, neg_mul, mul_assoc t, ← pow_two, ← sq_abs (v s)] at h
  change 0 ≤ (1 + γ) * -(t * M ^ 2) + (δ + M) * (t * M) at h
  unfold δ at h
  linarith only [h, mul_pos (mul_pos (mul_pos hγ ht) hm) hm]

private theorem rigidity {α : Type} {u : Ultrafilter α} (m : Motion u)
    {γ : α → ℝ} (hγ : ∀ k, 0 < γ k) (hm : m.D (point u γ) = 0) (r : S) :
    m.D (point u (fun k => value G i (γ k) r)) = 0 := by
  classical
  let w (s : S) (k : α) := value G i (γ k) s
  let v (k : α) (s : S) := m.velocity (w s) k
  suffices hh : ∀ᶠ k in (u : Filter α), ∀ s : S, ∀ δ : ℝ, 0 < δ → ∀ᶠ t : ℝ in 𝓝 0,
      ∃ y : Mix A s, ∀ d, -(δ * |t|) ≤
        (1 + γ k) * (w s k + t * v k s) -
        (play i y d).mean (payoff G i (γ k) (fun b => w b k + t * v k b) s) by
    have hz : ∀ᶠ k in (u : Filter α), v k r = 0 :=
      hh.mono fun k h => no_motion G i (hγ k) (v k) h r
    rw [← m.point_velocity, ← map_zero (point u)]
    exact (point_eq u).mpr hz
  apply eventually_all.mpr
  intro s
  choose y hy using fun k => (value_row G i (hγ k) s).1
  let p (j : I) (a : A s j) (k : α) := (y k j).mass a
  let mass (d : A s i) (a : Joint A s) (k : α) (t : ℝ) :=
    (if a i = d then 1 else 0) * ∏ j ∈ univ.erase i, m.line (p j (a j)) k t
  let gain (a : Joint A s) (k : α) (t : ℝ) :=
    payoff G i (γ k) (fun b => m.line (w b) k t) s a
  let gap (d : A s i) (k : α) (t : ℝ) :=
    (1 + γ k) * m.line (w s) k t - ∑ a, mass d a k t * gain a k t
  have hmass (d : A s i) (a : Joint A s) : m.Jet (mass d a) :=
    (m.jet_const _).mul (Motion.jet_prod _ (fun j => m.line (p j (a j)))
      (fun j => m.jet_line _))
  have hgain (a : Joint A s) : m.Jet (gain a) :=
    ((m.jet_static hm).mul (m.jet_const _)).add
      (Motion.jet_sum _ (fun b k t => (G.move s a).mass b * m.line (w b) k t)
        (fun b => (m.jet_const _).mul (m.jet_line _)))
  have hgap (d : A s i) : m.Jet (gap d) :=
    (((m.jet_const 1).add (m.jet_static hm)).mul (m.jet_line _)).sub
      (Motion.jet_sum _ (fun a k t => mass d a k t * gain a k t)
        (fun a => (hmass d a).mul (hgain a)))
  have hzero (d : A s i) (k : α) : 0 ≤ gap d k 0 := by
    simpa only [gap, mass, gain, Motion.line_zero, p, w, Law.mean, play_mass] using
      sub_nonneg.mpr (hy k d)
  have he : ∀ᶠ k in (u : Filter α), ∀ d, ∀ δ : ℝ, 0 < δ →
      ∀ᶠ t in 𝓝 0, -(δ * |t|) ≤ gap d k t :=
    eventually_all.mpr (fun d => (hgap d).lower (hzero d))
  have hn : ∀ᶠ k in (u : Filter α), ∀ j, ∀ a,
      ∀ᶠ t in 𝓝 0, 0 ≤ m.line (p j a) k t :=
    eventually_all.mpr (fun j => eventually_all.mpr (fun a =>
      m.line_nonneg _ (fun k => (y k j).pos a)))
  have ht : ∀ᶠ k in (u : Filter α), ∀ j, ∀ t, ∑ a, m.line (p j a) k t = 1 :=
    eventually_all.mpr fun j => m.line_total (p j) (fun k => (y k j).total)
  filter_upwards [he, hn, ht] with k hk hkn hkt
  intro δ hd
  have hh : ∀ᶠ t in 𝓝 0, ∀ d, -(δ * |t|) ≤ gap d k t :=
    eventually_all.mpr fun d => hk d δ hd
  have hx : ∀ᶠ t in 𝓝 0, ∀ j, ∀ a, 0 ≤ m.line (p j a) k t :=
    eventually_all.mpr fun j => eventually_all.mpr (hkn j)
  filter_upwards [hh, hx] with t hgap' hpos
  let z : Mix A s := fun j => ⟨fun a => m.line (p j a) k t, hpos j, hkt j t⟩
  refine ⟨z, fun d => ?_⟩
  simp only [Law.mean, play_mass]
  exact hgap' d

/-- Each discounted coordinate lies on one nonzero real algebraic curve. -/
theorem value_polynomial (r : S) :
    ∃ P : Polynomial (Polynomial ℝ), P ≠ 0 ∧ ∀ γ : ℝ, 0 < γ →
      specialize (RingHom.id ℝ) γ (value G i γ r) P = 0 := by
  let α := Set.Ioi (0 : ℝ)
  let γ : α → ℝ := Subtype.val
  have : Nonempty α := ⟨⟨1, show (0 : ℝ) < 1 from zero_lt_one⟩⟩
  have h : ∀ (u : Ultrafilter α) (D : FieldAt u →+ FieldAt u),
      (∀ a b, D (a * b) = a * D b + D a * b) → (∀ x, D (scalar u x) = 0) →
      D (point u γ) = 0 → D (point u (fun k => value G i (γ k) r)) ≠ 1 := by
    intro u D hm hr ht
    have hz := rigidity G i (⟨D, hm, hr⟩ : Motion u) (γ := γ) (fun k => k.property) ht r
    exact fun h => zero_ne_one (hz.symm.trans h)
  obtain ⟨P, hp, he⟩ := polynomial_of_rigidity γ _ h
  exact ⟨P, hp, fun t ht => he ⟨t, ht⟩⟩

theorem value_boundedVariation (r : S) :
    BoundedVariationOn (fun γ => value G i γ r) (Set.Ioi 0) := by
  obtain ⟨P, hp, he⟩ := value_polynomial G i r
  refine boundedVariation_of_polynomial ?_ (fun _ ht => value_bound G i ht r) hp he
  intro t ht
  exact ((continuous_apply r).continuousAt.comp (continuousAt_value G i ht)).continuousWithinAt

end MathEconLib.GameTheory.Stochastic.Discounted
end

section
/-! The two uniform minmax guarantees and the recursion, without a
regularity assumption on the discounted values. -/
namespace MathEconLib.GameTheory.Stochastic.Discounted
open Filter Topology
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable (G : Game A)

theorem punishment :
    ∃ m : S → I → ℝ, G.Cap m ∧ G.Floor m ∧
      (∀ i, Tendsto (value G i) (𝓝[>] 0) (𝓝 (fun s => m s i))) ∧
      (∀ s i, |m s i| ≤ G.B) ∧
      (∀ s i, Row i (fun a : Joint A s => (G.move s a).mean (fun t => m t i)) (m s i)) :=
  punishment_of_bv G (value_boundedVariation G)

end MathEconLib.GameTheory.Stochastic.Discounted
end
