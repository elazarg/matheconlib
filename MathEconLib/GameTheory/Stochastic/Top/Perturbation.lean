/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.GameTheory.Stochastic.Occupation.Prices

/-!
# A one-state perturbation rules out separating prices

Given player prices w, use discount rates δ wᵢ / lᵢ. The weighted scores then pay
exactly δ times the priced rewards. At a maximum of the corrected state price,
only an exit can increase that price. Its possible increase tends to zero while
the score loss per exit stays bounded away from zero.
-/

@[expose] public section

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Top.Rows
open Finset Filter Topology Discounted Game.Occupation Index MathEconLib.Probability

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}
variable (R : Rows G m c C)

private def shift (s : S) (r : I → ℝ) (δ : ℝ) : Score A s := fun x i d =>
  (play i (R.tilt s x i) d).mean (adjustment G c m s i (δ * r i))

private theorem continuous_adjustment (hm : Converges G m) (s : S) (i : I) (a : Joint A s) :
    Continuous (fun γ => adjustment G c m s i γ a) := by
  unfold adjustment Law.mean
  exact (continuous_finsetSum _ fun t _ =>
    continuous_const.mul (bias_cont G m hm i t)).add (continuous_id.mul continuous_const)

private theorem continuous_shift (hm : Converges G m) (s : S) (r : I → ℝ) :
    Continuous (fun q : ℝ × Mix A s => R.shift s r q.1 q.2) := by
  refine continuous_pi fun i => continuous_pi fun d => continuous_finsetSum _ fun z _ => ?_
  let t := fun q : ℝ × Mix A s => Function.update (R.tilt s q.2 i) i (pointMass d)
  have ht : Continuous t := ((R.continuous s i).comp continuous_snd).update i continuous_const
  refine Continuous.mul ?_ ((continuous_adjustment hm s i z).comp
    (continuous_fst.mul continuous_const))
  change Continuous (fun q => ∏ j, (t q j).mass (z j))
  exact continuous_finsetProd _ fun j _ =>
    (continuous_mass _).comp ((continuous_apply j).comp ht)

private theorem corrected (hm : Converges G m) {s : S} (hs : s ∈ C)
    {r : I → ℝ} (hr : 0 ≤ r) {δ : ℝ} (hδ : 0 < δ) {x : Mix A s}
    (ho : x ∈ eqSet (R.g s + R.shift s r δ)) (i : I) :
    (1 + δ * r i) * bias G m i (δ * r i) s ≤ (x i).mean (R.g s x i) +
      (joint (R.tilt s x i)).mean (adjustment G c m s i (δ * r i)) := by
  obtain ⟨d,hd⟩ := comparison G c m hm s (R.common s hs) i _
    (mul_nonneg hδ.le (hr i)) (R.tilt s x i)
  refine hd.trans ((add_le_add_left (R.dominates s hs x i d) _).trans ?_)
  rw [disintegrate i, R.own s hs x i, ← Law.add]
  exact (best_iff _ _).mp (ho i) d

private theorem improve (hm : Converges G m) {f : S → ℝ} {w r : I → ℝ} {e u : ℝ}
    (hr : 0 ≤ r) (matchPrice : ∀ i, R.l i * r i = w i) (he : 0 < e)
    (hu : 0 < u) (ha : u ≤ R.a / 2) (hk : (∑ i, R.l i) * (R.K * u) ≤ R.d / 2)
    (bad : ∀ s ∈ C, ∀ x, Good G m C 0 s x → profit G c f w x < -e)
    (s : S) (hs : s ∈ C) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ x : Mix A s,
      let F := potential R.l (fun i => bias G m i (δ * r i)) δ f
      F s + R.d / 2 * hazard G C x < (transition G x).mean F := by
  let U := {x : Mix A s | profit G c f w x < -(e/2) ∧
    (∀ i, TiltBound G C x (R.tilt s x i) R.K) ∧
    (Near (R.g s) x R.a → ∑ i, R.l i * (x i).mean (R.g s x i) ≤ -R.d * hazard G C x)}
  have hu' (x) (hx : x ∈ R.Z s) : U ∈ 𝓝 x := by
    have lt := bad s hs x (R.safe s hs x hx)
    exact (((continuous_profit f w).tendsto x).eventually
      (gt_mem_nhds (show profit G c f w x < -(e/2) by linarith))).and (R.localTest s hs x hx)
  have zero (i : I) : adjustment G c m s i 0 = fun _ => 0 := by
    unfold adjustment bias
    simp [Law.const]
  have near := R.stable s hs U hu' (R.shift s r) (R.continuous_shift hm s r)
    (by ext; simp [shift, zero, Law.const])
  have small : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i a, |adjustment G c m s i (δ * r i) a| ≤ u := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun a =>
      (((continuous_adjustment hm s i a).comp
        (continuous_id.mul continuous_const)).abs.tendsto 0).eventually (ge_mem_nhds ?_)
    simpa [zero] using hu
  have low : ∀ᶠ δ in 𝓝 (0 : ℝ), -(e/2) < ∑ i, w i * bias G m i (δ * r i) s := by
    have ct : Continuous (fun δ : ℝ => ∑ i, w i * bias G m i (δ * r i) s) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul
        ((bias_cont G m hm i s).comp (continuous_id.mul continuous_const))
    exact (ct.tendsto 0).eventually (lt_mem_nhds (by simpa [bias] using half_pos he))
  filter_upwards [near.filter_mono nhdsWithin_le_nhds, small.filter_mono nhdsWithin_le_nhds,
    low.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with δ hn hsmall hlo hδ
  obtain ⟨x, ⟨hp, ht, loss⟩, ho⟩ := hn
  have hy : Near (R.g s) x R.a := by
    have bd (i d) : |R.shift s r δ x i d| ≤ R.a / 2 :=
      (Law.bound _ (hsmall i)).trans ha
    intro i d hd z
    have opt := ho i d hd z
    simp only [Pi.add_apply] at opt
    linarith only [opt, (abs_le.mp (bd i d)).2, (abs_le.mp (bd i z)).1]
  let b := fun i => bias G m i (δ * r i)
  have cmp (i : I) : -R.l i * (x i).mean (R.g s x i) - R.l i * (R.K * u * hazard G C x) ≤
      R.l i * ((transition G x).mean (b i) - b i s) +
      δ * (w i * ((joint x).mean (fun a => G.reward s a i) - c i - b i s)) := by
    have est := (abs_le.mp (ht i _ u hu.le (hsmall i))).2
    have eq : (joint x).mean (adjustment G c m s i (δ * r i)) =
        (transition G x).mean (b i) +
          δ * r i * ((joint x).mean (fun a => G.reward s a i) - c i) := by
      unfold adjustment
      rw [transition_mean, Law.add, Law.smul, Law.sub, Law.const]
    rw [eq] at est
    rw [← matchPrice]
    dsimp only [b] at est ⊢
    linarith only [mul_le_mul_of_nonneg_left (R.corrected hm hs hr hδ ho i) (R.pos i).le,
      mul_le_mul_of_nonneg_left est (R.pos i).le]
  have total := sum_le_sum (s := univ) (fun i _ => cmp i)
  rw [price_identity R.l w b δ f x, sum_sub_distrib, ← sum_mul] at total
  simp only [neg_mul, sum_neg_distrib] at total
  refine ⟨x, ?_⟩
  change potential R.l b δ f s + _ < (transition G x).mean (potential R.l b δ f)
  have strict := mul_neg_of_pos_of_neg (show 0 < δ from hδ) (sub_neg.mpr (hp.trans hlo))
  change δ * (profit G c f w x - ∑ i, w i * b i s) < 0 at strict
  linarith only [total, strict, loss hy, mul_le_mul_of_nonneg_right hk
    (hazard_nonneg (G := G) (C := C) x)]

include R in
theorem statewise (hm : Converges G m) (cap : G.Cap m) (s₀ : S) (hs₀ : s₀ ∈ C) :
    G.Statewise s₀ := by
  apply statewise_of_no_prices cap R.common R.connect s₀ hs₀
  intro f w e hw he bad
  let r := fun i => w i / R.l i
  have hr : 0 ≤ r := fun i => div_nonneg (hw i) (R.pos i).le
  have matchPrice (i : I) : R.l i * r i = w i := mul_div_cancel₀ _ (R.pos i).ne'
  have tol : ∀ᶠ u in 𝓝 (0 : ℝ), (∑ i, R.l i) * (R.K * u) ≤ R.d / 2 :=
    ((continuous_const.mul (continuous_const.mul continuous_id)).tendsto 0).eventually
      (ge_mem_nhds (by simpa using half_pos R.dpos))
  have pos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
  have sm : ∀ᶠ u in 𝓝 (0 : ℝ), u ≤ R.a / 2 := ge_mem_nhds (half_pos R.apos)
  obtain ⟨u,hu,ha,hk⟩ := (pos.and
    ((sm.and tol).filter_mono nhdsWithin_le_nhds)).exists
  let F := fun δ => potential R.l (fun i => bias G m i (δ * r i)) δ f
  have bd : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ t, |F δ t| ≤ R.d / 4 := by
    refine eventually_all.mpr fun t => ?_
    have ct : Continuous (fun δ => F δ t) :=
      (continuous_finsetSum _ fun i _ => continuous_const.mul
        ((bias_cont G m hm i t).comp (continuous_id.mul continuous_const))).sub
          (continuous_id.mul continuous_const)
    exact (ct.abs.tendsto 0).eventually (ge_mem_nhds
      (by simpa [F, potential, bias] using div_pos R.dpos (show (0:ℝ) < 4 by norm_num)))
  obtain ⟨δ, small, good⟩ := ((bd.filter_mono nhdsWithin_le_nhds).and
    (C.eventually_all.mpr (R.improve hm hr matchPrice he hu ha hk bad))).exists
  obtain ⟨s, hs, max⟩ := C.exists_max_image (F δ) ⟨s₀, hs₀⟩
  obtain ⟨x, rise⟩ := good s hs
  have point (t : S) : F δ t ≤ F δ s + R.d / 2 * outside C t := by
    unfold outside
    split
    · next ht => simpa using max t ht
    linarith only [(abs_le.mp (small t)).2, (abs_le.mp (small s)).1]
  have le := (transition G x).mono point
  rw [Law.add, Law.const, Law.smul] at le
  exact rise.not_ge le

end MathEconLib.GameTheory.Stochastic.Game.Top.Rows
end
