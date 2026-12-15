/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.GameTheory.Stochastic.Nested.Bounds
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
namespace MathEconLib.GameTheory.Stochastic.Game.Nested.Device
open Finset Filter Topology Discounted Game.Top Game.Occupation Index MathEconLib.Probability

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}
variable (R : Device I S)

private def shift (G : Game A) (s : S) (p : I → Joint A s → ℝ) : Score A s :=
  fun x i d => (play i (R.tilt G x i) d).mean (p i)

omit [∀ s i, Nonempty (A s i)] in
private theorem continuous_shift (s : S) :
    Continuous (fun q : (I → Joint A s → ℝ) × Mix A s =>
      (R.score G s + R.shift G s q.1) q.2) := by
  refine ((R.continuous_score G s).comp continuous_snd).add ?_
  refine continuous_pi fun i => continuous_pi fun d => continuous_finsetSum _ fun z _ => ?_
  let t := fun q : (I → Joint A s → ℝ) × Mix A s => Function.update (R.tilt G q.2 i) i (pointMass d)
  have ht : Continuous t :=
    ((varies_const R).tilt G continuous_snd i).update i continuous_const
  refine Continuous.mul ?_ ((continuous_apply z).comp ((continuous_apply i).comp continuous_fst))
  change Continuous (fun q => ∏ j, (t q j).mass (z j))
  exact continuous_finsetProd _ fun j _ =>
    (continuous_mass _).comp ((continuous_apply j).comp ht)

variable {R : Device I S} {α : I → ℝ} {η : ℝ}

private theorem corrected (h : R.Sound m η α C) (hm : Converges G m)
    {s : S} (hs : m s = c) (eq : c = fun i => α i + η)
    {r : I → ℝ} (hr : 0 ≤ r) {δ : ℝ} (hδ : 0 < δ) {x : Mix A s}
    (ho : x ∈ eqSet (R.score G s + R.shift G s fun i => adjustment G c m s i (δ * r i)))
    (i : I) :
    (1 + δ * r i) * bias G m i (δ * r i) s ≤ (x i).mean (R.score G s x i) +
      (joint (R.tilt G x i)).mean (adjustment G c m s i (δ * r i)) := by
  obtain ⟨d,hd⟩ := comparison G c m hm s hs i _
    (mul_nonneg hδ.le (hr i)) (R.tilt G x i)
  have dom := h.dominates G x i d
  rw [← show c i = α i + η from congrFun eq i] at dom
  refine hd.trans ((add_le_add_left dom _).trans ?_)
  rw [disintegrate i, R.own G x i, ← Law.add]
  exact (best_iff _ _).mp (ho i) d

/-- At sufficiently small discounts this state cannot maximize the corrected price.
All estimates, in particular the loss per exit, can be chosen at this state alone. -/
private theorem no_max (h : R.Sound m η α C) (hm : Converges G m)
    (eq : c = fun i => α i + η) (common : ∀ s ∈ C, m s = c)
    {f : S → ℝ} {w r : I → ℝ} {e : ℝ}
    (hr : 0 ≤ r) (matchPrice : ∀ i, R.w i * r i = w i) (he : 0 < e)
    (bad : ∀ s ∈ C, ∀ x : Mix A s, G.Admits m c 0 C x → profit G c f w x < -e)
    (s : S) (hs : s ∈ C) (tested : R.Tested G C s)
    (iso : Isolated (R.score G s) (R.Z G C s)) (index : ind (R.score G s) (R.Z G C s) ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      let F := potential R.w (fun i => bias G m i (δ * r i)) δ f
      ¬ ∀ t ∈ C, F t ≤ F s := by
  obtain ⟨d,a,hd,ha',test⟩ := h.loss tested
  obtain ⟨K,_,bound⟩ := h.control G
  have tol : ∀ᶠ u in 𝓝 (0 : ℝ), (∑ i, R.w i) * (K * u) ≤ d / 2 :=
    ((continuous_const.mul (continuous_const.mul continuous_id)).tendsto 0).eventually
      (ge_mem_nhds (by simpa using half_pos hd))
  have pos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
  have sm : ∀ᶠ u in 𝓝 (0 : ℝ), u ≤ a / 2 := ge_mem_nhds (half_pos ha')
  obtain ⟨u,hu,ha,hk⟩ := (pos.and ((sm.and tol).filter_mono nhdsWithin_le_nhds)).exists
  let U := {x : Mix A s | profit G c f w x < -(e/2) ∧
    (Near (R.score G s) x a → ∑ i, R.w i * (x i).mean (R.score G s x i) ≤ -d * hazard G C x)}
  have hu' (x) (hx : x ∈ R.Z G C s) : U ∈ 𝓝 x := by
    have good := h.safe hx
    have lt := bad s hs x ⟨good.1,fun i d => by rw [eq,add_zero]; exact good.2 i d⟩
    exact (((continuous_profit f w).tendsto x).eventually
      (gt_mem_nhds (show profit G c f w x < -(e/2) by linarith))).and (test x hx)
  have stable := iso.robust (p := 0) (F := fun p => R.score G s + R.shift G s p)
    index hu' (R.continuous_shift s) (by ext; simp [shift,Law.mean])
  have hz : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have lim (i : I) (t : S) := bias_limit G m hm i t (hr i)
  let p := fun δ i => adjustment G c m s i (δ * r i)
  have vanishes : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun a => ?_
    have ht := tendsto_finsetSum (s := univ) fun t _ =>
      (lim i t).const_mul ((G.move s a).mass t)
    simpa [p,adjustment,Law.mean] using ht.add
      ((hz.mul_const (r i)).mul_const (G.reward s a i - c i))
  have small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i a, |p δ i a| ≤ u := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun a => ?_
    exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp vanishes i) a).abs.eventually
      (ge_mem_nhds (by simpa using hu))
  have total (l : I → ℝ) (t : S) :
      Tendsto (fun δ => ∑ i, l i * bias G m i (δ * r i) t) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum (s := univ) fun i _ => (lim i t).const_mul (l i)
  have low := (total w s).eventually (lt_mem_nhds (neg_neg_of_pos (half_pos he)))
  let F := fun δ => potential R.w (fun i => bias G m i (δ * r i)) δ f
  have bd : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t, |F δ t| ≤ d / 4 := by
    refine eventually_all.mpr fun t => ?_
    exact ((total R.w t).sub (hz.mul_const (f t))).abs.eventually
      (ge_mem_nhds (by simpa using div_pos hd (show (0:ℝ) < 4 by norm_num)))
  filter_upwards [vanishes.eventually stable,small,low,bd,self_mem_nhdsWithin]
    with δ hn hsmall hlo small hδ
  dsimp only
  intro hmax
  obtain ⟨x, ⟨hp, cost⟩, ho⟩ := hn
  have hy : Near (R.score G s) x a := by
    have bd (i d) : |R.shift G s (p δ) x i d| ≤ a / 2 :=
      (Law.bound _ (hsmall i)).trans ha
    intro i d hd z
    have opt := ho i d hd z
    simp only [Pi.add_apply] at opt
    linarith only [opt, (abs_le.mp (bd i d)).2, (abs_le.mp (bd i z)).1]
  let b := fun i => bias G m i (δ * r i)
  have cmp (i : I) : -R.w i * (x i).mean (R.score G s x i) - R.w i * (K * u * hazard G C x) ≤
      R.w i * ((transition G x).mean (b i) - b i s) +
      δ * (w i * ((joint x).mean (fun a => G.reward s a i) - c i - b i s)) := by
    have est := (abs_le.mp (bound s x i _ u hu.le (hsmall i))).2
    have adj : (joint x).mean (adjustment G c m s i (δ * r i)) =
        (transition G x).mean (b i) +
          δ * r i * ((joint x).mean (fun a => G.reward s a i) - c i) := by
      unfold adjustment
      rw [transition_mean, Law.add, Law.smul, Law.sub, Law.const]
    rw [adj] at est
    rw [← matchPrice]
    dsimp only [b] at est ⊢
    have corr := corrected h hm (common s hs) eq hr hδ ho i
    linarith only [mul_le_mul_of_nonneg_left corr (h.nonneg i),
      mul_le_mul_of_nonneg_left est (h.nonneg i)]
  have total := sum_le_sum (s := univ) (fun i _ => cmp i)
  rw [price_identity R.w w b δ f x, sum_sub_distrib, ← sum_mul] at total
  simp only [neg_mul, sum_neg_distrib] at total
  have point (t : S) : F δ t ≤ F δ s + d / 2 * outside C t := by
    unfold outside
    split
    · next ht => simpa using hmax t ht
    linarith only [(abs_le.mp (small t)).2, (abs_le.mp (small s)).1]
  have le := (transition G x).mono point
  rw [Law.add, Law.const, Law.smul] at le
  have strict := mul_neg_of_pos_of_neg (show 0 < δ from hδ) (sub_neg.mpr (hp.trans hlo))
  change δ * (profit G c f w x - ∑ i, w i * b i s) < 0 at strict
  change (transition G x).mean (potential R.w b δ f) ≤ potential R.w b δ f s +
    d / 2 * hazard G C x at le
  linarith only [total, le, strict, cost hy, mul_le_mul_of_nonneg_right hk
    (hazard_nonneg (G := G) (C := C) x)]

/-- In a class communicating at every positive slack, positive weights and
nonzero indices give a uniform equilibrium payoff from every member. For a
fixed price system, each state rules itself out as a maximizer for all small
discounts. Finiteness lets us choose a single discount after these tests. -/
theorem Sound.top {D : G.Data} (h : R.Sound D.m η α C) (pos : ∀ i, 0 < R.w i)
    (test : ∀ s ∈ C, R.Tested G C s)
    (index : ∀ s ∈ C, ind (R.score G s) (R.Z G C s) ≠ 0)
    (routes : ∀ ρ, 0 < ρ → G.Communicates D.m (fun i => α i + η) ρ C)
    (s₀ : S) (hs₀ : s₀ ∈ C) : G.Statewise s₀ := by
  have common (s) (hs : s ∈ C) : D.m s = fun i => α i + η :=
    funext fun i => h.tight i (pos i).ne' s hs
  have iso (s) (hs : s ∈ C) := ((varies_const (P := ℝ) R).number_near
    (β := fun _ => α) hs (fun _ => h) (p := 0) (test s hs)).1
  apply statewise_of_no_prices D.caps common routes s₀ hs₀
  intro f w e hw he bad
  let r := fun i => w i / R.w i
  have hr : 0 ≤ r := fun i => div_nonneg (hw i) (pos i).le
  have price : ∀ i, R.w i * r i = w i := fun i => mul_div_cancel₀ _ (pos i).ne'
  obtain ⟨δ,hδ⟩ := (C.eventually_all.mpr fun s hs => no_max h (D.floors.converges D.caps)
    rfl common hr price he bad s hs (test s hs) (iso s hs) (index s hs)).exists
  obtain ⟨s,hs,max⟩ := C.exists_max_image
    (potential R.w (fun i => bias G D.m i (δ * r i)) δ f) ⟨s₀,hs₀⟩
  exact hδ s hs max

end MathEconLib.GameTheory.Stochastic.Game.Nested.Device
end
