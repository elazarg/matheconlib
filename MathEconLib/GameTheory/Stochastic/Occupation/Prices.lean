/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.GameTheory.Stochastic.Top.Rows
public import MathEconLib.Probability.FinDist.Mixture

/-!
# Prices for safe occupations

A safe prescription contributes a vector of net state inflows and one of reward
surpluses. A mixture balances all flows and meets all floors unless some prices
make every prescription strictly unprofitable. The finite menu in the implementation
theorem lets different terms of the mixture use different profiles at the same state.
-/

@[expose] public section

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Occupation
open Finset Discounted Game.Top MathEconLib.Probability

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S} {s : S}

/-- Weighted surplus plus the expected change in the price of the state. -/
def profit (G : Game A) (c : I → ℝ) (f : S → ℝ) (w : I → ℝ) {s : S} (x : Mix A s) :=
  (∑ i, w i * ((joint x).mean (fun a => G.reward s a i) - c i)) +
    ((transition G x).mean f - f s)

theorem continuous_profit (f : S → ℝ) (w : I → ℝ) :
    Continuous (fun x : Mix A s => profit G c f w x) := by
  simp only [profit, transition_mean]
  exact (continuous_finsetSum _ fun _ _ =>
    continuous_const.mul ((continuous_joint_mean _).sub continuous_const)).add
      ((continuous_joint_mean _).sub continuous_const)

private theorem compact_good : IsCompact {x : Mix A s | G.Admits m c 0 C x} := by
  have stay : IsClosed {x : Mix A s | hazard G C x ≤ 0} := by
    simp only [hazard, transition_mean]
    exact isClosed_le (continuous_joint_mean _) continuous_const
  have eq : {x : Mix A s | G.Admits m c 0 C x} =
      (⋂ i, ⋂ d, {x : Mix A s | (play i x d).mean
        (fun a => (G.move s a).mean (fun t => m t i)) ≤ c i + 0}) ∩ {x | hazard G C x ≤ 0} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.2, (hazard_zero h.1).le⟩, fun h => ⟨hazard_closed h.2, h.1⟩⟩
  rw [eq]
  exact IsClosed.isCompact (IsClosed.inter (isClosed_iInter fun i =>
    isClosed_iInter fun d => isClosed_le (continuous_play_mean i _ d) continuous_const) stay)

open Classical in
private def contribution (G : Game A) (c : I → ℝ) (s : S) (x : Mix A s) :
    (S → ℝ) × (I → ℝ) :=
  (fun t => (transition G x).mass t - if t = s then 1 else 0,
   fun i => (joint x).mean (fun a => G.reward s a i) - c i)

private theorem net (x : Mix A s) (f : S → ℝ) :
    ∑ t, (contribution G c s x).1 t * f t = (transition G x).mean f - f s := by
  classical
  simp [contribution, sub_mul, sum_sub_distrib, ite_mul, Law.mean]

variable [∀ s i, Nonempty (A s i)]

/-- To implement the common floor it suffices to rule out strict separating prices. -/
theorem statewise_of_no_prices (cap : G.Cap m) (hc : ∀ s ∈ C, m s = c)
    (connect : ∀ ρ, 0 < ρ → G.Communicates m c ρ C)
    (s₀ : S) (hs₀ : s₀ ∈ C)
    (rule : ∀ (f : S → ℝ) (w : I → ℝ) (e : ℝ), 0 ≤ w → 0 < e →
      (∀ s ∈ C, ∀ x : Mix A s, G.Admits m c 0 C x → profit G c f w x < -e) → False) :
    G.Statewise s₀ := by
  classical
  let K := ⋃ s ∈ C, contribution G c s '' {x : Mix A s | G.Admits m c 0 C x}
  have compact : IsCompact K := by
    refine C.isCompact_biUnion fun s _ => compact_good.image ?_
    exact (continuous_pi fun t => (continuous_joint_mean
      (fun a => (G.move s a).mass t)).sub continuous_const).prodMk
        (continuous_pi fun i => (continuous_joint_mean _).sub continuous_const)
  rcases mixture_or_prices compact with ⟨D, _, p, v, hv, flow, pay⟩ | ⟨f, w, e, hw, he, h⟩
  · simp only [K, Set.mem_iUnion, exists_prop, Set.mem_image, Set.mem_ofPred_eq] at hv
    choose s hs x hx eq using hv
    let y (t : S) (d : D) : Mix A t := Function.update
      (fun u i => pointMass (Classical.arbitrary (A u i))) (s d) (x d) t
    have same (d : D) : y (s d) d = x d := Function.update_self _ _ _
    let b (i : I) := p.mean fun d => (joint (x d)).mean (fun a => G.reward (s d) a i)
    have O : SafeOccupation G m c b C D := {
      x := y
      μ := p.graph s
      support := fun q hq => by
        rw [p.graph_support s q hq, same]
        exact ⟨hs _, hx _⟩
      invariant := fun f => by
        rw [Law.graph_mean, Law.graph_mean]
        simp only [same]
        apply sub_eq_zero.mp
        rw [← Law.sub]
        simp_rw [← net (c := c), eq, ← Law.sum]
        exact sum_eq_zero fun t _ => by
          simp_rw [mul_comm ((v _).1 t), Law.smul, flow, mul_zero]
      reward := fun i => by rw [Law.graph_mean]; simp only [same, b]
      common := hc
      floor := fun i => by
        have h := pay i
        simp_rw [← eq, contribution, Law.sub, Law.const] at h
        exact sub_nonneg.mp h
      connect := connect
    }
    exact O.statewise cap s₀ hs₀
  · refine (rule f w e hw he fun s hs x hx => ?_).elim
    have hh := h (contribution G c s x)
      (Set.mem_iUnion₂.mpr ⟨s, hs, Set.mem_image_of_mem _ hx⟩)
    rw [net] at hh
    exact hh

/-- The weighted value correction, net of the quoted state price. -/
def potential (l : I → ℝ) (b : I → S → ℝ) (δ : ℝ) (f : S → ℝ) (s : S) :=
  (∑ i, l i * b i s) - δ * f s

omit [∀ s i, Nonempty (A s i)] in
/-- The weighted Bellman inequalities split into a price change and current profit. -/
theorem price_identity (l w : I → ℝ) (b : I → S → ℝ) (δ : ℝ) (f : S → ℝ) (x : Mix A s) :
    ∑ i, (l i * ((transition G x).mean (b i) - b i s) +
      δ * (w i * ((joint x).mean (fun a => G.reward s a i) - c i - b i s))) =
    (transition G x).mean (potential l b δ f) - potential l b δ f s +
      δ * (profit G c f w x - ∑ i, w i * b i s) := by
  unfold potential profit
  simp only [Law.sub, ← Law.sum, Law.smul, mul_sub, sum_add_distrib,
    sum_sub_distrib, ← mul_sum]
  ring

end MathEconLib.GameTheory.Stochastic.Game.Occupation
end
