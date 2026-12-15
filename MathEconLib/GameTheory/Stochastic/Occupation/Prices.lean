/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.GameTheory.Stochastic.Occupation.Implementation
public import MathEconLib.ForMathlib.Analysis.RewardBounds

/-!
# Prices for safe schedules

Use the absence of strict separating prices to choose a target vector above the
common floor. The same target works for every signed scalar objective. The finite
horizon argument in `Menu.best_some` then supplies the schedules.
-/

@[expose] public section

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Occupation
open Finset Discounted MathEconLib.Probability

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S} {s : S}

theorem continuous_profit (f : S → ℝ) (w : I → ℝ) :
    Continuous (fun x : Mix A s => profit G c f w x) := by
  simp only [profit, transition_mean]
  exact (continuous_finsetSum _ fun _ _ =>
    continuous_const.mul ((continuous_joint_mean _).sub continuous_const)).add
      ((continuous_joint_mean _).sub continuous_const)

variable [∀ s i, Nonempty (A s i)]

/-- To implement the common floor it suffices to rule out strict separating prices. -/
theorem statewise_of_no_prices (cap : G.Cap m) (hc : ∀ s ∈ C, m s = c)
    (connect : ∀ ρ, 0 < ρ → G.Communicates m c ρ C)
    (s₀ : S) (hs₀ : s₀ ∈ C)
    (rule : ∀ (f : S → ℝ) (w : I → ℝ) (e : ℝ), 0 ≤ w → 0 < e →
      (∀ s ∈ C, ∀ x : Mix A s, G.Admits m c 0 C x → profit G c f w x < -e) → False) :
    G.Statewise s₀ := by
  let X := {p : Σ s, Mix A s // p.1 ∈ C ∧ G.Admits m c 0 C p.2}
  let r := fun (x : X) (i : I) => (joint x.val.2).mean (fun a => G.reward x.val.1 a i)
  let D : X → (S → ℝ) →ₗ[ℝ] ℝ := fun x =>
    { toFun := fun f => (transition G x.val.2).mean f - f x.val.1
      map_add' := by intro f g; simp [Pi.add_def, Law.add, add_sub_add_comm]
      map_smul' := by intro a f; simp [Pi.smul_def, Law.smul, mul_sub] }
  obtain ⟨b, floor, bb, test⟩ := target_of_no_loss r D (c := c) (B := G.B)
    (fun x i => Law.bound _ fun a => G.bounded _ a i)
    (fun f w e hw he h => rule f w e hw he fun s hs x hx => h ⟨⟨s, x⟩, hs, hx⟩)
  refine G.occupation_statewise m b s₀ cap bb ?_
  intro ρ hp
  let M : Menu G m b ρ := {
    C := C
    bound := bb
    floor := fun t ht i => (congrFun (hc t ht) i).le.trans (floor i)
    connect := (connect ρ hp).raise (fun i => add_le_add_left (floor i) _)
    test := fun u f e h => test u f e fun x => h _ x.property.1 _
      ⟨x.property.2.1, fun i a => (x.property.2.2 i a).trans (add_le_add (floor i) hp.le)⟩ }
  obtain ⟨P, hP⟩ := M.cycle hp
  exact ⟨P, hP s₀ hs₀⟩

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
