/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Coalition
public import MathEconLib.GameTheory.Stochastic.Index.Basic
public import MathEconLib.GameTheory.Stochastic.Occupation.Prices
public import MathEconLib.Probability.Isolation

/-!
# Minimal departures and punishment values

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Top
open Finset Filter Topology Discounted Game.Occupation Index

section
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {c : I → ℝ} {C : Finset S}
variable {s : S}

theorem conditioned (x : Mix A s) (h : 0 < hazard G C x) :
    ∃ π : Law S, G.Exit C x (hazard G C x) π := by
  classical
  let p := transition G x
  let f (t : S) := if t ∈ C then 0 else p.mass t
  have eq (t : S) : f t = p.mass t * outside C t := by
    unfold f outside
    split <;> simp
  let π : Law S := {
    val := fun t => f t / hazard G C x
    property := ⟨fun t => div_nonneg (by unfold f; split <;> [exact le_rfl; exact p.pos _]) h.le, by
      rw [← sum_div,div_eq_iff h.ne',one_mul]
      exact sum_congr rfl fun t _ => eq t⟩ }
  exact ⟨π, fun t => (mul_div_cancel₀ (f t) h.ne').symm⟩

theorem minimal_coalition {x : Mix A s} {a : Joint A s} {J : Finset I}
    (hx : hazard G C x = 0) (pos : 0 < (joint (force x a J)).mean (Esc G C s))
    (stay : ∀ K, K ⊂ J → (joint (force x a K)).mean (Esc G C s) ≤ 0) :
    ∃ q π, G.MinimalExit C x a J q π := by
  rw [← hazard_prob] at pos
  obtain ⟨π,hπ⟩ := conditioned _ pos
  refine ⟨_,π,?_,pos,hπ,fun K hK => hazard_closed ((hazard_prob _).le.trans (stay K hK))⟩
  apply nonempty_iff_ne_empty.mpr
  intro he
  have eq : force x a J = x := by funext i; simp [force,he]
  rw [eq,hx] at pos
  exact lt_irrefl _ pos

end

end MathEconLib.GameTheory.Stochastic.Game.Top

/-! The two uniform guarantees identify the discounted limit even when
the punishment values come from another construction. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Filter Topology Discounted
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m z : S → I → ℝ} {c : I → ℝ} {C : Finset S}

theorem Floor.le_cap (hf : G.Floor m) (hc : G.Cap z) (s : S) (i : I) : m s i ≤ z s i := by
  by_contra! h
  let e := (m s i - z s i) / 3
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨σ,hσ⟩ := hc s i e he
  obtain ⟨τ,hd,hτ⟩ := hf s i e he σ
  obtain ⟨n,lo,hi⟩ := (hτ.and hσ).exists
  have upper := hi τ hd
  dsimp only [e] at upper lo
  linarith

variable [∀ s i, Nonempty (A s i)]
theorem Floor.converges (hf : G.Floor m) (hc : G.Cap m) : Top.Converges G m := by
  obtain ⟨v,hv,lv,t,_⟩ := punishment G
  have eq : m = v := funext fun s => funext fun i =>
    le_antisymm (hf.le_cap hv s i) (lv.le_cap hc s i)
  rw [eq]
  exact t

end MathEconLib.GameTheory.Stochastic.Game
end
