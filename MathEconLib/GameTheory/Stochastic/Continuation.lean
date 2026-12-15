/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Discounted.Basic

/-!
# Continuation

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

/-!
A public first move followed by a family of continuation profiles. The
first-move estimate is uniform over all profiles, so that the deviator's
continuation can depend on both the action vector and the next state.
-/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic
open Filter Finset

namespace Game
open Discounted
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

/-- Continuation profile following one observed stage. -/
def after (ρ : Profile A) (s : S) (a : Joint A s) : Profile A :=
  fun i h t => ρ i (h ++ [⟨s,a⟩]) t

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem dev_after {ρ τ : Profile A} {i : I} (hd : Deviation ρ τ i)
    (s : S) (a : Joint A s) : Deviation (after ρ s a) (after τ s a) i := by
  intro j hj
  funext h u
  simp only [after, hd j hj]

/-- Play a first stage and continue according to its public outcome. -/
def prepend (σ : Profile A) (F : ∀ s, Joint A s → Profile A) : Profile A :=
  fun i h t => match h.reverse with
  | [] => σ i [] t
  | z :: r => F z.1 z.2 i r.reverse t

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem after_prepend (σ : Profile A) (F : ∀ s, Joint A s → Profile A)
    (s : S) (a : Joint A s) : after (prepend σ F) s a = F s a := by
  funext i h t
  simp [after, prepend]

variable (G : Game A)
theorem stage_after (ρ : Profile A) (s : S) (a : Joint A s) (i : I)
    (n : ℕ) (h : History A) (t : S) :
    G.stage ρ i n (h ++ [⟨s,a⟩]) t = G.stage (after ρ s a) i n h t := by
  induction n generalizing h t with
  | zero => rfl
  | succ n ih =>
    rw [stage, stage]
    have eq (b : Joint A t) (u : S) :
        G.stage ρ i n (⟨t,b⟩ :: (h ++ [⟨s,a⟩])) u =
        G.stage (after ρ s a) i n (⟨t,b⟩ :: h) u := ih (⟨t,b⟩ :: h) u
    simp only [eq]
    rfl

theorem stream_succ (ρ : Profile A) (s : S) (i : I) (n : ℕ) :
    G.stream s ρ i (n + 1) = (productLaw ρ [] s).mean fun a =>
      (G.move s a).mean fun t => G.stream t (after ρ s a) i n := by
  simp only [stream, stage, ← G.stage_after, List.nil_append]

/-- Expected payoff at a future date after the first transition. -/
def future (s : S) (ρ : Profile A) (i : I) (n : ℕ) : ℝ :=
  (productLaw ρ [] s).mean fun a =>
    (G.move s a).mean fun t => avg (G.stream t (after ρ s a) i) n

theorem avg_shift (s : S) (ρ : Profile A) (i : I) (n : ℕ) :
    avg (fun k => G.stream s ρ i (k + 1)) n = G.future s ρ i n := by
  simp only [stream_succ, Law.avg_mean, future]

theorem avg_step (s : S) (ρ : Profile A) (i : I) {n : ℕ} (hn : 0 < n) :
    avg (G.stream s ρ i) (n + 1) - G.future s ρ i n =
      (G.stream s ρ i 0 - G.future s ρ i n) / (n+1 : ℝ) := by
  rw [← avg_shift]
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  simp only [avg, sum_range_succ', Nat.cast_succ]
  field_simp
  ring

theorem future_close {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ (s : S) (ρ : Profile A) (i : I),
      |avg (G.stream s ρ i) (n + 1) - G.future s ρ i n| ≤ e := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * G.B / e)
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop N] with n hn hNn s ρ i
  rw [G.avg_step _ _ _ hn, abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) + 1),
    div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
  have hb : |G.future s ρ i n| ≤ G.B := by
    rw [← G.avg_shift]
    exact avg_bound (fun k => G.stream_bound s ρ i (k + 1)) hn
  have h : 2 * G.B / e ≤ (n : ℝ) + 1 :=
    hN.le.trans ((Nat.cast_le.mpr hNn).trans (by linarith))
  have hh := (div_le_iff₀ he).mp h
  exact (abs_sub _ _).trans (by linarith only [G.stream_bound s ρ i 0, hb, hh])

theorem continuation_dev (F : S → Profile A) {ρ : Profile A} {i : I}
    (hd : Deviation (glue F) ρ i) (t : S) :
    ∃ τ, Deviation (F t) τ i ∧ G.stream t ρ i = G.stream t τ i := by
  let τ := Function.update (F t) i (ρ i)
  have dev : Deviation (F t) τ i := fun j ne => Function.update_of_ne ne _ _
  refine ⟨τ, dev, G.stream_eq_of_initial ρ τ t i ?_⟩
  intro h u hu j
  by_cases ne : j = i
  · subst j
    simp [τ]
  rw [hd j ne, dev j ne]
  simp [glue, hu]

theorem continuation_eq (F : S → Profile A) (t : S) (i : I) :
    G.stream t (glue F) i = G.stream t (F t) i :=
  G.stream_eq_of_initial _ _ t i (fun h u hu j => by simp [glue, hu])

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem assemble {s : S} (x : Mix A s) (F : Joint A s → S → Profile A) :
    ∃ σ : Profile A, (∀ i, σ i [] s = x i) ∧ ∀ a, after σ s a = glue (F a) := by
  classical
  let σ₀ := F (fun i => Classical.choose (show ∃ d, 0 < (x i).mass d from by
    by_contra! h
    have := sum_nonpos (s := univ) (fun d _ => h d)
    rw [(x i).total] at this
    norm_num at this)) s
  let family : ∀ t, Mix A t := Function.update (fun t j => σ₀ j [] t) s x
  let tail : ∀ t, Joint A t → Profile A :=
    Function.update (fun _ _ => σ₀) s (fun a => glue (F a))
  refine ⟨prepend (fun j _ t => family t j) tail, ?_, ?_⟩
  · intro j
    change family s j = x j
    simp [family]
  · intro a
    rw [after_prepend]
    simp [tail]
end Game
end MathEconLib.GameTheory.Stochastic
