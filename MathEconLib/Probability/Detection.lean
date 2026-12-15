/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.Probability.FinDist.Law
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Identifying one changed source in a tree of independent draws

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

/-!
# Identifying a unilateral deviator on a finite tree

A node reveals a single draw. Its owner is a player, or `none` for Nature.
For a simultaneous independent draw, reveal its coordinates in a fixed order
with the prescribed marginal at each reveal. The deviator may even adapt to
earlier reveals within that stage. The common finite alphabet can be padded
with zero-probability branches. A Boolean mark at each leaf specifies the event.

The selection depends only on the prescribed tree and the public path. We
bound the joint probability of the event and an incorrect selection.
-/

noncomputable section
open Finset
open scoped Classical
namespace MathEconLib.Probability.Detection

/-- Finite tree of observed draws with a Boolean alarm at each leaf. -/
inductive Tree (I X : Type) [Fintype X] where
  | leaf (mark : Bool)
  | node (owner : Option I) (μ : Law X) (next : X → Tree I X)

namespace Tree

variable {I X : Type} [Fintype X]

/-- Backward recursion under the prescription. -/
def prob : Tree I X → ℝ
  | .leaf b => if b then 1 else 0
  | .node _ μ t => μ.mean fun x => (t x).prob

theorem prob_nonneg (T : Tree I X) : 0 ≤ T.prob := by
  induction T with
  | leaf b => cases b <;> simp [prob]
  | node o μ t ih =>
    rw [prob]
    exact sum_nonneg fun x _ => mul_nonneg (μ.pos x) (ih x)

/-- Alarm outcome for the specified observation path. -/
def event : Tree I X → List X → Bool
  | .leaf b, _ => b
  | .node _ _ _, [] => false
  | .node _ _ t, x :: xs => (t x).event xs

/-- A necessary condition for reaching a path under a deviation by `i`. -/
def possible : Tree I X → I → List X → Prop
  | .leaf _, _, _ => True
  | .node _ _ _, _, [] => False
  | .node o μ t, i, x :: xs =>
    (μ.mass x ≠ 0 ∨ o = some i) ∧ (t x).possible i xs

variable [DecidableEq I]

/-- Only draws owned by `i` are resampled. -/
def draw (o : Option I) (μ : Law X) (i : I) (τ : List X → Law X) : Law X :=
  if o = some i then τ [] else μ

/-- Expectation with arbitrary history-dependent resampling by `i`. -/
def expect : Tree I X → I → (List X → Law X) → (List X → ℝ) → ℝ
  | .leaf _, _, _, f => f []
  | .node o μ t, i, τ, f =>
    (draw o μ i τ).mean fun x => (t x).expect i (fun xs => τ (x :: xs)) (fun xs => f (x :: xs))

variable (T : Tree I X) (i : I) (τ : List X → Law X)

/-- Reproduce each prescribed draw. The fallback is only read past a leaf. -/
def follow (fallback : Law X) : Tree I X → List X → Law X
  | .leaf _, _ => fallback
  | .node _ μ _, [] => μ
  | .node _ _ t, x :: xs => (t x).follow fallback xs

theorem prescribed_event (fallback : Law X) :
    T.expect i (T.follow fallback) (fun xs => if T.event xs then 1 else 0) = T.prob := by
  induction T with
  | leaf => rfl
  | node o μ t ih =>
    simp only [expect, draw, follow, ite_self, event, prob]
    exact sum_congr rfl fun x _ => congrArg (μ.mass x * ·) (ih x)

theorem expect_const (c : ℝ) : T.expect i τ (fun _ => c) = c := by
  induction T generalizing τ with
  | leaf => rfl
  | node o μ t ih => simp only [expect, ih, Law.const]

theorem expect_add (f g : List X → ℝ) :
    T.expect i τ (fun h => f h + g h) = T.expect i τ f + T.expect i τ g := by
  induction T generalizing τ f g with
  | leaf => rfl
  | node o μ t ih =>
    rw [expect, expect, expect, ← Law.add]
    exact Law.congr_support _ fun x _ => ih x _ _ _

theorem expect_mul (c : ℝ) (f : List X → ℝ) :
    T.expect i τ (fun h => c * f h) = c * T.expect i τ f := by
  induction T generalizing τ f with
  | leaf => rfl
  | node o μ t ih =>
    rw [expect, expect, ← Law.smul]
    exact Law.congr_support _ fun x _ => ih x _ _

theorem expect_sum (s : Finset I) (f : I → List X → ℝ) :
    T.expect i τ (fun h => ∑ j ∈ s, f j h) = ∑ j ∈ s, T.expect i τ (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [expect_const]
  | @insert j s hj ih => simp only [sum_insert hj, expect_add, ih]

theorem expect_mono {f g : List X → ℝ} (h : ∀ xs, T.possible i xs → f xs ≤ g xs) :
    T.expect i τ f ≤ T.expect i τ g := by
  induction T generalizing τ f g with
  | leaf b => exact h [] trivial
  | node o μ t ih =>
    rw [expect, expect]
    refine Law.mono_support _ fun x hx => ih x _ fun xs hxs => h _ ⟨?_, hxs⟩
    by_cases ho : o = some i
    · exact Or.inr ho
    exact Or.inl (by simpa [draw, ho] using hx.ne')

/-- Expected loss of an identification rule. -/
def loss (T : Tree I X) (b : List X → I) (i : I) (ν : List X → Law X) : ℝ :=
  T.expect i ν (fun xs => if T.event xs = true ∧ b xs ≠ i then 1 else 0)

theorem loss_nonneg (T : Tree I X) (b : List X → I) (i : I) (ν : List X → Law X) :
    0 ≤ T.loss b i ν := by
  refine (T.expect_const i ν 0).symm.le.trans (T.expect_mono i ν ?_)
  intro xs _
  split <;> norm_num

/-- Give the owner the likelihood ratio for observing the event after this draw.
At zero parent probability every supported child also has probability zero. -/
def update (o : Option I) (w : I → ℝ) (p q : ℝ) (j : I) : ℝ :=
  if o = some j ∧ p ≠ 0 then w j * (q / p) else w j

variable [Fintype I] [Nonempty I]

/-- At the first unsupported draw, select its owner. Otherwise select an owner
with maximal final weight. The same rule works for all deviation plans. -/
def choose : Tree I X → (I → ℝ) → List X → I
  | .leaf _, w, _ => (exists_max_image univ w univ_nonempty).choose
  | .node _ _ _, _, [] => Classical.ofNonempty
  | .node o μ t, w, x :: xs =>
    if μ.mass x = 0 then o.getD Classical.ofNonempty
    else (t x).choose (update o w (μ.mean fun y => (t y).prob) (t x).prob) xs

/-- If player i owns the draw, the likelihood update preserves p / wᵢ
or drops it to zero. All rival weights remain fixed. On any other draw
both terms keep their means. At a missed alarm the rivals have total
weight at least wᵢ, so the leaf inequality follows from (c − wᵢ)² ≥ 0. -/
theorem weighted (w : I → ℝ) (hw : ∀ j, 0 ≤ w j) (hp : 0 < T.prob → 0 < w i) (c : ℝ) :
    2 * c * T.loss (T.choose w) i τ ≤
      c ^ 2 * (T.prob / w i) + ∑ j ∈ univ.erase i, w j := by
  induction T generalizing τ w with
  | leaf b =>
    unfold loss
    rw [expect]
    split
    · next h =>
        have hb : b = true := h.1
        subst b
        have pos := hp zero_lt_one
        have hmax := (exists_max_image univ w univ_nonempty).choose_spec.2 i (mem_univ i)
        have le := hmax.trans (single_le_sum (f := w) (fun j _ => hw j)
          (mem_erase.mpr ⟨h.2, mem_univ _⟩))
        refine le_trans ?_ (add_le_add_right le _)
        rw [prob, ite_eq_left rfl, mul_one, mul_one_div, ← sub_le_iff_le_add, le_div_iff₀ pos]
        linarith only [sq_nonneg (c - w i)]
    · rw [mul_zero]
      exact add_nonneg (mul_nonneg (sq_nonneg c) (div_nonneg (prob_nonneg _) (hw i)))
        (sum_nonneg fun j _ => hw j)
  | node o μ t ih =>
    let p := μ.mean fun y => (t y).prob
    let v := fun x => update o w p (t x).prob
    have hp' : 0 ≤ p := μ.nonneg fun y => (t y).prob_nonneg
    have parent (x) (hx : 0 < μ.mass x) (hq : 0 < (t x).prob) : 0 < p :=
      sum_pos' (fun y _ => mul_nonneg (μ.pos y) (t y).prob_nonneg)
        ⟨x, mem_univ _, mul_pos hx hq⟩
    have step (x) (hx : 0 < μ.mass x) :
        2 * c * (t x).loss ((node o μ t).choose w ∘ List.cons x) i (τ ∘ List.cons x) ≤
          c ^ 2 * ((t x).prob / v x i) + ∑ j ∈ univ.erase i, v x j := by
      have hv (j) : 0 ≤ v x j := by
        unfold v update
        split
        · exact mul_nonneg (hw j) (div_nonneg (t x).prob_nonneg hp')
        exact hw j
      have pos (hq : 0 < (t x).prob) : 0 < v x i := by
        have h := parent x hx hq
        unfold v update
        split
        · exact mul_pos (hp h) (div_pos hq h)
        exact hp h
      have eq : (node o μ t).choose w ∘ List.cons x = (t x).choose (v x) :=
        funext fun xs => by simp only [Function.comp_apply, choose, ite_eq_right hx.ne']; rfl
      rw [eq]
      exact ih x _ _ hv pos
    rw [loss, expect, ← Law.smul]
    by_cases ho : o = some i
    · refine le_trans (?_ : _ ≤ (draw o μ i τ).mean (fun _ =>
        c ^ 2 * (p / w i) + ∑ j ∈ univ.erase i, w j)) (Law.const _ _).le
      apply Law.mono
      intro x
      rcases (μ.pos x).eq_or_lt with hx | hx
      · simp only [choose, hx.symm, ↓reduceIte, ho, Option.getD_some, ne_eq, not_true_eq_false,
          and_false, expect_const, mul_zero]
        exact add_nonneg (mul_nonneg (sq_nonneg c) (div_nonneg hp' (hw i)))
          (sum_nonneg fun j _ => hw j)
      refine (step x hx).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)) ?_)
      · by_cases hq : (t x).prob = 0
        · rw [hq, zero_div]
          exact div_nonneg hp' (hw i)
        have h := parent x hx (lt_of_le_of_ne (t x).prob_nonneg (Ne.symm hq))
        have he : o = some i ∧ p ≠ 0 := ⟨ho,h.ne'⟩
        unfold v update
        rw [ite_eq_left he, mul_comm (w i), div_mul_eq_div_div, div_div_eq_mul_div,
          mul_div_cancel_left₀ _ hq]
      exact sum_le_sum fun j hj => by
        have h : o ≠ some j := by simpa [ho] using Ne.symm (mem_erase.mp hj).1
        simp [v,update,h]
    rw [draw, ite_eq_right ho]
    refine (μ.mono_support step).trans ?_
    rw [Law.add, Law.smul, ← Law.sum _ _ (fun j x => v x j)]
    simp only [v, update, ho, false_and, ↓reduceIte, Law.div, prob]
    refine le_of_eq (congrArg (_ + ·) (sum_congr rfl fun j _ => ?_))
    by_cases h : o = some j ∧ p ≠ 0
    · simp only [ite_eq_left h, Law.smul, Law.div]
      change w j * (p / p) = w j
      rw [div_self h.2, mul_one]
    simp only [ite_eq_right h, Law.const]

/-- Start all players at equal weight. -/
def select (xs : List X) : I := T.choose (fun _ => 1) xs

/-- Indicator of an event with a mistaken selection. -/
def miss (xs : List X) : ℝ := if T.event xs = true ∧ T.select xs ≠ i then 1 else 0

/-- The discriminant of the weighted bound at equal initial weights is
nonpositive, including when the event has probability zero. -/
theorem identification :
    T.expect i τ (T.miss i) ≤ Real.sqrt (((Fintype.card I : ℝ) - 1) * T.prob) := by
  let e := T.expect i τ (T.miss i)
  have h : discrim T.prob (-2 * e) ((Fintype.card I : ℝ) - 1) ≤ 0 := by
    apply discrim_le_zero
    intro c
    have b := T.weighted i τ (fun _ => 1) (fun _ => zero_le_one) (fun _ => zero_lt_one) c
    rw [div_one, sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ i), card_univ,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one] at b
    change 2 * c * e ≤ _ at b
    linarith only [b]
  change e ≤ _
  apply Real.le_sqrt_of_sq_le
  unfold discrim at h
  linarith only [h]

/-- One selector works simultaneously against all unilateral deviations. -/
theorem exists_selector :
    ∃ b : List X → I, ∀ (j : I) (σ : List X → Law X),
      T.expect j σ (fun xs => if T.event xs = true ∧ b xs ≠ j then 1 else 0)
        ≤ Real.sqrt (((Fintype.card I : ℝ) - 1) * T.prob) :=
  ⟨T.select, fun j σ => T.identification j σ⟩

/-- In a continuation-payoff comparison, a bound `B` on the extra loss
from an erroneous selection costs at most `B * √((n - 1) * p)` in expectation. -/
theorem continuation_bound {reward cap : List X → ℝ} {e B : ℝ} (hB : 0 ≤ B)
    (h : ∀ xs, T.possible i xs → reward xs ≤ cap xs + e + B * T.miss i xs) :
    T.expect i τ reward ≤ T.expect i τ cap + e +
      B * Real.sqrt (((Fintype.card I : ℝ) - 1) * T.prob) := by
  have h' := T.expect_mono i τ (f := reward)
    (g := fun xs => cap xs + e + B * T.miss i xs) h
  rw [expect_add, expect_add, expect_const, expect_mul] at h'
  exact h'.trans (add_le_add_right (mul_le_mul_of_nonneg_left (T.identification i τ) hB) _)

end Tree

/-! ## Connection to simultaneous independent moves -/

variable {I : Type} [DecidableEq I] {D : I → Type} [∀ j, Fintype (D j)]

/-- Reveal the prescribed marginals in the given order, starting with a
placeholder joint action. Later draws do not depend on earlier outcomes. -/
def reveal (μ : ∀ j, Law (D j)) (f : (∀ j, D j) → ℝ) :
    List I → (∀ j, D j) → ℝ
  | [], a => f a
  | j :: js, a => (μ j).mean fun d => reveal μ f js (Function.update a j d)

variable [Fintype I]

theorem reveal_partial (μ : ∀ j, Law (D j)) (f : (∀ j, D j) → ℝ)
    (js : List I) (hn : js.Nodup) (a : ∀ j, D j) :
    reveal μ f js a = ∑ b : ∀ j, D j,
      if ∀ k ∉ js, a k = b k then (∏ j ∈ js.toFinset, (μ j).mass (b j)) * f b else 0 := by
  induction js generalizing a with
  | nil =>
    rw [Fintype.sum_eq_single a]
    · simp [reveal]
    intro b hb
    have h : ¬ ∀ k ∉ ([] : List I), a k = b k :=
      fun e => hb (funext fun k => (e k (by simp)).symm)
    rw [ite_eq_right h]
  | cons j js ih =>
    obtain ⟨hj, hn⟩ := List.nodup_cons.mp hn
    simp only [reveal, Law.mean, ih hn, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_eq_single (b j)]
    · have hiff : (∀ k ∉ js, Function.update a j (b j) k = b k) ↔
          (∀ k ∉ j :: js, a k = b k) := by
        constructor
        · intro h k hk
          simp only [List.mem_cons, not_or] at hk
          simpa only [Function.update_of_ne hk.1] using h k hk.2
        intro h k hk
        by_cases e : k = j
        · subst k; rw [Function.update_self]
        rw [Function.update_of_ne e]
        exact h k (by simp [e, hk])
      simp only [hiff, List.toFinset_cons, prod_insert (by simpa using hj : j ∉ js.toFinset)]
      split <;> simp [mul_assoc]
    intro d hd
    have h : ¬ ∀ k ∉ js, Function.update a j d k = b k :=
      fun e => hd (by simpa using e j hj)
    rw [ite_eq_right h, mul_zero]

namespace Tree

variable {X : Type} [Fintype X]

/-- Convert a draw to the common public alphabet. -/
def encode {Y : Type} [Fintype Y] (e : Y → X) (μ : Law Y) : Law X where
  val x := ∑ y, if e y = x then μ.mass y else 0
  property := ⟨fun _ => sum_nonneg fun y _ => by split <;> [exact μ.pos y; exact le_rfl],
    by rw [sum_comm]; simp [Law.total]⟩

theorem encode_mean {Y : Type} [Fintype Y] (e : Y → X) (μ : Law Y) (f : X → ℝ) :
    (encode e μ).mean f = μ.mean (fun y => f (e y)) := by
  simp only [Law.mean, encode, Law.mass, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

variable (emit : ∀ j, D j → X) (read : ∀ j, X → D j)

/-- Embed one simultaneous stage in a reveal tree. The continuation
can include a Nature draw conditional on the completed joint action. -/
def block (μ : ∀ j, Law (D j)) (t : (∀ j, D j) → Tree I X) :
    List I → (∀ j, D j) → Tree I X
  | [], a => t a
  | j :: js, a => node (some j) (encode (emit j) (μ j)) fun x =>
      block μ t js (Function.update a j (read j x))

omit [Fintype I] in
theorem block_prob (hread : ∀ j d, read j (emit j d) = d)
    (μ : ∀ j, Law (D j)) (t : (∀ j, D j) → Tree I X)
    (js : List I) (a : ∀ j, D j) :
    (block emit read μ t js a).prob = reveal μ (fun b => (t b).prob) js a := by
  induction js generalizing a with
  | nil => rfl
  | cons j js ih => simp only [block, prob, encode_mean, hread, ih, reveal]

/-- Use the alternative marginal at the deviator's reveal, then switch to
the continuation specified by the public joint action. -/
def blockPlan (ν : ∀ j, Law (D j)) (future : (∀ j, D j) → List X → Law X) :
    List I → (∀ j, D j) → List X → Law X
  | [], a, xs => future a xs
  | j :: _, _, [] => encode (emit j) (ν j)
  | j :: js, a, x :: xs => blockPlan ν future js (Function.update a j (read j x)) xs

theorem block_expect (hread : ∀ j d, read j (emit j d) = d)
    (μ ν : ∀ j, Law (D j)) (i : I) (hν : ∀ j, j ≠ i → ν j = μ j)
    (t : (∀ j, D j) → Tree I X) (future : (∀ j, D j) → List X → Law X)
    (js : List I) (hn : js.Nodup) (a : ∀ j, D j) (f : List X → ℝ) :
    (block emit read μ t js a).expect i (blockPlan emit read ν future js a) f =
      reveal ν (fun b => (t b).expect i (future b)
        (fun xs => f (js.map (fun j => emit j (b j)) ++ xs))) js a := by
  induction js generalizing a f with
  | nil => rfl
  | cons j js ih =>
    obtain ⟨hj, hn⟩ := List.nodup_cons.mp hn
    have hd : draw (some j) (encode (emit j) (μ j)) i
        (blockPlan emit read ν future (j :: js) a) = encode (emit j) (ν j) := by
      by_cases he : j = i
      · simp [draw, blockPlan, he]
      simp [draw, he, hν j he]
    rw [block, expect, hd, encode_mean, reveal]
    refine sum_congr rfl fun d _ => congrArg ((ν j).mass d * ·) ?_
    simp only [blockPlan, hread]
    rw [ih hn _ (fun xs => f (emit j d :: xs)), reveal_partial _ _ js hn,
      reveal_partial _ _ js hn]
    refine sum_congr rfl fun b _ => ?_
    split
    · next h =>
        have he : d = b j := by simpa using h j hj
        simp only [List.map_cons, List.cons_append, he]
    · rfl

omit [Fintype I] in
theorem block_event (hread : ∀ j d, read j (emit j d) = d)
    (μ : ∀ j, Law (D j)) (t : (∀ j, D j) → Tree I X)
    (js : List I) (a b : ∀ j, D j) (h : ∀ j ∉ js, a j = b j) (xs : List X) :
    (block emit read μ t js a).event (js.map (fun j => emit j (b j)) ++ xs) =
      (t b).event xs := by
  induction js generalizing a with
  | nil =>
    have he : a = b := funext fun j => h j (by simp)
    subst a
    rfl
  | cons j js ih =>
    simp only [block, List.map_cons, List.cons_append, event, hread]
    apply ih
    intro k hk
    by_cases e : k = j
    · subst k; rw [Function.update_self]
    rw [Function.update_of_ne e]
    exact h k (by simp [e, hk])

end Tree

namespace Tree
variable {I X : Type} [Fintype X]

theorem prob_le_one (T : Tree I X) : T.prob ≤ 1 := by
  induction T with
  | leaf mark => simp [prob]; split <;> norm_num
  | node o μ t ih =>
    rw [prob]
    exact (μ.mono ih).trans_eq (μ.const 1)
end Tree

end MathEconLib.Probability.Detection
