/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.Probability.FinDist.Law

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

/-- Select the first player to leave support, if any. An unsupported
Nature move has zero mass under all unilateral deviations. -/
def firstOff : Tree I X → List X → Option I
  | .leaf _, _ | .node _ _ _, [] => none
  | .node o μ t, x :: xs =>
    if μ.mass x = 0 then o else (t x).firstOff xs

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
    simp only [expect, Law.mean, ← sum_add_distrib, ← mul_add]
    exact sum_congr rfl fun x _ => congrArg (_ * ·)
      (ih x _ (fun h => f (x :: h)) (fun h => g (x :: h)))

theorem expect_mul (c : ℝ) (f : List X → ℝ) :
    T.expect i τ (fun h => c * f h) = c * T.expect i τ f := by
  induction T generalizing τ f with
  | leaf => rfl
  | node o μ t ih =>
    simp only [expect, Law.mean, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_left_comm c, ih x _ (fun h => f (x :: h))]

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
    refine sum_le_sum fun x _ => ?_
    by_cases hz : (draw o μ i τ).mass x = 0
    · simp [hz]
    refine mul_le_mul_of_nonneg_left (ih x _ ?_) ((draw o μ i τ).pos x)
    intro xs hxs
    apply h
    refine ⟨?_, hxs⟩
    by_cases ho : o = some i
    · exact Or.inr ho
    exact Or.inl (by simpa [draw, ho] using hz)

/-- The after/before likelihood factor, with a neutral zero-denominator convention. -/
def ratio (μ : Law X) (z : X → ℝ) (x : X) : ℝ :=
  if μ.mean z = 0 then 1 else z x / μ.mean z

theorem ratio_mean (μ : Law X) (z : X → ℝ) : μ.mean (ratio μ z) = 1 := by
  unfold ratio
  by_cases hz : μ.mean z = 0
  · simp only [hz, ↓reduceIte, Law.const]
  simp only [ite_eq_right hz, div_eq_mul_inv]
  change (∑ x, μ.mass x * (z x * (μ.mean z)⁻¹)) = 1
  simp only [← mul_assoc, ← sum_mul]
  exact mul_inv_cancel₀ hz

/-- Multiply factors for a set of owners. Freeze at the first unsupported draw. -/
def score : Tree I X → (Option I → Prop) → List X → ℝ
  | .leaf _, _, _ | .node _ _ _, _, [] => 1
  | .node o μ t, C, x :: xs =>
    if μ.mass x = 0 then 1 else
      (if C o then ratio μ (fun y => (t y).prob) x else 1) * (t x).score C xs

omit [DecidableEq I] in
theorem score_nonneg (C : Option I → Prop) (xs : List X) : 0 ≤ T.score C xs := by
  induction T generalizing xs with
  | leaf => exact zero_le_one
  | node o μ t ih =>
    cases xs with
    | nil => exact zero_le_one
    | cons x xs =>
      rw [score]
      split
      · exact zero_le_one
      refine mul_nonneg ?_ (ih x xs)
      split
      · unfold ratio
        split
        · exact zero_le_one
        exact div_nonneg (prob_nonneg _) (prob_nonneg (node o μ t))
      exact zero_le_one

/-- Sequential conditioning works for any group of owners excluding `i`,
including both a single rival and the coalition of all rivals with Nature. -/
theorem score_mean (C : Option I → Prop) (hC : ¬ C (some i)) :
    T.expect i τ (T.score C) = 1 := by
  induction T generalizing τ with
  | leaf => rfl
  | node o μ t ih =>
    rw [expect]
    let r := ratio μ (fun y => (t y).prob)
    calc
      _ = (draw o μ i τ).mean (fun x => if C o then r x else 1) := by
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : μ.mass x = 0
        · by_cases ho : o = some i
          · simp only [score, hx, ↓reduceIte, ho, ite_eq_right hC, expect_const]
          simp [draw, ho, hx]
        simp only [score, ite_eq_right hx, expect_mul, ih, mul_one]
        rfl
      _ = 1 := by
        by_cases ho : C o
        · have hne : o ≠ some i := fun e => hC (e ▸ ho)
          simp only [ite_eq_left ho, draw, ite_eq_right hne]
          exact ratio_mean _ _
        simp only [ite_eq_right ho, Law.const]

/-- An individual player's product. -/
def own (j : I) := T.score (fun o => o = some j)

/-- Product of all factors except `i`'s, including those of Nature. -/
def rest := T.score (fun o => o ≠ some i)

theorem rest_mean : T.expect i τ (T.rest i) = 1 :=
  T.score_mean i τ _ (by simp)

theorem own_mean {j : I} (hj : j ≠ i) : T.expect i τ (T.own j) = 1 :=
  T.score_mean i τ _ (by simpa using Ne.symm hj)

private theorem split_factor (o : Option I) (μ : Law X) (t : X → Tree I X)
    {x : X} (hx : μ.mass x ≠ 0) (xs : List X) :
    (node o μ t).rest i (x :: xs) * (node o μ t).own i (x :: xs) =
      ratio μ (fun y => (t y).prob) x * ((t x).rest i xs * (t x).own i xs) := by
  by_cases ho : o = some i <;>
    simp [rest, own, score, hx, ho, mul_left_comm, mul_assoc]

/-- On every possible event path, either the first unsupported draw
identifies the deviator, or the two complementary products telescope.
This also deals with `prob = 0` without dividing by the root probability. -/
theorem telescope (xs : List X) (hp : T.possible i xs) (he : T.event xs = true)
    (ho : T.firstOff xs ≠ some i) :
    T.firstOff xs = none ∧ T.prob * (T.rest i xs * T.own i xs) = 1 := by
  induction T generalizing xs with
  | leaf b => change b = true at he; subst b; exact ⟨rfl, by simp [prob, own, rest, score]⟩
  | node o μ t ih =>
    cases xs with
    | nil => exact False.elim hp
    | cons x xs =>
      rw [possible] at hp
      rw [event] at he
      by_cases hx : μ.mass x = 0
      · exact (ho (by rw [firstOff, ite_eq_left hx]; exact hp.1.resolve_left (not_not.mpr hx))).elim
      rw [firstOff, ite_eq_right hx] at ho ⊢
      obtain ⟨hn, ht⟩ := ih x xs hp.2 he ho
      refine ⟨hn, ?_⟩
      have hchild : 0 < (t x).prob := lt_of_le_of_ne (prob_nonneg _) fun e => by
        rw [← e, zero_mul] at ht
        exact zero_ne_one ht
      have hpar : 0 < μ.mean (fun y => (t y).prob) :=
        sum_pos' (fun y _ => mul_nonneg (μ.pos y) (prob_nonneg _))
          ⟨x, mem_univ _, mul_pos (lt_of_le_of_ne (μ.pos x) (Ne.symm hx)) hchild⟩
      rw [prob, split_factor i o μ t hx, ← mul_assoc, ratio, ite_eq_right hpar.ne',
        mul_div_cancel₀ _ hpar.ne']
      exact ht

variable [Fintype I] [Nonempty I]

/-- Ties are settled by a fixed choice, independent of the deviation. -/
def leader (xs : List X) : I :=
  (exists_max_image univ (fun j => T.own j xs) univ_nonempty).choose

omit [DecidableEq I] in
theorem leader_max (xs : List X) : T.own i xs ≤ T.own (T.leader xs) xs :=
  (exists_max_image univ (fun j => T.own j xs) univ_nonempty).choose_spec.2 i (mem_univ i)

/-- A deterministic rule on public histories, common to all deviations. -/
def select (xs : List X) : I := (T.firstOff xs).getD (T.leader xs)

/-- Indicator of the joint event of an event leaf and an incorrect selection. -/
def miss (xs : List X) : ℝ := if T.event xs = true ∧ T.select xs ≠ i then 1 else 0

/-- Sum of the scores of the other possible sources. -/
def rivals (xs : List X) := ∑ j ∈ univ.erase i, T.own j xs

theorem rivals_mean : T.expect i τ (T.rivals i) = (Fintype.card I : ℝ) - 1 := by
  unfold rivals
  rw [expect_sum T i τ _ T.own]
  have hcard : 1 ≤ Fintype.card I := Fintype.card_pos
  calc
    _ = ∑ _j ∈ univ.erase i, (1 : ℝ) :=
      sum_congr rfl fun _ hj => T.own_mean i τ (mem_erase.mp hj).1
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ i), card_univ,
        Nat.cast_sub hcard, Nat.cast_one]

/-- A quadratic version of Cauchy–Schwarz. The free scalar will be set
to the error probability after averaging. -/
private theorem quadratic {a b : ℝ} (ha : 0 ≤ a) (h : 1 ≤ a * b) (c : ℝ) :
    2 * c ≤ c ^ 2 * a + b := by
  have hap : 0 < a := lt_of_le_of_ne ha fun e => by
    rw [← e, zero_mul] at h
    exact not_le_of_gt zero_lt_one h
  apply (mul_le_mul_iff_right₀ hap).mp
  linarith only [sq_nonneg (c * a - 1), h]

theorem miss_bound (c : ℝ) (xs : List X) (hp : T.possible i xs) :
    2 * c * T.miss i xs ≤ c ^ 2 * T.rest i xs + T.prob * T.rivals i xs := by
  have hrest : 0 ≤ T.rest i xs := T.score_nonneg _ _
  have hown (j : I) : 0 ≤ T.own j xs := T.score_nonneg _ _
  unfold miss
  split
  · next h =>
      have ho : T.firstOff xs ≠ some i := fun e => h.2 (by simp [select, e])
      obtain ⟨hn, ht⟩ := T.telescope i xs hp h.1 ho
      have hne : T.leader xs ≠ i := by simpa [select, hn] using h.2
      have hs : T.own i xs ≤ T.rivals i xs :=
        (T.leader_max i xs).trans
          (single_le_sum (f := fun j => T.own j xs) (fun j _ => hown j)
            (mem_erase.mpr ⟨hne, mem_univ _⟩))
      rw [mul_one]
      apply quadratic hrest
      rw [mul_left_comm, ← ht]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hrest) T.prob_nonneg
  · rw [mul_zero]
    exact add_nonneg (mul_nonneg (sq_nonneg _) hrest)
      (mul_nonneg T.prob_nonneg (sum_nonneg fun j _ => hown j))

/-- Finite-tree identification bound, including zero-probability events.
The same selector works for every player and every unilateral deviation. -/
theorem identification :
    T.expect i τ (T.miss i) ≤ Real.sqrt (((Fintype.card I : ℝ) - 1) * T.prob) := by
  let c := T.expect i τ (T.miss i)
  have h := T.expect_mono i τ
    (f := fun xs => 2 * c * T.miss i xs)
    (g := fun xs => c ^ 2 * T.rest i xs + T.prob * T.rivals i xs)
    (T.miss_bound i c)
  rw [expect_add, expect_mul, expect_mul, expect_mul, rest_mean, rivals_mean] at h
  apply Real.le_sqrt_of_sq_le
  unfold c at h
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
variable {I X : Type} [DecidableEq I] [Fintype X]

/-- Expected loss of an identification rule. -/
def loss (T : Tree I X) (b : List X → I) (i : I) (ν : List X → Law X) : ℝ :=
  T.expect i ν (fun xs => if T.event xs = true ∧ b xs ≠ i then 1 else 0)

theorem loss_nonneg (T : Tree I X) (b : List X → I) (i : I) (ν : List X → Law X) :
    0 ≤ T.loss b i ν := by
  refine (T.expect_const i ν 0).symm.le.trans (T.expect_mono i ν ?_)
  intro xs _
  split <;> norm_num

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
