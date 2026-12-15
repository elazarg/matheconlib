/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Direction
public import MathEconLib.GameTheory.Stochastic.Occupation.Implementation

/-!
# Coalition

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game

/-! Simultaneous pure departures and the corresponding rare product.
On an event inaccessible to every proper subcoalition, the law is the
prescribed pure change multiplied by exactly the product of its mixing
weights. -/
section
open Finset Filter Topology Discounted Occupation

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] {s : S}

/-- Fix the actions of a coalition and retain the other mixed choices. -/
def force (x : Mix A s) (a : Joint A s) (H : Finset I) : Mix A s :=
  fun i => if i ∈ H then pointMass (a i) else x i

/-- Mix a prescribed joint action into the current independent choices. -/
def tremble (x : Mix A s) (a : Joint A s) (H : Finset I) (n : ℕ) : Mix A s :=
  fun i => if i ∈ H then blend (x i) (a i) n else x i

section
omit [Fintype S]

omit [Fintype I] in
theorem force_one (x : Mix A s) (a : Joint A s) (i : I) :
    force x a {i} = Function.update x i (pointMass (a i)) := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [force]
  simp [force, hj]

omit [Fintype I] in
theorem force_insert (x : Mix A s) (a : Joint A s) (H : Finset I) (i : I) :
    force (force x a {i}) a H = force x a (insert i H) := by
  funext j
  by_cases he : j ∈ H <;> simp [force, he]

omit [Fintype I] in
theorem tremble_limit (x : Mix A s) (a : Joint A s) (H : Finset I) :
    Tendsto (tremble x a H) atTop (𝓝 x) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  by_cases hi : i ∈ H
  · simpa only [tremble, hi, ↓reduceIte] using blend_limit (x i) (a i)
  simpa only [tremble, hi, ↓reduceIte] using
    (tendsto_const_nhds (x := x i) (f := (atTop : Filter ℕ)))

omit [Fintype I] in
theorem tremble_support (x : Mix A s) (a : Joint A s) (H : Finset I) (n : ℕ)
    (i : I) (d : A s i) (h : 0 < (tremble x a H n i).mass d) :
    0 < (x i).mass d ∨ (i ∈ H ∧ d = a i) := by
  by_cases hi : i ∈ H
  · simp only [tremble, hi, ↓reduceIte] at h
    exact (blend_support _ _ _ _ h).imp_right (fun e => ⟨hi, e⟩)
  left
  simpa [tremble, hi] using h

theorem tremble_split (x : Mix A s) (a : Joint A s) (H : Finset I) (n : ℕ)
    (i : I) (hi : i ∉ H) (f : Joint A s → ℝ) :
    (joint (tremble x a (insert i H) n)).mean f =
      (n : ℝ)/(n + 1) * (joint (tremble x a H n)).mean f +
      1/(n+1 : ℝ) * (joint (tremble (force x a {i}) a H n)).mean f := by
  let y := tremble x a (insert i H) n
  let v := tremble x a H n
  let w := tremble (force x a {i}) a H n
  have vj (j) (hj : j ≠ i) : v j = y j := by simp [v, y, tremble, hj]
  have wj (j) (hj : j ≠ i) : w j = y j := by simp [w, y, tremble, force, hj]
  have vi : v i = x i := by simp [v, tremble, hi]
  have wi : w i = pointMass (a i) := by simp [w, tremble, hi, force]
  have yi : y i = blend (x i) (a i) n := by simp [y, tremble]
  rw [disintegrate i y, disintegrate i v, disintegrate i w]
  simp only [play_congr i vj, play_congr i wj, vi, wi, yi, blend, Law.mass, Law.mean,
    add_mul, sum_add_distrib, mul_sum, mul_assoc]

theorem tremble_factor (x : Mix A s) (a : Joint A s) (H : Finset I) (n : ℕ)
    (f : Joint A s → ℝ) (hz : ∀ K, K ⊂ H → (joint (force x a K)).mean f = 0) :
    (joint (tremble x a H n)).mean f =
      (1 / (n+1 : ℝ)) ^ H.card * (joint (force x a H)).mean f := by
  induction H using Finset.induction_on generalizing x with
  | empty =>
    have e : tremble x a ∅ n = force x a ∅ := by funext j; simp [tremble, force]
    simp [e]
  | @insert i H hi ih =>
    have hh := ssubset_insert hi
    have zero := ih x (fun K hk => hz K (hk.trans hh))
    rw [hz H hh, mul_zero] at zero
    have step := ih (force x a {i}) (fun K hk => by
      rw [force_insert]
      apply hz
      obtain ⟨j, hj, hj'⟩ := Finset.exists_of_ssubset hk
      refine ⟨insert_subset_insert i hk.1, fun h => ?_⟩
      rcases mem_insert.mp (h (mem_insert_of_mem hj)) with eq | he
      · exact hi (eq ▸ hj)
      exact hj' he)
    rw [tremble_split _ _ _ _ _ hi, zero, mul_zero, zero_add, step, force_insert,
      card_insert_of_notMem hi, pow_succ]
    ring
end

variable {G : Game A} {C : Finset S} {x : Mix A s} {a : Joint A s}
    {H : Finset I} {q : ℝ} {ρ : Law S}

theorem Stays.force_empty (h : G.Stays C x) (a : Joint A s) : G.Stays C (force x a ∅) := by
  have eq : force x a ∅ = x := by funext j; simp [force]
  exact eq.symm ▸ h

theorem Stays.proper_singleton (h : G.Stays C x) (a : Joint A s) (k : I) :
    ∀ K, K ⊂ ({k} : Finset I) → G.Stays C (force x a K) :=
  fun _ hK => (eq_empty_of_ssubset_singleton hK).symm ▸ h.force_empty a

/-- A fixed conditional distribution of the first departing transitions. -/
structure MinimalExit (G : Game A) (C : Finset S) (x : Mix A s)
    (a : Joint A s) (H : Finset I) (q : ℝ) (ρ : Law S) : Prop where
  active : H.Nonempty
  positive : 0 < q
  exit : G.Exit C (force x a H) q ρ
  stay : ∀ K, K ⊂ H → G.Stays C (force x a K)

theorem MinimalExit.scale (h : G.MinimalExit C x a H q ρ) (n : ℕ) :
    G.Exit C (tremble x a H n) ((1/(n+1 : ℝ))^H.card * q) ρ := by
  intro t
  rw [mul_assoc, ← h.exit t]
  by_cases ht : t ∈ C
  · simp [ht]
  simp only [ht, ↓reduceIte]
  apply tremble_factor x a H n (fun b => (G.move s b).mass t)
  intro K hk
  exact le_antisymm (le_of_not_gt fun hp => ht (h.stay K hk t hp))
    ((transition G (force x a K)).pos t)
end

/-! A minimal joint exit, or a unilateral exit with zero conditional
excess for its owner, generates the required family of rare departures. -/
section
open Finset Filter Topology Discounted Occupation Correction

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable (G : Game A) {s : S}

theorem continuous_hazard (C : Finset S) (i : I) (d : A s i) :
    Continuous (fun x : Mix A s => (G.kernel C x i).p d) := by
  apply continuous_finsetSum
  intro t _
  by_cases ht : t ∈ C
  · simp only [kernel, ht, ↓reduceIte]
    exact continuous_const
  simp only [kernel, ht, ↓reduceIte]
  exact continuous_play_mean i (fun a => (G.move s a).mass t) d

variable {G} {C : Finset S} {x : Mix A s} {a : Joint A s}
    {H : Finset I} {q : ℝ} {ρ : Law S} {η : ℝ} {D : G.Data}
    {w : I → ℝ} {u : S → I → ℝ} {V : S → (I → ℝ) → ℝ}

open Classical in
theorem Stays.zero_exit (h : G.Stays C x) (t : S) :
    (if t ∈ C then 0 else (transition G x).mass t) = 0 := by
  split
  · rfl
  · exact le_antisymm (le_of_not_gt fun hp => ‹t ∉ C› (h t hp)) ((transition G x).pos _)

theorem Stays.zero_entry (h : G.Stays C x) (i : I) (d : A s i)
    (hd : 0 < (x i).mass d) (t : S) : (G.kernel C x i).exit d t = 0 := by
  have hz : G.Exit C x 0 (pointMass s) :=
    fun t => by simpa only [zero_mul] using h.zero_exit t
  have law := hz.law i t
  rw [zero_mul] at law
  have ub : (x i).mass d * (G.kernel C x i).exit d t ≤ 0 :=
    (single_le_sum (f := fun b => (x i).mass b * (G.kernel C x i).exit b t)
      (fun b _ => mul_nonneg ((x i).pos b) ((G.kernel C x i).pos b t))
      (mem_univ d)).trans_eq law
  exact le_antisymm (nonpos_of_mul_nonpos_right ub hd) ((G.kernel C x i).pos _ _)

theorem MinimalExit.base (h : G.MinimalExit C x a H q ρ) : G.Stays C x := by
  have he : force x a ∅ = x := by funext j; simp [force]
  exact he ▸ h.stay ∅ (empty_ssubset.mpr h.active)

theorem MinimalExit.regular (h : G.MinimalExit C x a H q ρ) (i : I) (hi : H ≠ {i})
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ d, 0 < (tremble x a H n i).mass d →
      (G.kernel C (tremble x a H n) i).p d ≤ δ := by
  classical
  refine eventually_all.mpr fun d => ?_
  by_cases ha : 0 < (x i).mass d ∨ (i ∈ H ∧ d = a i)
  · have zero (t) : (G.kernel C x i).exit d t = 0 := by
      rcases ha with hp | ⟨hm, rfl⟩
      · exact h.base.zero_entry i d hp t
      have sub : ({i} : Finset I) ⊂ H :=
        ⟨singleton_subset_iff.mpr hm, fun he =>
          hi (Subset.antisymm he (singleton_subset_iff.mpr hm))⟩
      have hs := (h.stay {i} sub).zero_exit t
      rw [force_one] at hs
      exact hs
    have hz : (G.kernel C x i).p d = 0 := by simp only [Kernel.p, zero, sum_const_zero]
    have lim := ((G.continuous_hazard C i d).tendsto x).comp (tremble_limit x a H)
    filter_upwards [lim.eventually (ge_mem_nhds (hz.trans_lt hd))] with n hn _
    exact hn
  exact Eventually.of_forall fun n hp => (ha (tremble_support x a H n i d hp)).elim

theorem MinimalExit.special (h : G.MinimalExit C x a H q ρ) (i : I) (hi : H = {i})
    (hz : ρ.mean (offset w u i) = 0) (n : ℕ) :
    ∀ d, 0 < (tremble x a H n i).mass d →
      (G.kernel C (tremble x a H n) i).row (offset w u i) d = 0 := by
  subst H
  intro d hd
  have eq : Function.update (tremble x a {i} n) i (pointMass d) =
      Function.update x i (pointMass d) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    simp [hj, tremble]
  have same (t) : (G.kernel C (tremble x a {i} n) i).exit d t =
      (G.kernel C x i).exit d t := by simp only [kernel, response, eq]
  simp only [Kernel.row, same]
  rcases tremble_support x a {i} n i d hd with hp | ⟨_, rfl⟩
  · simp only [h.base.zero_entry i d hp, zero_mul, sum_const_zero]
  have hm (t : S) : (G.kernel C x i).exit (a i) t = q * ρ.mass t := by
    have e := h.exit t
    rw [force_one] at e
    exact e
  simp only [hm, mul_assoc, ← mul_sum]
  change q * ρ.mean (offset w u i) = 0
  rw [hz, mul_zero]

theorem MinimalExit.departure (h : G.MinimalExit C x a H q ρ)
    (hη : 0 < η) (safe : G.Admits D.m w (3 * η) C x)
    (neutral : ∀ i, H = {i} → ρ.mean (offset w u i) = 0) :
    G.Departure D η C s w u ρ := by
  intro ε hp
  let δ := min ε (1/2)
  have pd : 0 < δ := lt_min hp (by norm_num)
  let y := tremble x a H
  have near : ∀ᶠ n in atTop, ∀ i d, G.ordinary s D.m (y n) i d ≤ w i + 5 * η := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun d => ?_
    have lim := ((continuous_play_mean i
      (fun b : Joint A s => (G.move s b).mean (fun t => D.m t i)) d).tendsto x).comp
      (tremble_limit x a H)
    exact lim.eventually (ge_mem_nhds ((safe.2 i d).trans_lt (by linarith)))
  have adm : ∀ᶠ n in atTop, ∀ i,
      (G.kernel C (y n) i).Admissible (offset w u i) δ := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : H = {i}
    · exact Eventually.of_forall fun n => Or.inr (h.special i hi (neutral i hi) n)
    exact (h.regular i hi pd).mono fun n hn => Or.inl hn
  have lim : Tendsto (fun n : ℕ => (1 / (n+1 : ℝ)) ^ H.card * q) atTop (𝓝 0) := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat.pow H.card).mul_const q
    rwa [zero_pow (card_pos.mpr h.active).ne', zero_mul] at ht
  obtain ⟨n, sn, an, hn⟩ := (near.and (adm.and (lim.eventually (ge_mem_nhds pd)))).exists
  have pq := h.positive
  exact ⟨y n, _, δ, min_le_left _ _, by positivity, hn, min_le_right _ _, h.scale n, an, sn⟩

theorem Exit.outside (h : G.Exit C x q ρ) (hq : 0 < q)
    (t : S) (ht : 0 < ρ.mass t) : t ∉ C := by
  intro hi
  have he := h t
  rw [ite_eq_left hi] at he
  exact (mul_pos hq ht).ne he

theorem MinimalExit.direction {c : ℝ} (h : G.MinimalExit C x a H q ρ)
    (hV : G.Potential D.m η c V)
    (ha : ∀ t ∈ C, ¬ G.Statewise t) (hbox : ∀ t ∈ C, w ∈ D.box η t)
    (hη : 0 < η) (lη : η ≤ 1) (hu : D.Inputs η u)
    (conn : G.Communicates D.m w (3 * η) C) (hs : s ∈ C)
    (safe : G.Admits D.m w (3 * η) C x)
    (neutral : ∀ i, H = {i} → ρ.mean (offset w u i) = 0) :
    fderiv ℝ (V s) w (fun i => ρ.mean (offset w u i)) ≤
      ρ.mean (fun t => G.live V t (u t)) - V s w :=
  hV.direction ha hbox hη lη hu (fun _ ht => hV.common ha hbox hη lη conn ht hs)
    hs (h.departure hη safe neutral)

theorem MinimalExit.negative {c : ℝ} (h : G.MinimalExit C x a H q ρ)
    (hV : G.Potential D.m η c V)
    (ha : ∀ t ∈ C, ¬ G.Statewise t) (hbox : ∀ t ∈ C, w ∈ D.box η t)
    (hη : 0 < η) (lη : η ≤ 1) (hu : D.Inputs η u)
    (conn : G.Communicates D.m w (3 * η) C) (hs : s ∈ C)
    (safe : G.Admits D.m w (3 * η) C x)
    (neutral : ∀ i, H = {i} → ρ.mean (offset w u i) = 0)
    (low : ∀ t ∉ C, G.live V t (u t) < V s w) :
    fderiv ℝ (V s) w (fun i => ρ.mean (offset w u i)) < 0 := by
  have hd := h.direction hV ha hbox hη lη hu conn hs safe neutral
  have out := ρ.below (f := fun t => G.live V t (u t))
    (fun t ht => low t (h.exit.outside h.positive t ht))
  exact hd.trans_lt (sub_neg.mpr out)
end

end MathEconLib.GameTheory.Stochastic.Game
end
