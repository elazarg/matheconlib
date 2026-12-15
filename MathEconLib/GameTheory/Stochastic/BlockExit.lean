/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Saddles

/-!
# Block Exit

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

/-!
Minimal departures from a bottom class have positive chance of leaving
the full pending set. A departure strictly inside the pending set would
remain available to the graph after a small independent perturbation.
-/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Finset Filter Topology Discounted Occupation Index

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C H : Finset S} {η c b : ℝ} {D : G.Data}
    {w e : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}

theorem Stays.mono {K : Finset S} (h : G.Stays C x) (hsub : C ⊆ K) : G.Stays K x :=
  fun t ht => hsub (h t ht)

theorem Exit.trans_inside (ex : G.Exit C x q ρ) (sub : C ⊆ H)
    (hi : ∀ t, 0 < ρ.mass t → t ∈ H) : G.Stays H x := by
  intro t ht
  by_contra ht'
  have he := ex t
  rw [ite_eq_right (fun k => ht' (sub k)), le_antisymm (le_of_not_gt (fun k => ht' (hi t k)))
    (ρ.pos t), mul_zero] at he
  exact ht.ne' he

theorem Exit.average {f : S → ℝ} {k : ℝ} (h : G.Exit C x q ρ)
    (hi : ∀ t ∈ C, f t = k) :
    (transition G x).mean f = k + q * ρ.mean (fun t => f t - k) := by
  rw [← h.mean, forecast, ← transition_mean, ← Law.const (transition G x) k]
  rw [← Law.add]
  refine Law.congr_support _ fun t _ => ?_
  by_cases ht : t ∈ C
  · simp [ht, hi t ht]
  simp [ht, Law.const]

theorem MinimalExit.inside (ex : G.MinimalExit C x a J q ρ)
    (sub : C ⊆ H) (hi : ∀ t, 0 < ρ.mass t → t ∈ H) (n : ℕ) :
    G.Stays H (tremble x a J n) := (ex.scale n).trans_inside sub hi

variable {m : S → I → ℝ} {κ : ℝ}

theorem Admits.near_safe (hx : G.Admits m w η H x) (lt : η < κ)
    (a : Joint A s) (J : Finset I) :
    ∀ᶠ n in atTop, ∀ i d, G.ordinary s m (tremble x a J n) i d ≤ w i + κ := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun d => ?_
  have lim := ((continuous_play_mean i
    (fun z : Joint A s => (G.move s z).mean (fun t => m t i)) d).tendsto x).comp
    (tremble_limit x a J)
  exact lim.eventually (ge_mem_nhds ((hx.2 i d).trans_lt (add_lt_add_right lt _)))

/-- A minimal departure from a bottom class must sometimes leave its
parent. Otherwise a small independent change would give a forbidden edge. -/
theorem MinimalExit.escapes (ex : G.MinimalExit C x a J q ρ)
    (bot : FiniteGraph.BottomIn (G.Edge m w κ H) H C)
    (lt : η < κ) (hs : s ∈ C) (hx : G.Admits m w η H x) :
    ∃ t, 0 < ρ.mass t ∧ t ∉ H := by
  by_contra! hi
  obtain ⟨n, sn⟩ := (hx.near_safe lt a J).exists
  have st : G.Stays C (tremble x a J n) := fun t ht =>
    bot.2.2.1 s hs t ⟨bot.2.1 hs, _, ⟨ex.inside bot.2.1 hi n, sn⟩, ht⟩
  obtain ⟨t, pt⟩ := ρ.some_mass
  have hz := (ex.scale n) t
  rw [st.zero_exit] at hz
  have pq := ex.positive
  exact (show 0 < (1/((n:ℝ)+1))^J.card * q * ρ.mass t by positivity).ne hz

namespace Block
variable (B : Block D η c V H C b w u)
include B

theorem near_safe (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (a : Joint A s) (J : Finset I) :
    ∀ᶠ n in atTop, ∀ i d, G.ordinary s D.m (tremble x a J n) i d ≤ w i + 3*η :=
  (B.toPending.top_safe hx stay).near_safe (by linarith only [B.land.small.1]) a J

theorem exit_low (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (ex : G.MinimalExit C x a J q ρ) :
    ρ.mean (fun t => G.live V t (u t)) < V s w := by
  rw [B.level s (B.sub hs)]
  by_contra! he
  obtain ⟨t, pt, nt⟩ := ex.escapes B.bottom
    (show η < 3 * η by linarith only [B.land.small.1]) hs (B.toPending.top_safe hx stay)
  have all (v) (_ : 0 < ρ.mass v) : G.live V v (u v) ≤ b := by
    by_cases mv : v ∈ H
    · simp [live, B.unsolved v mv, B.fixed v mv, B.level v mv]
    exact (B.low v mv).le
  exact (B.low t nt).ne (ρ.at_ceiling he all t pt)

theorem sign (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (ex : G.MinimalExit C x a J q ρ)
    (neutral : ∀ i, J = {i} → ρ.mean (offset w u i) = 0) :
    fderiv ℝ (V s) w (fun i => ρ.mean (offset w u i)) < 0 := by
  have hd := ex.direction B.land.potential B.region.unsolved B.region.box B.land.small.1
    B.land.small.2.le B.inputs B.region.comm hs (B.safe hs hx stay) neutral
  exact hd.trans_lt (sub_neg.mpr (B.exit_low hs hx stay ex))

theorem strict_cap (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (i : I) (d : A s i)
    (he : ¬ G.Stays H (Function.update x i (pointMass d))) :
    G.ordinary s D.m x i d < w i + η := by
  have eq : G.output u x i = w i :=
    ((transition G x).congr_support (f := fun t => u t i) (g := fun _ => w i)
      (fun t ht => by rw [B.fixed t (stay t ht)])).trans ((transition G x).const _)
  have imp := G.no_improvement hx i d
  rw [eq] at imp
  let p := G.response x i d
  have hi : p.mean (fun t => u t i + η) ≤ w i + η := by
    rw [Law.add, p.const]
    unfold p
    rw [response_mean]
    exact add_le_add_left imp _
  have lt : p.mean (fun t => D.m t i) < p.mean (fun t => u t i + η) := by
    by_contra! hn
    have low (t) : 0 ≤ u t i + η - D.m t i := by
      linarith only [((B.inputs.box B.land.small.1.le t) i).1]
    have hz : p.mean (fun t => u t i + η - D.m t i) ≤ 0 := by
      rw [Law.sub]
      linarith
    apply he
    intro t ht
    by_contra hnt
    have pos : 0 < p.mass t * (u t i + η - D.m t i) :=
      mul_pos ht (by linarith only [B.inside t hnt i])
    exact pos.not_ge ((single_le_sum (f := fun v => p.mass v * (u v i + η - D.m v i))
      (fun v _ => mul_nonneg (p.pos v) (low v)) (mem_univ t)).trans hz)
  rw [ordinary, ← response_mean]
  exact lt.trans_le hi

end Block
end MathEconLib.GameTheory.Stochastic.Game
