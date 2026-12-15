/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.AsymptoticallyNonneg
public import MathEconLib.GameTheory.Stochastic.Nested.Bounds
public import MathEconLib.GameTheory.Stochastic.Guardian.Common

/-!
# Index Saddle Estimate

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

open MathEconLib.BrouwerDegree

/-! Local estimates for a saddle rectangle. A supported outside action costs
a positive amount of hazard per unit probability. Consequently an error
coefficient tending to zero times its probability is negligible relative
to the hazard. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Saddle
open Finset Filter Topology Discounted Occupation Index Nested Guardian Game.Top

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {D : G.Data} {C : Finset S}
variable {m : S → I → ℝ} {M : ∀ i, Finset (A s i)} {x z : Mix A s}
variable {α : I → ℝ} {η : ℝ} {T : Device I S}

/-- Estimates separating a critical rectangle from nearby exit profiles. -/
structure Wall (G : Game A) (C : Finset S) (s : S) (M : ∀ i, Finset (A s i)) : Prop where
  unique : ∀ i j, 1 < (M i).card → 1 < (M j).card → i = j
  stay : ∀ y : Joint A s, (∀ i, y i ∈ M i) → ∀ t, 0 < (G.move s y).mass t → t ∈ C
  exit : ∀ y : Joint A s, (∀ i, y i ∈ M i) → ∀ i d, d ∉ M i →
    ∃ t ∉ C, 0 < (G.move s (Function.update y i d)).mass t

namespace Wall
variable (W : Wall G C s M)
include W

theorem stays (hx : x ∈ rectangle M) : G.Stays C x := by
  intro t ht
  by_contra hn
  change 0 < (joint x).mean _ at ht
  exact ht.not_ge (((joint x).mono_support (g := fun _ => 0) fun y hy =>
    le_of_not_gt fun h => hn (W.stay y (fun i => hx _ _ (supported_coord hy i)) t h)).trans
      ((joint x).const _).le)

theorem internal (h : T.Sound m η α C) (hx : x ∈ rectangle M)
    (i : I) (d : A s i) (hd : d ∈ M i) : T.score G s x i d = 0 := by
  refine h.zero (W.stays hx) (W.stays ?_)
  intro j b hb
  by_cases hj : j = i
  · subst j
    by_cases he : b = d
    · exact he.symm ▸ hd
    simp [pointMass,he] at hb
  rw [Function.update_of_ne hj] at hb
  exact hx _ _ hb

/-- Exit probability following a unilateral action. -/
def risk (G : Game A) (C : Finset S) (x : Mix A s) (i : I) (d : A s i) :=
  (play i x d).mean fun y => (G.move s y).mean (outside C)

theorem exposed (hx : x ∈ rectangle M) {i : I} {d : A s i} (hd : d ∉ M i) :
    0 < risk G C x i d := by
  obtain ⟨y,hy⟩ := (joint x).some_mass
  obtain ⟨t,ht,ht'⟩ := W.exit y (fun j => hx _ _ (supported_coord hy j)) i d hd
  let z := Function.update y i d
  let v := Function.update x i (pointMass d)
  have hz : 0 < (joint v).mass z := by
    rw [joint_mass]
    refine prod_pos fun j _ => ?_
    by_cases hj : j = i
    · subst j; simp [v,z,pointMass]
    simp only [z,v,Function.update_of_ne hj]
    exact supported_coord hy j
  have he : 0 < (transition G v).mass t := reachable hz ht'
  have eq : risk G C x i d = hazard G C v := (transition_mean (G := G) v (outside C)).symm
  rw [eq]
  exact lt_of_not_ge fun hn => ht (hazard_closed hn t he)

omit W in
theorem risk_bound (G : Game A) (C : Finset S) (x : Mix A s) (i : I) (d : A s i) :
    (x i).mass d * risk G C x i d ≤ hazard G C x := by
  rw [hazard,transition_mean,disintegrate i]
  exact single_le_sum (f := fun b => (x i).mass b * risk G C x i b)
    (fun b _ => mul_nonneg ((x i).pos b) (Law.nonneg _ fun _ =>
      Law.nonneg _ fun _ => by unfold outside; split <;> norm_num)) (mem_univ d)

theorem confined (hx : x ∈ rectangle M) :
    ∀ᶠ y in 𝓝 x, hazard G C y = 0 → y ∈ rectangle M := by
  have he : ∀ᶠ y in 𝓝 x, ∀ i d, d ∉ M i → 0 < risk G C y i d := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun d => eventually_all.mpr fun hd => ?_
    exact (continuous_play_mean i
      (fun y => (G.move s y).mean (outside C)) d).continuousAt.eventually
      (lt_mem_nhds (W.exposed hx hd))
  filter_upwards [he] with y hy hz i d hp
  by_contra hn
  exact (mul_pos hp (hy i d hn)).not_ge ((risk_bound G C y i d).trans_eq hz)

theorem small {Y : Type} [TopologicalSpace Y] {y : Y} {v : Y → Mix A s}
    (hv : Continuous v) (hx : v y ∈ rectangle M) {i : I} {d : A s i} (hd : d ∉ M i)
    {f : Y → ℝ} (hf : Continuous f) (hy : 0 ≤ f y) :
    AsymptoticallyNonneg (𝓝 y) (fun z => hazard G C (v z)) (fun z => (v z i).mass d * f z) :=
  AsymptoticallyNonneg.of_mul (fun _ => Law.pos _ _) (fun _ => risk_bound _ _ _ _ _)
    ((continuous_play_mean i (fun a => (G.move s a).mean (outside C)) d).comp hv)
    (W.exposed hx hd) hf hy

/-- Assign each joint move outside the rectangle to one player who left it.
When a single opponent changes action at the reference profile, that opponent
gets the entire contribution. Protection therefore gives the sign of every
conditional contribution at the reference profile. -/
theorem compare_allowed (h : T.Sound m η α C) (hx : x ∈ rectangle M)
    (hz : Allowed G m (ceiling α η) s M z) (hs : s ∈ C)
    (k : I) (hk : 1 < (M k).card) (hw : T.w k ≠ 0) :
    AsymptoticallyNonneg (𝓝 x) (hazard G C) (fun y => (z k).mean (T.score G s y k)) := by
  classical
  let f := reference G m (ceiling α η) s k
  let P := fun y : Mix A s => Function.update (T.tilt G y k) k (z k)
  have cp : Continuous P :=
    ((Device.varies_const T).tilt G continuous_id k).update k continuous_const
  have px : P x = z := by
    have hc : Controls M k := fun j hj hj' => hj (W.unique j k hj' hk)
    obtain ⟨a,ha⟩ := (joint x).some_mass
    have hm (i) : a i ∈ M i := hx _ _ (supported_coord ha i)
    unfold P
    rw [h.untilted (W.stays hx),← hc.baseline_eq hm hx]
    simpa only [baseline,Function.update_idem] using hc.baseline_eq hm hz.1
  have pick (a : Joint A s) : ∃ i, a i ∈ M i → f a = 0 := by
    by_cases ha : ∀ i, a i ∈ M i
    · refine ⟨k,fun _ => sub_eq_zero.mpr ?_⟩
      exact ((G.move s a).congr_support (f := fun t => m t k)
        (fun t ht => h.tight k hw t (W.stay a ha t ht))).trans ((G.move s a).const _)
    push Not at ha
    obtain ⟨i,hi⟩ := ha
    exact ⟨i,fun h => (hi h).elim⟩
  choose tag ht using pick
  let part (i : I) (a : Joint A s) := if tag a = i then f a else 0
  have lower (i : I) : AsymptoticallyNonneg (𝓝 x) (hazard G C)
      (fun y => (joint (P y)).mean (part i)) := by
    simp only [disintegrate i]
    refine AsymptoticallyNonneg.sum (fun _ => hazard_nonneg _) univ
      (F := fun d y => (P y i).mass d * (play i (P y) d).mean (part i)) fun d _ => ?_
    by_cases hd : d ∈ M i
    · have zero (y) : (play i (P y) d).mean (part i) = 0 := by
        refine (Law.congr_support _ (g := fun _ => 0) ?_).trans (Law.const _ 0)
        intro a ha
        unfold part
        split
        · next he => exact ht a (by rw [he,(play_pos ha).1]; exact hd)
        rfl
      simp only [zero,mul_zero]
      exact AsymptoticallyNonneg.zero (fun _ => hazard_nonneg _)
    by_cases hi : i = k
    · subst i
      have he : (z k).mass d = 0 :=
        le_antisymm (le_of_not_gt fun hp => hd (hz.1 _ _ hp)) ((z k).pos _)
      simp only [P,Function.update_self,he,zero_mul]
      exact AsymptoticallyNonneg.zero (fun _ => hazard_nonneg _)
    simp only [P,Function.update_of_ne hi,Device.tilt,Law.mass,mul_assoc]
    refine W.small (v := id) continuous_id hx hd
      (((Device.varies_const T).density G continuous_id k i d).mul
        ((continuous_play_mean i (part i) d).comp cp)) ?_
    change 0 ≤ T.density G x k i d * (play i (P x) d).mean (part i)
    rw [px]
    refine mul_nonneg (div_pos (T.factor_pos G x k i d) (T.normal_pos G x k i)).le
      ((hz.2 k hk (h.tight k hw s hs) i hi d).trans_eq (Law.congr_support _ ?_))
    intro a ha
    by_cases he : tag a = i
    · simp [part,he,f]
    exact (ht a (hz.1 _ _ ((play_pos ha).2 _ he))).trans (ite_eq_right he).symm
  refine (AsymptoticallyNonneg.sum (fun _ => hazard_nonneg _) univ (fun i _ => lower i)).mono
    (Eventually.of_forall fun y => ?_)
  rw [Law.sum]
  simp only [part,sum_ite_eq,mem_univ,↓reduceIte]
  rw [disintegrate k]
  have hr : P y k = z k := Function.update_self _ _ _
  rw [hr]
  refine Law.mono _ fun d => ?_
  rw [play_congr k (z := T.tilt G y k) (fun j hj => Function.update_of_ne hj _ _)]
  unfold f reference
  rw [Law.sub,Law.const]
  exact h.dominates G y k d

end Wall
end MathEconLib.GameTheory.Stochastic.Game.Saddle
end
