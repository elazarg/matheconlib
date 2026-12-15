/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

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

section
variable {Y : Type} {p f g : Y → ℝ} {l : Filter Y}

/-- Asymptotic lower bound up to an arbitrarily small multiple of the scale. -/
def Lower (l : Filter Y) (p f : Y → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ y in l, -ε * p y ≤ f y

theorem Lower.zero (hp : ∀ y, 0 ≤ p y) : Lower l p (fun _ => 0) :=
  fun _ he => Eventually.of_forall fun y => mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr he.le) (hp y)

theorem Lower.add (hf : Lower l p f) (hg : Lower l p g) : Lower l p (fun y => f y + g y) := by
  intro ε he
  filter_upwards [hf _ (half_pos he),hg _ (half_pos he)] with y h₁ h₂
  linarith

theorem Lower.sum {J : Type} (hp : ∀ y, 0 ≤ p y) (Z : Finset J)
    {F : J → Y → ℝ} (h : ∀ j ∈ Z, Lower l p (F j)) :
    Lower l p (fun y => ∑ j ∈ Z, F j y) := by
  classical
  induction Z using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Lower.zero (l := l) hp)
  | @insert j Z hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun _ hn => h _ (Finset.mem_insert_of_mem hn))

theorem Lower.mono (hf : Lower l p f) (h : ∀ᶠ y in l, f y ≤ g y) : Lower l p g := by
  intro ε he
  exact ((hf _ he).and h).mono fun _ hh => hh.1.trans hh.2

theorem Lower.comp {X : Type} {u : X → Y} {k : Filter X} (hf : Lower l p f) (h : Tendsto u k l) :
    Lower k (fun x => p (u x)) (fun x => f (u x)) :=
  fun ε he => h.eventually (hf ε he)

theorem Lower.smul (hf : Lower l p f) {c : ℝ} (hc : 0 < c) : Lower l p (fun y => c * f y) := by
  intro ε he
  filter_upwards [hf _ (div_pos he hc)] with y hy
  exact le_trans (by field_simp; exact le_rfl) (mul_le_mul_of_nonneg_left hy hc.le)
end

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
    Lower (𝓝 y) (fun z => hazard G C (v z)) (fun z => (v z i).mass d * f z) := by
  intro ε he
  have hr : Continuous (fun z => risk G C (v z) i d) :=
    (continuous_play_mean i (fun a => (G.move s a).mean (outside C)) d).comp hv
  have hlt : -ε * risk G C (v y) i d < f y :=
    (mul_neg_of_neg_of_pos (neg_neg_of_pos he) (W.exposed hx hd)).trans_le hy
  filter_upwards [isOpen_lt (continuous_const.mul hr) hf |>.mem_nhds hlt] with z hz
  calc
    _ ≤ -ε * ((v z i).mass d * risk G C (v z) i d) :=
      mul_le_mul_of_nonpos_left (risk_bound _ _ _ _ _) (neg_nonpos.mpr he.le)
    _ = (v z i).mass d * (-ε * risk G C (v z) i d) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_lt hz) ((v z i).pos d)

end Wall
end MathEconLib.GameTheory.Stochastic.Game.Saddle
end

open MathEconLib.BrouwerDegree

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Saddle
open Finset Filter Topology Discounted Occupation Index Nested Guardian Game.Top

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {D : G.Data} {C : Finset S}
variable {m : S → I → ℝ} {M : ∀ i, Finset (A s i)} {x z : Mix A s}
variable {α : I → ℝ} {η : ℝ} {T : Device I S}

/-- Modified score rule for the local comparison. -/
def replace (T : Device I S) (G : Game A) (z : Mix A s) (k : I) (J : Finset I)
    (y : Mix A s) (i : I) := if i = k then z i else if i ∈ J then T.tilt G y k i else z i

theorem cont_replace (T : Device I S) (G : Game A) (z : Mix A s) (k : I) (J : Finset I) :
    Continuous (replace T G z k J) := by
  refine continuous_pi fun i => ?_
  unfold replace
  split
  · exact continuous_const
  split
  · exact (continuous_apply i).comp ((Device.varies_const T).tilt G continuous_id k)
  exact continuous_const

namespace Wall
variable (W : Wall G C s M)
include W

theorem comparison (h : T.Sound m η α C)
    (hx : x ∈ rectangle M) (hz : z ∈ rectangle M)
    {k : I} (hc : Controls M k) {f : Joint A s → ℝ}
    (hzero : (joint z).mean f = 0)
    (hprotect : ∀ i, i ≠ k → ∀ d, 0 ≤ (play i z d).mean f) (J : Finset I) :
    Lower (𝓝 x) (hazard G C) (fun y => (joint (replace T G z k J y)).mean f) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    have eq (y) : replace T G z k ∅ y = z := by funext i; simp [replace]
    simp only [eq,hzero]
    exact Lower.zero (fun _ => hazard_nonneg _)
  | @insert i J hi ih =>
    by_cases hki : i = k
    · subst i
      have eq (y) : replace T G z k (insert k J) y = replace T G z k J y := by
        funext j
        by_cases he : j = k <;> simp [replace,he]
      simpa only [eq] using ih
    let P := replace T G z k J
    have eqx : P x = z := by
      funext j
      by_cases hj : j = k
      · simp [P,replace,hj]
      have he : x j = z j := by
        apply mass_injective
        funext b
        have hg (d r) (hd : 0 < (x j).mass d) (hr : 0 < (z j).mass r) : d = r :=
          hc.single j hj (hx _ _ hd) (hz _ _ hr)
        obtain ⟨d,hd⟩ := (x j).some_mass
        obtain ⟨r,hr⟩ := (z j).some_mass
        have h₁ := ((x j).congr_support (f := fun c => if c = b then (1:ℝ) else 0)
          (g := fun _ => if r = b then 1 else 0) (fun c h => by rw [hg c r h hr])).trans
            ((x j).const _)
        have h₂ := ((z j).congr_support (f := fun c => if c = b then (1:ℝ) else 0)
          (g := fun _ => if d = b then 1 else 0) (fun c h => by rw [← hg d c hd h])).trans
            ((z j).const _)
        rw [hg d r hd hr] at h₂
        simpa [Law.mean] using h₁.trans h₂.symm
      simp [P,replace,hj,h.untilted (W.stays hx) k,he]
    let B (y : Mix A s) := (joint (P y)).mean f
    let V (d : A s i) (y : Mix A s) := (play i (P y) d).mean f
    let D (d : A s i) (y : Mix A s) := T.density G y k i d * (V d y - B y)
    have hc' := cont_replace T G z k J
    have hD (d) : Lower (𝓝 x) (hazard G C) (fun y : Mix A s => (y i).mass d * D d y) := by
      by_cases hd : d ∈ M i
      · have he (y) : V d y = B y := by
          unfold B
          rw [disintegrate i]
          symm
          refine ((P y i).congr_support (g := fun _ => V d y) ?_).trans (Law.const _ _)
          intro b hb
          have hp : P y i = z i := by simp [P,replace,hki,hi]
          rw [hp] at hb
          rw [hc.single i hki (hz _ _ hb) hd]
        simp only [D,he,sub_self,mul_zero]
        exact Lower.zero (fun _ => hazard_nonneg _)
      refine W.small (v := id) continuous_id hx hd ?_ ?_
      · exact ((Device.varies_const T).density G continuous_id k i d).mul
          (((continuous_play_mean i f d).comp hc').sub ((continuous_joint_mean f).comp hc'))
      have hh := div_pos (T.factor_pos G x k i d) (T.normal_pos G x k i)
      simp only [D,V,B,eqx,hzero,sub_zero]
      exact mul_nonneg hh.le (hprotect i hki d)
    have eq (y : Mix A s) :
        (joint (replace T G z k (insert i J) y)).mean f =
          B y + ∑ d, (y i).mass d * D d y := by
      let p := replace T G z k (insert i J) y
      have hp : p i = T.tilt G y k i := by simp [p,replace,hki]
      have hq (j) (hj : j ≠ i) : p j = P y j := by simp [p,P,replace,hj]
      have hh : ∑ d, (y i).mass d * D d y =
          (T.tilt G y k i).mean (fun d => V d y - B y) := by
        simp only [Law.mean,D,Device.tilt,Law.mass,mul_assoc]
      rw [hh,Law.sub,Law.const,add_sub_cancel,disintegrate i p,hp]
      exact Law.congr_support _ fun d _ => by rw [play_congr i hq]
    simp only [eq]
    exact ih.add (Lower.sum (fun _ => hazard_nonneg _) univ (F := fun d y =>
      (y i).mass d * D d y) (fun d _ => hD d))

theorem compare_allowed (h : T.Sound m η α C) (hx : x ∈ rectangle M)
    (hz : Allowed G m (ceiling α η) s M z) (hs : s ∈ C)
    (k : I) (hk : 1 < (M k).card) (hw : T.w k ≠ 0) :
    Lower (𝓝 x) (hazard G C) (fun y => (z k).mean (T.score G s y k)) := by
  let f := reference G m (ceiling α η) s k
  have hc : Controls M k := fun j hj hj' => hj (W.unique j k hj' hk)
  have he : (joint z).mean f = 0 := by
    refine ((joint z).congr_support (g := fun _ => 0) ?_).trans (Law.const _ _)
    intro a ha
    have stay := W.stay a (fun i => hz.1 _ _ (supported_coord ha i))
    have hh := ((G.move s a).congr_support (f := fun t => m t k)
      (g := fun _ => α k + η) (fun t ht => h.tight k hw t (stay t ht))).trans
        ((G.move s a).const _)
    exact sub_eq_zero.mpr hh
  have hh := W.comparison h hx hz.1 hc he (hz.2 k hk (h.tight k hw s hs)) Finset.univ
  refine hh.mono (Eventually.of_forall fun y => ?_)
  rw [disintegrate k]
  have hr : replace T G z k univ y k = z k := by simp [replace]
  rw [hr]
  refine Law.mono _ fun d => ?_
  rw [play_congr k (z := T.tilt G y k) (fun j hj => by simp [replace,hj])]
  unfold f reference
  rw [Law.sub,Law.const]
  exact h.dominates G y k d

end Wall
end MathEconLib.GameTheory.Stochastic.Game.Saddle
end
