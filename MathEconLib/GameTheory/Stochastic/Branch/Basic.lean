/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.Morse.Minima
public import MathEconLib.GameTheory.Stochastic.SafeActions

/-!
# Branch

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Block

section
open Filter Set Topology Morse

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s t : S} {C H : Finset S} {η c b : ℝ} {D : G.Data}
    {w e : I → ℝ} {V : S → (I → ℝ) → ℝ} {u : S → I → ℝ}
variable (B : Block D η c V H C b w u)
include B

theorem agree (hs : s ∈ C) (ht : t ∈ C) : V s =ᶠ[𝓝 w] V t :=
  B.land.potential.common B.region.unsolved B.region.box B.land.small.1
    B.land.small.2.le B.region.comm hs ht

theorem bounds (hs : s ∈ C) : w ∈ Icc (D.lo η s) (G.high s) := by
  rw [← Data.box_eq]
  exact B.region.box s hs

theorem free_iff (hs : s ∈ C) (ht : t ∈ C) (j : I) :
    j ∈ free (D.lo η s) (G.high s) w ↔ j ∈ free (D.lo η t) (G.high t) w := by
  rw [mem_free, mem_free]
  exact ⟨fun h => ⟨lt_of_le_of_ne ((B.bounds ht).1 j) (fun he =>
    h.1.ne (B.shared_floor ht j he.symm s hs).symm),h.2⟩,
    fun h => ⟨lt_of_le_of_ne ((B.bounds hs).1 j) (fun he =>
    h.1.ne (B.shared_floor hs j he.symm t ht).symm),h.2⟩⟩

theorem down_of_down (hs : s ∈ C) (ht : t ∈ C) (h : Down D η V s w e) :
    Down D η V t w e := by
  refine ⟨B.stat t (B.sub ht),
    fun j hj => h.tangent j (fun h' => hj ((B.free_iff hs ht j).mp h')), ?_⟩
  rw [Bend, ← (B.agree hs ht).fderiv.fderiv_eq]
  exact h.negative

theorem down_of_incoming (hs : s ∈ C) {X : Set (I → ℝ)}
    (hx : X ∈ parts (below (V s) (D.lo η s) (G.high s) b)) (hw : w ∈ closure X) :
    ∃ e, Down D η V s w e := by
  have h := B.stat s (B.sub hs)
  rcases B.land.generic.birth_or_negative (B.land.potential.smooth s) (B.bounds hs) h with
    hm | ⟨e,he,hn⟩
  · obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hw _ hm
    have hb := part_subset hx hz'
    have lt : V s z < V s w := (show V s z < b from hb.2).trans_eq (B.level s (B.sub hs)).symm
    exact (lt.not_gt (hz hb.1 (fun eq => lt.ne (congrArg (V s) eq)))).elim
  exact ⟨e,h,he,hn⟩

theorem branches (hs : s ∈ C) (h : Down D η V s w e) :
    ∃ X Y : S → Set (I → ℝ), ∀ t ∈ C, Poles (V t) (D.lo η t) (G.high t) b w e (X t) (Y t) := by
  have step (t : S) (ht : t ∈ C) :
      ∃ X Y, Poles (V t) (D.lo η t) (G.high t) b w e X Y := by
    have d := B.down_of_down hs ht h
    obtain ⟨X,Y,hx,hy,hx',hy',hr,hd,hz⟩ :=
      negative_branches (B.land.potential.smooth t) (B.bounds ht)
        d.tangent.feasible d.tangent.neg.feasible d.stat d.negative
    rw [← B.level t (B.sub ht)]
    exact ⟨X,Y,hx,hy,hx',hy',hr,hd,hz⟩
  choose! X Y hp using step
  exact ⟨X,Y,hp⟩

variable {X Y : S → Set (I → ℝ)}
    (p : ∀ t ∈ C, Poles (V t) (D.lo η t) (G.high t) b w e (X t) (Y t))

theorem box_local (hs : s ∈ C) (ht : t ∈ C) :
    ∀ᶠ z in 𝓝 w, z ∈ Icc (D.lo η s) (G.high s) → z ∈ Icc (D.lo η t) (G.high t) := by
  have hh (i : I) : ∀ᶠ z in 𝓝 w, D.lo η s i ≤ z i → D.lo η t i ≤ z i := by
    rcases ((B.bounds ht).1 i).eq_or_lt with he | h
    · have he' := B.shared_floor ht i he.symm s hs
      rw [← he',he]
      exact Eventually.of_forall (fun _ h => h)
    filter_upwards [((continuous_apply i).tendsto w).eventually (eventually_gt_nhds h)]
      with z hz _
    exact hz.le
  filter_upwards [eventually_all.mpr hh] with z hz ha
  exact ⟨fun i => hz i (ha.1 i),ha.2⟩

include p

theorem poles_local (hs : s ∈ C) (ht : t ∈ C) (h₁ : X s ≠ Y s) (h₂ : X t ≠ Y t) :
    ∀ᶠ z in 𝓝 w, (z ∈ X s ↔ z ∈ X t) ∧ (z ∈ Y s ↔ z ∈ Y t) := by
  have he := B.agree hs ht
  filter_upwards [(p s hs).signs h₁, (p t ht).signs h₂,
    B.box_local hs ht, B.box_local ht hs, he,
      (show fderiv ℝ (V s) =ᶠ[𝓝 w] fderiv ℝ (V t) from he.fderiv)]
    with z hz hz' h h' hv hd
  have hb : z ∈ below (V s) (D.lo η s) (G.high s) b ↔
      z ∈ below (V t) (D.lo η t) (G.high t) b :=
    and_congr ⟨h,h'⟩ (by simp only [Set.mem_ofPred, hv])
  simp only [hz.1,hz.2,hz'.1,hz'.2,hb,hd, and_self]

omit p in
private theorem perturb_label {l : I → ℝ} {M : Set (I → ℝ)} (t : S)
    (hm : M ∈ parts (below (V t) (D.lo η t) (G.high t) b)) (hl : l ∈ M) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      (fun i => (1-δ)*l i + δ*G.B) ∈ M ∧
        ∀ i, D.lo η t i < (1-δ)*l i + δ*G.B ∧ (1-δ)*l i + δ*G.B < G.high t i := by
  let f (δ : ℝ) (i : I) := (1-δ)*l i + δ*G.B
  have hf : Tendsto f (𝓝[>] 0) (𝓝 l) := by
    have hc : Continuous f := continuous_pi fun i => by unfold f; fun_prop
    simpa [f] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have ha := eventually_nhdsWithin_iff.mp
    (show ∀ᶠ z in 𝓝[Icc (D.lo η t) (G.high t)] l, z ∈ M from
      part_nhds (B.land.potential.smooth t).continuous hm hl)
  have hb := (part_subset hm hl).1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one),
    hf.eventually ha] with δ hd hd' hx
  have hp : 0 < δ := hd
  have hq : 0 < 1-δ := sub_pos.mpr hd'
  have hu (i : I) : D.lo η t i < f δ i ∧ f δ i < G.high t i := by
    have h₁ : D.lo η t i < G.B := by
      unfold Data.lo
      linarith only [B.land.small.1, (abs_le.mp (D.bound t i)).2]
    have h₂ : G.B < G.high t i := by unfold high; linarith
    unfold f
    constructor
    · linarith only [mul_le_mul_of_nonneg_left (hb.1 i) hq.le, mul_lt_mul_of_pos_left h₁ hp]
    · linarith only [mul_le_mul_of_nonneg_left (hb.2 i) hq.le, mul_lt_mul_of_pos_left h₂ hp]
  exact ⟨hx ⟨fun i => (hu i).1.le,fun i => (hu i).2.le⟩,hu⟩

/-- A common interior perturbation preserves every controller's strict
ordering and the exact coordinates where the two poles agree. -/
theorem representatives {U : Set (I → ℝ)} (hU : U ∈ 𝓝 w) :
    ∃ x ∈ U, ∃ y ∈ U, (∀ t ∈ C, x ∈ X t ∧ y ∈ Y t ∧ ∀ i,
      (D.lo η t i < x i ∧ x i < G.high t i) ∧ (D.lo η t i < y i ∧ y i < G.high t i)) ∧
      ∀ k, (x k < y k ↔ e k < 0) ∧ (y k < x k ↔ 0 < e k) := by
  have hc : Tendsto (fun r : ℝ => r • e) (𝓝[>] 0) (𝓝 0) := by
    have hc' : Continuous (fun r : ℝ => r • e) := by fun_prop
    simpa using (hc'.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨W,hW,ho,hw⟩ := mem_nhds_iff.mp hU
  have h₁ : ∀ᶠ r : ℝ in 𝓝[>] 0, w + r • e ∈ W := by
    simpa using (hc.const_add w).eventually (ho.eventually_mem (show w + 0 ∈ W by simpa))
  have h₂ : ∀ᶠ r : ℝ in 𝓝[>] 0, w - r • e ∈ W := by
    simpa using (hc.const_sub w).eventually (ho.eventually_mem (show w - 0 ∈ W by simpa))
  have h₃ : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ∈ C, w + r • e ∈ X t ∧ w - r • e ∈ Y t :=
    eventually_all.mpr fun t => eventually_all.mpr fun ht => (p t ht).rays
  obtain ⟨r, hr, hx, hy, hxy⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from
    self_mem_nhdsWithin).and (h₁.and (h₂.and h₃))).exists
  let f (l : I → ℝ) (δ : ℝ) (i : I) := (1-δ)*l i + δ*G.B
  have near (l : I → ℝ) (hl : l ∈ W) : ∀ᶠ δ in 𝓝[>] 0, f l δ ∈ W := by
    have h : Continuous (f l) := continuous_pi fun i => by unfold f; fun_prop
    have h' : f l 0 = l := by simp [f]
    exact ((h.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (ho.eventually_mem (h'.symm ▸ hl))
  let x := f (w + r • e)
  let y := f (w - r • e)
  have pert : ∀ᶠ δ in 𝓝[>] 0, ∀ t ∈ C, x δ ∈ X t ∧ y δ ∈ Y t ∧ ∀ i,
      (D.lo η t i < x δ i ∧ x δ i < G.high t i) ∧
      (D.lo η t i < y δ i ∧ y δ i < G.high t i) := by
    refine eventually_all.mpr fun t => eventually_all.mpr fun ht => ?_
    filter_upwards [B.perturb_label t (p t ht).plus (hxy t ht).1,
      B.perturb_label t (p t ht).minus (hxy t ht).2] with δ h₄ h₅
    exact ⟨h₄.1,h₅.1,fun i => ⟨h₄.2 i,h₅.2 i⟩⟩
  obtain ⟨δ,hδ,ha,hb,hc'⟩ :=
    ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 from mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds zero_lt_one)).and ((near _ hx).and ((near _ hy).and pert))).exists
  refine ⟨x δ,hW ha,y δ,hW hb,hc',fun k => ?_⟩
  have hpos := mul_pos (mul_pos (show (0 : ℝ) < 2 by norm_num) (sub_pos.mpr hδ)) hr
  have he : x δ k - y δ k = 2 * (1-δ) * r * e k := by
    simp only [x,y,f,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring
  constructor
  · rw [← mul_lt_mul_iff_right₀ hpos (b := e k), mul_zero]
    constructor <;> intro hh <;> linarith only [he,hh]
  · rw [← mul_lt_mul_iff_right₀ hpos (b := 0), mul_zero]
    constructor <;> intro hh <;> linarith only [he,hh]
end

/-! A controller mixing two top actions must separate the strict
sublevel at each deterministic target. The assigned continuation depends
on the public action, allowing both actions to have the same target. -/
section
open Finset Filter Topology Discounted Occupation Index

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s t : S} {C H : Finset S} {η c b : ℝ} {D : G.Data}
    {w e z : I → ℝ} {V : S → (I → ℝ) → ℝ} {u : S → I → ℝ}
    {M : ∀ i, Finset (A s i)} {a : Joint A s} {k : I} {d : A s k}
variable (B : Block D η c V H C b w u)
include B

private theorem gradient_gap (hs : s ∈ C) (ht : t ∈ C)
    (hz : z ∈ Morse.below (V t) (D.lo η t) (G.high t) b) :
    ∀ᶠ n : ℕ in atTop, let q := 1/((n:ℝ)+1)
      (∀ i, w i - η < (w + q • (z-w)) i) ∧
      b + q * (V t z - b) < V s (w + q • (z-w)) := by
  let f (r : ℝ) := w + r • (z-w)
  have hc : Continuous f := by unfold f; fun_prop
  have he : f 0 = w := by simp [f]
  have hf : Morse.Feasible (D.lo η s) (G.high s) w (z-w) := by
    intro i
    exact ⟨fun h => sub_nonneg.mpr (le_trans (B.shared_floor hs i h t ht).le (hz.1.1 i)),
      fun h => sub_nonpos.mpr (le_trans (hz.1.2 i) h.ge)⟩
  have h₀ : V t z - b < fderiv ℝ (V s) w (z-w) :=
    (sub_neg.mpr hz.2).trans_le (B.stat s (B.sub hs) _ hf)
  have hg := B.land.potential.smooth s
  have hd : Continuous (fun r => fderiv ℝ (V s) (f r) (z-w)) :=
    ((Morse.gradient_smooth hg).continuous.comp hc).clm_apply continuous_const
  have hm : ∀ᶠ r in 𝓝 (0 : ℝ), V t z - b < fderiv ℝ (V s) (f r) (z-w) :=
    (hd.tendsto 0).eventually (eventually_gt_nhds (by simpa only [he]))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hm
  have hy : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i, w i - η < f r i := by
    refine eventually_all.mpr fun i => ?_
    have h : w i - η < f 0 i := by rw [he]; exact sub_lt_self _ B.land.small.1
    exact (((continuous_apply i).comp hc).tendsto 0).eventually (eventually_gt_nhds h)
  have hq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hq.eventually (eventually_lt_nhds hε),hq.eventually hy] with n hn hn'
  refine ⟨hn',?_⟩
  have hp : 0 < 1 / ((n:ℝ)+1) := by positivity
  obtain ⟨r, hr, hmean⟩ := Morse.line_mean (hg.differentiable (by simp)) w (z-w) hp
  have hb : r ∈ Metric.ball (0 : ℝ) ε := by
    simpa [Metric.mem_ball, abs_of_pos hr.1] using hr.2.trans hn
  have hgrad : V t z - b < fderiv ℝ (V s) (w + r • (z-w)) (z-w) := hball hb
  rw [hmean,B.level s (B.sub hs),lt_div_iff₀ hp] at hgrad
  linarith only [hgrad]

omit B [Fintype S] in
private theorem pair_mean (a : Joint A s) (k : I) (d : A s k) (n : ℕ)
    (f : Joint A s → ℝ) :
    (joint (tremble (fun j => pointMass (Function.update a k d j)) a {k} n)).mean f =
      f (Function.update a k d) + 1/((n:ℝ)+1) * (f a - f (Function.update a k d)) := by
  let x (v : Joint A s) := fun j => pointMass (v j)
  have hj (v : Joint A s) : (joint (A := A) (s := s) (x v)).mean f = f v := by
    have hu : (joint (A := A) (s := s) (x v)).mass v = 1 := by simp [x,pointMass,joint_mass]
    rw [law_one hu,pointMass_mean]
  have he (y : Mix A s) : tremble y a ∅ n = y := by funext j; simp [tremble]
  have hf : force (x (Function.update a k d)) a {k} = x a := by
    funext j
    by_cases h : j = k
    · subst j
      simp [force,x]
    simp [force,x,h]
  have hm := tremble_split (x (Function.update a k d)) a ∅ n k (notMem_empty _) f
  rw [he,he,hf,hj,hj] at hm
  refine hm.trans ?_
  field_simp
  ring

theorem excludes (hs : s ∈ C)
    (hM : ∀ x ∈ rectangle M, G.Stays C x ∧ x ∈ eqSet (G.ordinary s u))
    (ha : ∀ i, a i ∈ M i) (hd : d ∈ M k) (hne : d ≠ a k)
    (ht : t ∈ C) (htarget : (G.move s a).mass t = 1) :
    ∀ z ∈ Morse.below (V t) (D.lo η t) (G.high t) b, z k ≠ w k := by
  classical
  intro z hz hzk
  obtain ⟨n,hnear,hgap⟩ := (B.gradient_gap hs ht hz).exists
  let q := 1/((n:ℝ)+1)
  let a' := Function.update a k d
  let y : Mix A s := fun j => pointMass (a' j)
  let x := tremble y a {k} n
  let W := fun (v : Joint A s) (r : S) => if v = a ∧ r = t then z else u r
  let Y := w + q • (z-w)
  have he : a' ≠ a := by
    intro eq
    exact hne ((Function.update_self k d a).symm.trans (congrFun eq k))
  have hy : y ∈ rectangle M := by
    intro i d' hp
    have e : d' = a' i := by
      by_contra hn
      simp [y,pointMass,hn] at hp
    rw [e]
    by_cases h : i = k
    · subst i
      simpa [a'] using hd
    simpa [a',h] using ha i
  have hx : x ∈ rectangle M := by
    intro i d' hp
    rcases tremble_support y a {k} n i d' hp with h | ⟨_,rfl⟩
    · exact hy i d' h
    exact ha i
  have hc (r : S) (hr : 0 < (G.move s a').mass r) : r ∈ H :=
    B.sub ((hM y hy).1 r (reachable (x := y)
      (by simp [y,pointMass,joint_mass]) hr))
  have hu (f : S → (I → ℝ) → ℝ) {v : ℝ} (hf : ∀ r ∈ H, f r w = v) :
      G.forecast x (fun p r => f r (W p r)) = v + q * (f t z - v) := by
    have hv : (G.move s a').mean (fun r => f r (W a' r)) = v := by
      refine (Law.congr_support _ ?_).trans (Law.const _ _)
      intro r hr
      simp only [W,he,false_and,↓reduceIte,B.fixed r (hc r hr),hf r (hc r hr)]
    rw [forecast,pair_mean,law_one htarget,pointMass_mean,hv]
    simp [W,q]
  have hstay := (hM x hx).1.mono B.sub
  have htie := (hM x hx).2
  have hzbox : z ∈ D.box η t := by rw [Data.box_eq]; exact hz.1
  have feasible : G.Feasible D.m η x W Y := by
    constructor
    · intro v _ r
      unfold W
      split
      · next h =>
          rw [h.2]
          exact ⟨fun h => (B.unsolved t (B.sub ht) h).elim, fun _ i =>
            ⟨by linarith only [(hzbox i).1,B.land.small.1],
              by linarith only [D.box_abs B.land.small.2.le hzbox i]⟩⟩
      exact B.inputs.label B.land.small.1.le B.land.small.2.le r
    · intro i d' hp
      by_cases hi : i = k
      · subst i
        have hW (v : Joint A s) (r : S) : W v r k = u r k := by
          unfold W
          split
          · next h => rw [h.2,hzk,B.fixed t (B.sub ht)]
          rfl
        simp only [hW,Y,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,hzk,sub_self,smul_zero,add_zero]
        exact hstay.on_path B.fixed k d' hp
      have hd' : d' = a' i := by
        by_contra hn
        simp [x,tremble,hi,y,pointMass,hn] at hp
      have hm : play i x d' = joint x := by
        have hi' : pointMass d' = x i := by simp [x,tremble,hi,y,hd']
        rw [play,hi',Function.update_eq_self]
      rw [hm]
      exact hu (fun _ z => z i) (fun _ _ => rfl)
    intro i d' _
    exact ((B.toPending.top_safe htie hstay).2 i d').trans (by
      change w i + η ≤ (w + q • (z-w)) i + 6*η
      linarith only [hnear i,B.land.small.1])
  have drop := B.land.potential.drop _ _ _ _ feasible
  have pp : 0 ≤ G.forecast x (fun v r => G.killed r + sq (W v r - Y)) :=
    Law.nonneg _ fun v => Law.nonneg _ fun r =>
      add_nonneg (by unfold killed; split <;> norm_num) (sq_pos _)
  have hv := hu (G.live V) (v := b) (fun r hr => by
    simp [live,B.unsolved r hr,B.level r hr])
  rw [show G.live V t z = V t z by simp [live,B.unsolved t (B.sub ht)]] at hv
  exact hgap.not_ge ((le_add_of_nonneg_right
    (mul_nonneg B.land.potential.positive.le pp)).trans (drop.trans_eq hv))
end

end MathEconLib.GameTheory.Stochastic.Game.Block
end

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game

/-! Communication at the coordinate minima forces agreement near
the whole member component. When all active floors are shared, the
upper continuation is common up to the next activation. -/
section
open Filter Set Topology Discounted Morse

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s t : S} {C : Finset S} {η c b : ℝ} {D : G.Data}
    {x α : I → ℝ} {V : S → (I → ℝ) → ℝ} {L : Set (I → ℝ)}

theorem Communicates.raise {m : S → I → ℝ} {r r' : ℝ}
    (h : G.Communicates m α r C) (hα : ∀ i, α i + r ≤ x i + r') :
    G.Communicates m x r' C := by
  intro s hs t ht
  have he : Relation.ReflTransGen (G.Edge m α r C) s t := h s hs t ht
  refine Relation.ReflTransGen.mono ?_ s t he
  rintro a v ⟨ha,y,hy,hv⟩
  exact ⟨ha,y,⟨hy.1,fun i d => (hy.2 i d).trans (hα i)⟩,hv⟩

namespace Region
variable (R : Region D η c V C α)
include R

theorem at_label (hl : α ≤ x) (hu : x ≤ G.high s) : Region D η c V C x := by
  refine ⟨R.land,R.unsolved,fun t ht => ?_,
    R.comm.raise (fun i => add_le_add_left (hl i) _)⟩
  rw [Data.box_eq]
  exact ⟨fun i => ((R.box t ht i).1).trans (hl i),hu⟩

theorem common_above (hs : s ∈ C) (ht : t ∈ C) (hl : α ≤ x) (hu : x ≤ G.high s) :
    V s =ᶠ[𝓝 x] V t := by
  have hx := R.at_label hl hu
  exact R.land.potential.common R.unsolved hx.box R.land.small.1
    R.land.small.2.le hx.comm hs ht

theorem agree_on_closure (hs : s ∈ C) (ht : t ∈ C) (hm : Minima L α)
    (hb : L ⊆ D.box η s) (hx : x ∈ closure L) : V s =ᶠ[𝓝 x] V t := by
  rw [Data.box_eq] at hb
  exact R.common_above hs ht (hm.lower x hx) (closure_minimal hb isClosed_Icc hx).2

theorem shared_near (hs : s ∈ C) (ht : t ∈ C) (hl : α ≤ x) (hu : x ≤ G.high s)
    (hf : ∀ i, α i = D.lo η t i → α i = D.lo η s i) :
    ∀ᶠ y in 𝓝 x, V s y = V t y ∧
      (y ∈ Icc (D.lo η s) (G.high s) → y ∈ Icc (D.lo η t) (G.high t)) := by
  have he (i : I) : ∀ᶠ y in 𝓝 x, D.lo η s i ≤ y i → D.lo η t i ≤ y i := by
    rcases (show D.lo η t i ≤ α i from (R.box t ht i).1).eq_or_lt with h | h
    · rw [← hf i h.symm,h]
      exact Eventually.of_forall (fun _ hz => hz)
    filter_upwards [((continuous_apply i).tendsto x).eventually
      (eventually_gt_nhds (h.trans_le (hl i)))] with y hy _
    exact hy.le
  filter_upwards [R.common_above hs ht hl hu,eventually_all.mpr he] with y hy hy'
  exact ⟨hy,fun hz => ⟨fun i => hy' i (hz.1 i),hz.2⟩⟩

theorem upper_inclusion (hs : s ∈ C) (ht : t ∈ C)
    (hl : L ∈ parts (through (V s) (D.lo η s) (G.high s) b)) (hm : Minima L α)
    (hf : ∀ i, α i = D.lo η t i → α i = D.lo η s i) :
    ∀ᶠ r in 𝓝 b, ∀ X ∈ parts (below (V s) (D.lo η s) (G.high s) r),
      (L ∩ X).Nonempty → X ⊆ below (V t) (D.lo η t) (G.high t) r := by
  let U := {y | V s y = V t y ∧
    (y ∈ Icc (D.lo η s) (G.high s) → y ∈ Icc (D.lo η t) (G.high t))}
  have hu : L ⊆ interior U := by
    intro z hz
    exact mem_interior_iff_mem_nhds.mpr
      (R.shared_near hs ht (hm.lower z (subset_closure hz)) (part_subset hl hz).1.2 hf)
  have hc := R.land.potential.smooth
  have hfin := R.land.generic.finite_through hc s b
  filter_upwards [upper_part_subset (hc s).continuous hl hfin isOpen_interior hu]
    with r hr X hX hL z hz
  have hz' : z ∈ U := interior_subset (hr X hX hL (subset_closure hz))
  have ha := part_subset hX hz
  exact ⟨hz'.2 ha.1, hz'.1.symm.trans_lt ha.2⟩

theorem upper_common
    (hl : ∀ s ∈ C, L ∈ parts (through (V s) (D.lo η s) (G.high s) b))
    (hm : Minima L α)
    (hf : ∀ s ∈ C, ∀ i, α i = D.lo η s i → ∀ t ∈ C, α i = D.lo η t i) :
    ∀ᶠ r in 𝓝[>] b, ∀ s ∈ C, ∀ t ∈ C,
      ∀ X ∈ parts (below (V s) (D.lo η s) (G.high s) r),
      ∀ Y ∈ parts (below (V t) (D.lo η t) (G.high t) r),
      (L ∩ X).Nonempty → (L ∩ Y).Nonempty → X = Y := by
  refine eventually_all.mpr fun s => eventually_all.mpr fun hs =>
    eventually_all.mpr fun t => eventually_all.mpr fun ht => ?_
  have h₁ := R.upper_inclusion hs ht (hl s hs) hm (fun i h => hf t ht i h s hs)
  have h₂ := R.upper_inclusion ht hs (hl t ht) hm (fun i h => hf s hs i h t ht)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds h₁,
    mem_nhdsWithin_of_mem_nhds h₂] with r hr hr₁ hr₂ X hX Y hY hx hy
  obtain ⟨z,hz,hz'⟩ := hx
  obtain ⟨w,hw,hw'⟩ := hy
  have hzY := part_grow (through_below hr) (hl t ht) hY hw hw' hz
  refine Set.Subset.antisymm ?_ ?_
  · rw [part_eq hY hzY]
    exact (part_preconnected hX).subset_connectedComponentIn hz'
      (hr₁ X hX ⟨z,hz,hz'⟩)
  rw [part_eq hX hz']
  exact (part_preconnected hY).subset_connectedComponentIn hzY
    (hr₂ Y hY ⟨z,hz,hzY⟩)

end Region

theorem Data.mem_interior_box :
    x ∈ interior (D.box η s) ↔ ∀ i, D.lo η s i < x i ∧ x i < G.high s i := by
  rw [Data.box_eq,← pi_univ_Icc,interior_pi_set (finite_univ : (Set.univ : Set I).Finite)]
  simp only [Set.mem_pi,interior_Icc,mem_univ,forall_const,mem_Ioo]

namespace Landscape
variable (P : Landscape D η c V)
include P

theorem interior_label {U : Set (I → ℝ)}
    (hl : L ∈ parts (below (V s) (D.lo η s) (G.high s) b))
    (hx : x ∈ closure L) (hu : U ∈ 𝓝 x) :
    ∃ z ∈ L, z ∈ U ∧ z ∈ interior (D.box η s) := by
  obtain ⟨z,hz,hz',hz''⟩ := part_interior (P.potential.smooth s).continuous
    (D.nondegenerate P.small.1.le s) hl hx hu
  exact ⟨z,hz,hz',Data.mem_interior_box.mpr hz''⟩

theorem approx_label (hl : L ∈ parts (below (V s) (D.lo η s) (G.high s) b))
    (hm : Minima L α) {k : I} {r : ℝ} (hr : α k < r) :
    ∃ z ∈ L, z k < r ∧ z ∈ interior (D.box η s) := by
  obtain ⟨z,hz,hz',hz''⟩ := hm.approx (P.potential.smooth s).continuous
    (D.nondegenerate P.small.1.le s) hl hr
  exact ⟨z,hz,hz',Data.mem_interior_box.mpr hz''⟩

theorem decrease_label (hl : L ∈ parts (below (V s) (D.lo η s) (G.high s) b))
    (hx : x ∈ L) {k : I} (hk : D.lo η s k < x k) :
    ∃ z ∈ L, z k < x k ∧ z ∈ interior (D.box η s) := by
  obtain ⟨z,hz,hz',hz''⟩ := part_interior_decrease (P.potential.smooth s).continuous
    (D.nondegenerate P.small.1.le s) hl hx hk
  exact ⟨z,hz,hz',Data.mem_interior_box.mpr hz''⟩

/-- All previously active floors remain attained, and no new one
appears in an immediate continuation above the closed level. -/
theorem upper_floors
    (hl : L ∈ parts (through (V s) (D.lo η s) (G.high s) b)) (hm : Minima L α) :
    ∀ᶠ r in 𝓝[>] b, ∀ X ∈ parts (below (V s) (D.lo η s) (G.high s) r),
      (L ∩ X).Nonempty → ∀ β, Minima X β →
        ∀ i, β i = D.lo η s i ↔ α i = D.lo η s i := by
  have hb := hm.bounds ((part_subset hl).trans inter_subset_left)
  have hc := P.potential.smooth
  have hf := P.generic.finite_through hc s b
  let U := {z : I → ℝ | ∀ i, D.lo η s i < α i → D.lo η s i < z i}
  have hu : L ⊆ interior U := by
    intro z hz
    refine mem_interior_iff_mem_nhds.mpr ?_
    change ∀ᶠ y in 𝓝 z, ∀ i, D.lo η s i < α i → D.lo η s i < y i
    refine eventually_all.mpr fun i => eventually_all.mpr fun h => ?_
    exact ((continuous_apply i).tendsto z).eventually
      (eventually_gt_nhds (h.trans_le (hm.lower z (subset_closure hz) i)))
  have hp := upper_part_subset (hc s).continuous hl hf isOpen_interior hu
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hp]
    with r hr h X hX hL β hβ i
  constructor
  · intro he
    by_contra hn
    obtain ⟨z,hz,hz'⟩ := hβ.attain i
    have hu' : z ∈ U := interior_subset (h X hX hL hz)
    exact (hu' i (lt_of_le_of_ne (hb.1 i) (Ne.symm hn))).ne (hz'.trans he).symm
  intro hi
  obtain ⟨z,hz,hz'⟩ := hL
  have hsub := part_grow (through_below hr) hl hX hz hz'
  exact le_antisymm ((hβ.le hm hsub i).trans_eq hi)
    ((hβ.bounds ((part_subset hX).trans inter_subset_left)).1 i)

end Landscape
end

/-! Upper continuation after pruning the member set. -/
section
open Filter Set Topology Discounted Morse

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s t : S} {C : Finset S} {η c b : ℝ} {D : G.Data}
    {x α : I → ℝ} {V : S → (I → ℝ) → ℝ} {L : Set (I → ℝ)}

theorem Region.upper_shared {B : Finset S} (R : Region D η c V C α) (hB : B ⊆ C)
    (hl : ∀ s ∈ B, L ∈ parts (through (V s) (D.lo η s) (G.high s) b))
    (hm : Minima L α)
    (hf : ∀ s ∈ B, ∀ i, α i = D.lo η s i → ∀ t ∈ B, α i = D.lo η t i) :
    ∀ᶠ r in 𝓝[>] b, ∀ s ∈ B, ∀ t ∈ B,
      ∀ X ∈ parts (below (V s) (D.lo η s) (G.high s) r),
      ∀ Y ∈ parts (below (V t) (D.lo η t) (G.high t) r),
      (L ∩ X).Nonempty → (L ∩ Y).Nonempty → X = Y := by
  refine eventually_all.mpr fun s => eventually_all.mpr fun hs =>
    eventually_all.mpr fun t => eventually_all.mpr fun ht => ?_
  have h₁ := R.upper_inclusion (hB hs) (hB ht) (hl s hs) hm (fun i h => hf t ht i h s hs)
  have h₂ := R.upper_inclusion (hB ht) (hB hs) (hl t ht) hm (fun i h => hf s hs i h t ht)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds h₁,
    mem_nhdsWithin_of_mem_nhds h₂] with r hr hr₁ hr₂ X hX Y hY hx hy
  obtain ⟨z,hz,hz'⟩ := hx
  obtain ⟨w,hw,hw'⟩ := hy
  have hzY := part_grow (through_below hr) (hl t ht) hY hw hw' hz
  refine Set.Subset.antisymm ?_ ?_
  · rw [part_eq hY hzY]
    exact (part_preconnected hX).subset_connectedComponentIn hz'
      (hr₁ X hX ⟨z,hz,hz'⟩)
  rw [part_eq hX hz']
  exact (part_preconnected hY).subset_connectedComponentIn hzY
    (hr₂ Y hY ⟨z,hz,hzY⟩)

theorem Landscape.upper_near (P : Landscape D η c V)
    (hl : L ∈ parts (through (V s) (D.lo η s) (G.high s) b)) (hm : Minima L α)
    {Q : Set (I → ℝ)} (hQ : Q ∈ 𝓝 α) :
    ∀ᶠ r in 𝓝[>] b, ∀ X ∈ parts (below (V s) (D.lo η s) (G.high s) r),
      (L ∩ X).Nonempty → ∀ β, Minima X β → β ∈ Q := by
  obtain ⟨z,hz⟩ := part_nonempty hl
  let U r := connectedComponentIn (below (V s) (D.lo η s) (G.high s) r) z
  have he (r : ℝ) (hr : b < r) :
      U r ∈ parts (below (V s) (D.lo η s) (G.high s) r) ∧ (L ∩ U r).Nonempty := by
    have hz' := through_below hr (part_subset hl hz)
    exact ⟨⟨z,hz',rfl⟩,z,hz,mem_connectedComponentIn hz'⟩
  have ha : Approaches U (𝓝[>] b) L := by
    refine approaches_above (P.potential.smooth s).continuous hl
      (P.generic.finite_through P.potential.smooth s b) tendsto_id ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact he r hr
  choose! β hβ using fun r hr => part_minima (he r hr).1
  have hm' : ∀ᶠ r in 𝓝[>] b, Minima (U r) (β r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hβ r hr
  filter_upwards [self_mem_nhdsWithin,(ha.minima hm hm').eventually hQ]
    with r hr h X hX hL γ hγ
  obtain ⟨w,hw,hw'⟩ := hL
  have hsub := part_grow (through_below hr) hl hX hw hw'
  have eq : X = U r := part_eq hX (hsub hz)
  subst X
  rw [hγ.unique (hβ r hr)]
  exact h
end

/-! Communication with slack. Quantifying over all positive slack at
the limiting threshold makes the weak predicate closed, so there is no
need to retain the supports of a converging sequence of profiles. -/
section
open Filter Set Topology Discounted Occupation Morse

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s t : S} {C H B : Finset S} {η c b κ : ℝ} {D : G.Data}
    {x α w : I → ℝ} {V : S → (I → ℝ) → ℝ} {m : S → I → ℝ} {L : Set (I → ℝ)}

/-- Every positive increase over the test threshold permits communication. -/
def WeakComm (G : Game A) (m : S → I → ℝ) (α : I → ℝ) (η : ℝ) (C : Finset S) : Prop :=
  ∀ r : ℝ, 2 * η < r → G.Communicates m α r C

/-- Some lower threshold still permits communication. -/
def StrongComm (G : Game A) (m : S → I → ℝ) (α : I → ℝ) (η : ℝ) (C : Finset S) : Prop :=
  ∃ r : ℝ, η < r ∧ r < 2 * η ∧ G.Communicates m α r C

theorem StrongComm.weak (h : G.StrongComm m α η C) : G.WeakComm m α η C := by
  obtain ⟨r,_,hr,hc⟩ := h
  exact fun q hq => hc.raise (fun i => add_le_add_right (hr.trans hq).le _)

theorem StrongComm.near (h : G.StrongComm m α η C) :
    ∀ᶠ β in 𝓝 α, G.StrongComm m β η C := by
  obtain ⟨r,hr,hr',hc⟩ := h
  obtain ⟨q,hq,hq'⟩ := exists_between hr'
  have he : ∀ᶠ β in 𝓝 α, ∀ i, α i + r ≤ β i + q := by
    refine eventually_all.mpr fun i => ?_
    have hl : α i + r < α i + q := by linarith
    exact (((continuous_apply i).add continuous_const).tendsto α).eventually (le_mem_nhds hl)
  exact he.mono (fun _ hh => ⟨q,hr.trans hq,hq',hc.raise hh⟩)

theorem weakComm_limit {T : Type*} {f : Filter T} [NeBot f] {β : T → I → ℝ}
    (ht : Tendsto β f (𝓝 α)) (h : ∀ᶠ n in f, G.WeakComm m (β n) η C) :
    G.WeakComm m α η C := by
  intro r hr
  obtain ⟨q,hq,hq'⟩ := exists_between hr
  have he : ∀ᶠ n in f, ∀ i, β n i + q ≤ α i + r := by
    refine eventually_all.mpr fun i => ?_
    have hl : α i + q < α i + r := by linarith
    exact ((tendsto_pi_nhds.mp ht i).add_const q).eventually (ge_mem_nhds hl)
  obtain ⟨n,hn,hn'⟩ := (h.and he).exists
  exact (hn q hq).raise hn'

theorem WeakComm.region (h : G.WeakComm D.m α η C)
    (P : Landscape D η c V) (hu : ∀ t ∈ C, ¬ G.Statewise t)
    (hb : ∀ t ∈ C, α ∈ D.box η t) : Region D η c V C α :=
  ⟨P,hu,hb,h _ (by linarith only [P.small.1])⟩

theorem WeakComm.region_of_common (h : G.WeakComm D.m α η C)
    (P : Landscape D η c V) (hu : ∀ t ∈ C, ¬ G.Statewise t)
    (hc : ∀ t ∈ C, L ∈ parts (below (V t) (D.lo η t) (G.high t) b))
    (hm : Minima L α) : Region D η c V C α := by
  refine h.region P hu (fun t ht => ?_)
  rw [Data.box_eq]
  exact hm.bounds ((part_subset (hc t ht)).trans inter_subset_left)

/-- A bottom class of a graph communicates for its own smaller
internal-state requirement. -/
theorem communicates_bottom (h : FiniteGraph.BottomIn (G.Edge m α κ C) C B) :
    G.Communicates m α κ B := by
  intro s hs t ht
  have step {v : S} (p : Relation.ReflTransGen (G.Edge m α κ C) s v) :
      v ∈ B ∧ Relation.ReflTransGen (G.Edge m α κ B) s v := by
    induction p with
    | refl => exact ⟨hs,.refl⟩
    | @tail a v _ he ih =>
      obtain ⟨ha,y,hy,hv⟩ := he
      have inside : G.Stays B y := fun z hz => h.2.2.1 a ih.1 z ⟨ha,y,hy,hz⟩
      exact ⟨inside v hv,ih.2.tail ⟨ih.1,y,⟨inside,hy.2⟩,hv⟩⟩
  exact (step (h.2.2.2 s hs t ht)).2

theorem strongComm_or_cut (G : Game A) (m : S → I → ℝ) (α : I → ℝ) (hη : 0 < η)
    (hc : C.Nonempty) :
    G.StrongComm m α η C ∨ ∃ κ, η < κ ∧ κ < 2*η ∧
      ∃ B ⊂ C, FiniteGraph.BottomIn (G.Edge m α κ C) C B ∧ G.StrongComm m α η B := by
  by_cases h : G.StrongComm m α η C
  · exact .inl h
  obtain ⟨κ,hκ,hκ'⟩ := exists_between (show η < 2*η by linarith)
  obtain ⟨B,hB⟩ := FiniteGraph.exists_bottomIn (G.Edge m α κ C)
    (fun s t he => by obtain ⟨_,x,hx,hp⟩ := he; exact hx.1 t hp) hc
  have hs : G.StrongComm m α η B := ⟨κ,hκ,hκ',communicates_bottom hB⟩
  refine .inr ⟨κ,hκ,hκ',B,⟨hB.2.1,?_⟩,hB,hs⟩
  intro hh
  exact h ((Finset.Subset.antisymm hB.2.1 hh) ▸ hs)

theorem WeakComm.subset_bottom (h : G.WeakComm m α η C)
    (hη : 0 < η) (hα : α ≤ w) (hc : C ⊆ H)
    (hb : FiniteGraph.BottomIn (G.Edge m w (3 * η) H) H B)
    (hs : s ∈ C) (hs' : s ∈ B) : C ⊆ B := by
  intro t ht
  have hp := h _ (show 2*η < 3*η by linarith) s hs t ht
  clear ht
  induction hp with
  | refl => exact hs'
  | @tail a v _ he ih =>
    obtain ⟨ha,x,hx,hv⟩ := he
    exact hb.2.2.1 a ih v ⟨hc ha,x,⟨fun z hz => hc (hx.1 z hz),
      fun i d => (hx.2 i d).trans (add_le_add_left (hα i) _)⟩,hv⟩
end

end MathEconLib.GameTheory.Stochastic.Game
end
