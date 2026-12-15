/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Coalition
public import MathEconLib.ForMathlib.Analysis.Morse.Stationary
public import MathEconLib.GameTheory.Stochastic.Top.Rows

/-!
# Randomization at a saddle and the structure of a pending block

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

/-!
At a saddle, any payoff change along a direction of negative curvature
that preserves the supported incentive equations must vanish at every
public outcome of positive probability.
-/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Finset Filter Topology Discounted Occupation

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C : Finset S} {η c : ℝ} {D : G.Data}
    {w e : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}

/-- Communicating unsolved states with a common admissible promise. -/
structure Region (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ)
    (C : Finset S) (w : I → ℝ) : Prop where
  land : Landscape D η c V
  unsolved : ∀ t ∈ C, ¬ G.Statewise t
  box : ∀ t ∈ C, w ∈ D.box η t
  comm : G.Communicates D.m w (3 * η) C

/-- Tangent direction of negative curvature at a stationary point. -/
structure Down (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ)
    (s : S) (w e : I → ℝ) : Prop where
  stat : Morse.Stationary (V s) (D.lo η s) (G.high s) w
  tangent : Morse.Tangent (D.lo η s) (G.high s) w e
  negative : Morse.Bend (V s) w e < 0

theorem Region.line (R : Region D η c V C w) (hs : s ∈ C) (h : Down D η V s w e) :
    ∀ᶠ z : ℝ in 𝓝 0, z ≠ 0 → V s (w + z • e) < V s w := by
  have sm := R.land.potential.smooth s
  have hw := R.box s hs
  rw [Data.box_eq] at hw
  obtain ⟨U, W, hU, hW, _, _, rays, _, _⟩ :=
    Morse.negative_branches sm hw h.tangent.feasible h.tangent.neg.feasible h.stat h.negative
  have hn : Tendsto (fun z : ℝ => -z) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  have side := eventually_nhdsWithin_iff.mp rays
  filter_upwards [side, hn.eventually side] with z hp hn' ne
  rcases ne.lt_or_gt with hl | hh
  · have hm := (Morse.part_subset hW (hn' (neg_pos.mpr hl)).2).2
    simpa only [neg_smul, sub_neg_eq_add, Set.mem_ofPred] using hm
  exact (Morse.part_subset hU (hp hh).1).2

theorem Region.label (R : Region D η c V C w) (t : S) (ht : t ∈ C)
    {z : I → ℝ} (hz : ‖z‖ ≤ η) : G.Label D.m η t (w + z) := by
  refine ⟨fun hs => (R.unsolved t ht hs).elim, fun _ i => ?_⟩
  have hb : |z i| ≤ η := by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm z i).trans hz
  have lw := (R.box t ht i).1
  have bw := D.box_abs R.land.small.2.le (R.box t ht) i
  rw [Pi.add_apply]
  exact ⟨by linarith only [lw, R.land.small.1, (abs_le.mp hb).1],
    (abs_add_le _ _).trans (by linarith only [bw, hb, R.land.small.2])⟩

theorem Region.freeze (R : Region D η c V C w) (hs : s ∈ C)
    (hx : G.Admits D.m w (3 * η) C x) (h : Down D η V s w e)
    (Z : Joint A s → S → ℝ)
    (center : ∀ i d, 0 < (x i).mass d → e i ≠ 0 →
      (play i x d).mean (fun a => (G.move s a).mean (Z a)) = 0)
    (a : Joint A s) (pa : 0 < (joint x).mass a) (t : S) (pt : 0 < (G.move s a).mass t) :
    Z a t = 0 := by
  classical
  have Vp := R.land.potential
  have ηp := R.land.small.1
  have ηl := R.land.small.2.le
  have tiny : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ b v,
      ‖(r * Z b v) • e‖ ≤ η ∧
        (r * Z b v ≠ 0 → V s (w + (r * Z b v) • e) < V s w) := by
    refine eventually_all.mpr fun b => eventually_all.mpr fun v => ?_
    have lim : Tendsto (fun r : ℝ => r * Z b v) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((show Tendsto id (𝓝 (0 : ℝ)) (𝓝 0) from tendsto_id).mul_const (Z b v)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have cont : Tendsto (fun r => ‖(r * Z b v) • e‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (lim.smul_const e).norm
    exact (cont.eventually (ge_mem_nhds ηp)).and (lim.eventually (R.line hs h))
  obtain ⟨r, hr, small⟩ :=
    ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and tiny).exists
  let W := fun b v => if v ∈ C then w + (r * Z b v) • e else
    if G.Statewise v then D.v v else D.m v
  have feasible : G.Feasible D.m η x W w := by
    refine ⟨?_, ?_, fun i d _ => (hx.2 i d).trans (by linarith only [ηp])⟩
    · intro b _ v
      by_cases hv : v ∈ C
      · simpa only [W, hv, ↓reduceIte] using R.label v hv (small b v).1
      constructor
      · intro solved
        simp only [W, hv, solved, ↓reduceIte]
        exact D.solved v solved
      intro active i
      simp only [W, hv, active, ↓reduceIte]
      exact ⟨by linarith, by linarith [D.bound v i]⟩
    intro i d hd
    rw [Law.congr_support _ (g := fun b => (G.move s b).mean
      (fun v => w i + (r * e i) * Z b v)) ?_]
    · simp only [Law.add, Law.const, Law.smul]
      by_cases zero : e i = 0
      · simp [zero]
      rw [center i d hd zero, mul_zero, add_zero]
    intro b pb
    refine Law.congr_support _ fun v pv => ?_
    have hv := hx.1 v (reachable ((supported_play pb).2.mpr hd) pv)
    simp only [W, hv, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have drop := Vp.drop s x W w feasible
  have pp : 0 ≤ G.forecast x (fun b v => G.killed v + sq (W b v - w)) :=
    Law.nonneg _ fun b => Law.nonneg _ fun v =>
      add_nonneg (by unfold killed; split <;> norm_num) (sq_pos _)
  let f := fun b v => G.live V v (W b v)
  have bd : V s w ≤ G.forecast x f :=
    (le_add_of_nonneg_right (mul_nonneg Vp.positive.le pp)).trans drop
  have out (b) (pb : 0 < (joint x).mass b) (v) (pv : 0 < (G.move s b).mass v) :
      f b v = V s (w + (r * Z b v) • e) := by
    have hv := hx.1 v (reachable pb pv)
    simp only [f, live, R.unsolved v hv, W, hv, ↓reduceIte]
    apply Vp.common_at R.unsolved R.box ηp.le ηl _ R.comm hv hs
    intro i
    rw [← Real.dist_eq]
    apply (dist_le_pi_dist _ _ i).trans
    rw [dist_eq_norm, add_sub_cancel_left]
    exact (small b v).1
  have le (b) (pb : 0 < (joint x).mass b) (v) (pv : 0 < (G.move s b).mass v) :
      f b v ≤ V s w := by
    rw [out b pb v pv]
    by_cases zero : r * Z b v = 0
    · simp [zero]
    exact ((small b v).2 zero).le
  have he := (joint x).at_ceiling (f := fun b => (G.move s b).mean (f b)) bd
    (fun b pb => ((G.move s b).mono_support (le b pb)).trans_eq ((G.move s b).const _)) a pa
  have equal := (G.move s a).at_ceiling he.ge (le a pa) t pt
  rw [out a pa t pt] at equal
  by_contra hn
  exact ((small a t).2 (mul_ne_zero hr.ne' hn)).ne equal

end MathEconLib.GameTheory.Stochastic.Game
end

/-! A saddle rules out independent randomization in two distinct
coordinates, and even in one coordinate wherever the negative direction
vanishes. Conditional on the public action the next state is deterministic. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic
open Finset

namespace Game
open Discounted Occupation
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C : Finset S} {η c : ℝ} {D : G.Data}
    {w e : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}

theorem Region.deterministic (R : Region D η c V C w) (hs : s ∈ C)
    (hx : G.Admits D.m w (3 * η) C x) (h : Down D η V s w e)
    (a : Joint A s) (pa : 0 < (joint x).mass a) (t : S) (pt : 0 < (G.move s a).mass t) :
    (G.move s a).mass t = 1 := by
  have eq := R.freeze hs hx h (fun b => (G.move s b).centered t)
    (fun i d _ _ => by simp only [Law.centered_mean, Law.const]) a pa t pt
  simp only [Law.centered, ↓reduceIte] at eq
  linarith

theorem Region.no_product (R : Region D η c V C w) (hs : s ∈ C)
    (hx : G.Admits D.m w (3 * η) C x) (h : Down D η V s w e)
    (J : Finset I) (cover : ∀ i, e i ≠ 0 → ∃ j ∈ J, j ≠ i)
    (a : Joint A s) (pa : 0 < (joint x).mass a) :
    ∃ j ∈ J, (x j).mass (a j) = 1 := by
  let f : ∀ i, A s i → ℝ := fun i d =>
    if i ∈ J then (x i).centered (a i) d else 1
  let Z := fun (b : Joint A s) (_ : S) => ∏ i, f i (b i)
  have hc (i) (d : A s i) (_ : 0 < (x i).mass d) (he : e i ≠ 0) :
      (play i x d).mean (fun b => (G.move s b).mean (Z b)) = 0 := by
    obtain ⟨j, hj, hj'⟩ := cover i he
    simp only [Z, Law.const, play, joint, independent_product _ f]
    apply prod_eq_zero (mem_univ j)
    rw [Function.update_of_ne hj']
    simpa only [f, hj, ↓reduceIte] using (x j).centered_mean (a j)
  obtain ⟨t, pt⟩ := (G.move s a).some_mass
  have zero := R.freeze hs hx h Z hc a pa t pt
  obtain ⟨j, _, hj⟩ := prod_eq_zero_iff.mp zero
  by_cases mem : j ∈ J
  · simp only [f, mem, ↓reduceIte, Law.centered] at hj
    exact ⟨j, mem, by linarith⟩
  simp [f, mem] at hj

theorem Region.zero_coordinate (R : Region D η c V C w) (hs : s ∈ C)
    (hx : G.Admits D.m w (3 * η) C x) (h : Down D η V s w e)
    (i : I) (hi : e i = 0) (d : A s i) (hd : 0 < (x i).mass d) :
    (x i).mass d = 1 := by
  obtain ⟨a, ha⟩ := (joint x).some_mass
  obtain ⟨j, hj, hm⟩ := R.no_product hs hx h {i}
    (fun k hk => ⟨i, mem_singleton_self _, fun he => hk (he ▸ hi)⟩) a ha
  have eq := mem_singleton.mp hj
  subst j
  rw [(x i).mass_one_unique hm hd]
  exact hm

theorem Region.one_controller (R : Region D η c V C w) (hs : s ∈ C)
    (hx : G.Admits D.m w (3 * η) C x) (h : Down D η V s w e)
    {i j : I} (hne : i ≠ j) (d : A s i) (b : A s j) (hd : 0 < (x i).mass d)
    (hb : 0 < (x j).mass b) : (x i).mass d = 1 ∨ (x j).mass b = 1 := by
  obtain ⟨a, ha⟩ := (joint x).some_mass
  have cover (k) (_ : e k ≠ 0) : ∃ r ∈ ({i,j} : Finset I), r ≠ k := by
    by_cases hk : k = j
    · exact ⟨i, by simp, hk.symm ▸ hne⟩
    exact ⟨j, by simp, Ne.symm hk⟩
  obtain ⟨k, hk, hm⟩ := R.no_product hs hx h {i,j} cover a ha
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl
  · left
    rwa [(x k).mass_one_unique hm hd]
  right
  rwa [(x k).mass_one_unique hm hb]

end Game
end MathEconLib.GameTheory.Stochastic
end

/-! A simultaneous critical level. Products in the auxiliary graph have
a larger allowance than any top equilibrium. A sink of this graph stays
closed under all small perturbations that remain in the pending set. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Finset Filter Topology Discounted Occupation Index

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C H : Finset S} {η c b : ℝ} {D : G.Data}
    {w e : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ}

/-- Unresolved states sharing a critical height and continuation data. -/
structure Pending (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ)
    (H : Finset S) (b : ℝ) (w : I → ℝ) (u : S → I → ℝ) : Prop where
  land : Landscape D η c V
  height : 0 < b
  unsolved : ∀ t ∈ H, ¬ G.Statewise t
  level : ∀ t ∈ H, V t w = b
  stat : ∀ t ∈ H, Morse.Stationary (V t) (D.lo η t) (G.high t) w
  inputs : D.Inputs η u
  fixed : ∀ t ∈ H, u t = w
  low : ∀ t ∉ H, G.live V t (u t) < b
  inside : ∀ t ∉ H, ∀ i, D.m t i - η < u t i

/-- Closure under the enlarged graph is stronger than closure under the
top equilibria alone. -/
structure Block (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ)
    (H C : Finset S) (b : ℝ) (w : I → ℝ) (u : S → I → ℝ)
    : Prop extends Pending D η c V H b w u where
  bottom : FiniteGraph.BottomIn (G.Edge D.m w (3 * η) H) H C

namespace Pending
variable (P : Pending D η c V H b w u)

include P
theorem block (hne : H.Nonempty) : ∃ C, Block D η c V H C b w u := by
  obtain ⟨B,hB⟩ := FiniteGraph.exists_bottomIn (G.Edge D.m w (3 * η) H)
    (fun s t h => by obtain ⟨_,x,hx,hp⟩ := h; exact hx.1 t hp) hne
  exact ⟨B, P, hB⟩

theorem box {t} (ht : t ∈ H) : w ∈ D.box η t := by
  rw [← P.fixed t ht]
  exact P.inputs.box P.land.small.1.le t

theorem inputs_le (t) (ht : ¬ G.Statewise t) : V t (u t) ≤ b := by
  by_cases hm : t ∈ H
  · rw [P.fixed t hm, P.level t hm]
  simpa only [live, ht, ↓reduceIte] using (P.low t hm).le

theorem top_iff (hs : s ∈ H) (hx : x ∈ eqSet (G.ordinary s u)) :
    V s (G.output u x) = b ↔ G.Stays H x := by
  constructor
  · intro he t ht
    have top := (P.land.potential.closed P.land.small.1.le P.land.small.2.le
      P.inputs hx P.height P.inputs_le).2 he.ge t ht
    by_contra hn
    have lo := P.low t hn
    simp only [live, top.1, ↓reduceIte, top.2.1, lt_self_iff_false] at lo
  intro stay
  have eq : G.output u x = w := by
    funext i
    exact ((transition G x).congr_support (f := fun t => u t i) (g := fun _ => w i)
      (fun t ht => by rw [P.fixed t (stay t ht)])).trans ((transition G x).const _)
  rw [eq, P.level s hs]

theorem top_safe (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x) :
    G.Admits D.m w η H x := by
  refine ⟨stay, fun i d => ?_⟩
  have he : G.output u x i = w i :=
    ((transition G x).congr_support (f := fun t => u t i) (g := fun _ => w i)
      (fun t ht => by rw [P.fixed t (stay t ht)])).trans ((transition G x).const _)
  simpa only [he] using P.inputs.safe P.land.small.1.le hx i d

end Pending

namespace Block
variable (B : Block D η c V H C b w u)
include B

theorem sub : C ⊆ H := B.bottom.2.1

theorem close (hs : s ∈ C) (hx : G.Admits D.m w (3 * η) H x) : G.Stays C x :=
  fun t ht => B.bottom.2.2.1 s hs t ⟨B.sub hs, x, hx, ht⟩

theorem region : Region D η c V C w := by
  refine ⟨B.land, fun t ht => B.unsolved t (B.sub ht),
    fun _ ht => B.toPending.box (B.sub ht), ?_⟩
  intro r hr t ht
  have aux {v : S} (p : Relation.ReflTransGen (G.Edge D.m w (3 * η) H) r v) :
      v ∈ C ∧ Relation.ReflTransGen (G.Edge D.m w (3 * η) C) r v := by
    induction p with
    | refl => exact ⟨hr, .refl⟩
    | @tail a v _ h ih =>
      obtain ⟨_, y, hy, hv⟩ := h
      have st := B.close ih.1 hy
      exact ⟨st v hv, ih.2.tail ⟨ih.1, y, ⟨st, hy.2⟩, hv⟩⟩
  exact (aux (B.bottom.2.2.2 r hr t ht)).2

theorem safe (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x) :
    G.Admits D.m w (3 * η) C x := by
  have ad := B.toPending.top_safe hx stay
  have hd : G.Admits D.m w (3 * η) H x :=
    ⟨stay, fun i d => (ad.2 i d).trans (by linarith only [B.land.small.1])⟩
  exact ⟨B.close hs hd, hd.2⟩

theorem shared_floor (hs : s ∈ C) (i : I) (hw : w i = D.lo η s i)
    (t : S) (ht : t ∈ C) : w i = D.lo η t i := by
  have ps := B.sub hs
  have pt := B.sub ht
  have bs := B.toPending.box ps
  have bt := B.toPending.box pt
  rw [Data.box_eq] at bs bt
  have crit := (B.stat s ps).critical bs
  have normal := B.land.generic.normal_ne crit
    (j := i) (fun hi => (Morse.mem_free.mp hi).1.ne hw.symm)
  have he := B.land.potential.common B.region.unsolved B.region.box B.land.small.1
    B.land.small.2.le B.region.comm hs ht
  have ne : w i < G.high t i := hw ▸ D.nondegenerate B.land.small.1.le s i
  by_contra hn
  have hi := Morse.mem_free.mpr ⟨lt_of_le_of_ne (bt.1 i) (Ne.symm hn), ne⟩
  have hz := ((B.stat t pt).critical bt).2.2 i hi
  rw [he.fderiv_eq] at normal
  exact normal hz

end Block
end MathEconLib.GameTheory.Stochastic.Game
end
