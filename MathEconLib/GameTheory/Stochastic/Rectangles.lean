/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.RectangleData

/-!
# Fill Rectangle

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Finset Filter Topology Discounted Occupation Index

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C H : Finset S} {η c b : ℝ} {D : G.Data}
    {w e : I → ℝ} {V : S → (I → ℝ) → ℝ} {x y : Mix A s}
    {u : S → I → ℝ} {M : ∀ i, Finset (A s i)}

/-! The ordinary top equilibrium set fills each mixed rectangle. The
outside best responses remain strict at boundary points, where some
inside actions may have zero probability. -/
section
/-- Coordinatewise mixture of two mixed profiles. -/
def interpolate (x y : Mix A s) (r : Set.Icc (0 : ℝ) 1) : Mix A s := fun i =>
  FinDist.mixture r (y i) (x i)

section
omit [Fintype I] [Fintype S] [DecidableEq I]
theorem interpolate_cont (x y : Mix A s) : Continuous (interpolate x y) := by
  refine continuous_pi fun i => ?_
  have h : IsInducing (Law.mass (T := A s i)) := ⟨rfl⟩
  apply h.continuous_iff.mpr
  apply continuous_pi
  intro d
  simp only [Function.comp_def, interpolate, Law.mass, FinDist.mixture, FinDist.pmf]
  fun_prop

theorem interpolate_mem (hx : x ∈ rectangle M) (hy : y ∈ rectangle M)
    (r : Set.Icc (0 : ℝ) 1) : interpolate x y r ∈ rectangle M := by
  intro i d hd
  by_contra hn
  have zx := le_antisymm (le_of_not_gt fun h => hn (hx i d h)) ((x i).pos d)
  have zy := le_antisymm (le_of_not_gt fun h => hn (hy i d h)) ((y i).pos d)
  change 0 < r.val * (y i).mass d + (1 - r.val) * (x i).mass d at hd
  simp [zx, zy] at hd

theorem interpolate_zero (x y : Mix A s) : interpolate x y 0 = x := by
  funext i
  apply mass_injective
  funext d
  simp only [interpolate, FinDist.mixture, Law.mass, FinDist.pmf]
  simp
theorem interpolate_one (x y : Mix A s) : interpolate x y 1 = y := by
  funext i
  apply mass_injective
  funext d
  simp only [interpolate, FinDist.mixture, Law.mass, FinDist.pmf]
  simp
end

/-- Every joint action in the rectangle keeps the state inside the set. -/
def Remains (G : Game A) (C : Finset S) (M : ∀ i, Finset (A s i)) :=
  ∀ a : Joint A s, (∀ i, a i ∈ M i) → ∀ t, 0 < (G.move s a).mass t → t ∈ C

theorem Remains.stay (h : G.Remains C M) (hx : x ∈ rectangle M) : G.Stays C x := by
  intro t ht
  by_contra hn
  have hz : (joint x).mean (fun a => (G.move s a).mass t) = 0 := by
    refine ((joint x).congr_support (g := fun _ => 0) ?_).trans ((joint x).const _)
    intro a ha
    exact le_antisymm (le_of_not_gt fun hp =>
      hn (h a (fun i => hx i _ (supported_coord ha i)) t hp)) ((G.move s a).pos t)
  exact ht.ne' hz

theorem Remains.sub (h : G.Remains C M) (hx : x ∈ rectangle M) (i : I) :
    M i ⊆ G.allowed C x i := by
  intro d hd
  apply (mem_allowed _ _).mpr
  apply h.stay
  intro j z hz
  by_cases hj : j = i
  · subst j
    rw [Function.update_self] at hz
    by_cases ne : z = d
    · exact ne.symm ▸ hd
    simp [pointMass, ne] at hz
  rw [Function.update_of_ne hj] at hz
  exact hx j z hz

namespace Block
variable (B : Block D η c V H C b w u)
include B

theorem remains (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (down : Down D η V s w e) :
    G.Remains H (G.allowed H x) :=
  fun a ha t ht => B.sub (B.corners hs hx stay down a ha t ht)

theorem same_actions (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (down : Down D η V s w e) (hy : y ∈ rectangle (G.allowed H x))
    (eq : y ∈ eqSet (G.ordinary s u)) :
    G.allowed H y = G.allowed H x := by
  have hr := B.remains hs hx stay down
  have left := hr.sub hy
  have right := B.remains hs eq (hr.stay hy) down
  have hx' : x ∈ rectangle (G.allowed H y) := fun i d hd => left i (stay.allowed i d hd)
  exact funext fun i => Subset.antisymm (right.sub hx' i) (left i)

theorem fill (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (down : Down D η V s w e) (hy : y ∈ rectangle (G.allowed H x)) :
    y ∈ eqSet (G.ordinary s u) := by
  let R := Set.Icc (0 : ℝ) 1
  let z := interpolate x y
  let P : Set R := {r | ∀ i d, G.ordinary s u (z r) i d ≤ w i}
  have inside (r : R) := interpolate_mem stay.allowed hy r
  have hr := B.remains hs hx stay down
  have val (r : R) (i : I) (d : A s i) (hd : d ∈ G.allowed H x i) :
      G.ordinary s u (z r) i d = w i := score_eq B.fixed (hr.sub (inside r) i hd)
  have eq (r : R) (hp : r ∈ P) : z r ∈ eqSet (G.ordinary s u) := by
    intro i d hd b
    exact (hp i b).trans_eq (val r i d (inside r i d hd)).symm
  have cont (i : I) (d : A s i) : Continuous (fun r : R => G.ordinary s u (z r) i d) :=
    (continuous_play_mean i (fun a => (G.move s a).mean (fun t => u t i)) d).comp
      (interpolate_cont x y)
  have cl : IsClosed P := by
    have ep : P = ⋂ i, ⋂ d, {r : R | G.ordinary s u (z r) i d ≤ w i} := by
      ext r
      simp only [P, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [ep]
    exact isClosed_iInter fun i => isClosed_iInter fun d =>
      isClosed_le (cont i d) continuous_const
  have op : IsOpen P := by
    refine isOpen_iff_mem_nhds.mpr fun r hr' => ?_
    have he := eq r hr'
    have hh := B.best_set hs he (hr.stay (inside r)) down
    rw [B.same_actions hs hx stay down (inside r) he] at hh
    change ∀ᶠ v in 𝓝 r, ∀ i d, G.ordinary s u (z v) i d ≤ w i
    refine eventually_all.mpr fun i => eventually_all.mpr fun d => ?_
    by_cases hd : d ∈ G.allowed H x i
    · exact Eventually.of_forall fun v => (val v i d hd).le
    have lt : G.ordinary s u (z r) i d < w i := by
      by_contra! h
      exact hd ((hh i d).mpr (fun j => (hr' i j).trans h))
    exact (cont i d).continuousAt.eventually (ge_mem_nhds lt)
  have p0 : (0 : R) ∈ P := by
    intro i d
    change G.ordinary s u (interpolate x y 0) i d ≤ w i
    rw [interpolate_zero]
    exact (G.no_improvement hx i d).trans_eq (congrFun (stay.constant B.fixed) i)
  have all := (show IsClopen P from ⟨cl,op⟩).eq_univ ⟨0,p0⟩
  have out := eq 1 (by rw [all]; trivial)
  simpa only [z, interpolate_one] using out

end Block
end

/-! Complete classification of the ordinary top equilibria in a saddle
block. The rectangles are disjoint, carry constant best-response sets,
and have at most one controller. -/
section
section
omit [Fintype I] [Fintype S] [DecidableEq I]
theorem full_support (hn : ∀ i, (M i).Nonempty) :
    ∃ z ∈ rectangle M, ∀ i, 1 < (M i).card → ∃ d, 0 < (z i).mass d ∧ (z i).mass d ≠ 1 := by
  classical
  have hp (i) : 0 < ((M i).card : ℝ) := by exact_mod_cast card_pos.mpr (hn i)
  let z : Mix A s := fun i =>
    { val := fun d => if d ∈ M i then 1 / ((M i).card : ℝ) else 0
      property := ⟨fun d => by
        dsimp only; split <;> [exact (one_div_pos.mpr (hp i)).le; exact le_rfl], by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
        exact mul_one_div_cancel (hp i).ne'⟩ }
  refine ⟨z, ?_, ?_⟩
  · intro i d hd
    by_contra hn
    simp [z, hn] at hd
  intro i hi
  obtain ⟨d,hd⟩ := hn i
  have he : 1 < ((M i).card : ℝ) := by exact_mod_cast hi
  exact ⟨d, by simpa [z,hd] using one_div_pos.mpr (hp i),
    by
      have hl : 1 / ((M i).card : ℝ) < 1 := (div_lt_iff₀ (hp i)).mpr (by linarith)
      simpa only [z,hd,Law.mass,↓reduceIte] using hl.ne⟩

theorem pure_mem {a : Joint A s} (ha : ∀ i, a i ∈ M i) :
    (fun i => pointMass (a i)) ∈ rectangle M := by
  intro i d hd
  by_cases eq : d = a i
  · exact eq.symm ▸ ha i
  simp [pointMass,eq] at hd
end

namespace Block
variable (B : Block D η c V H C b w u)
include B

theorem classify (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (down : Down D η V s w e) : B.Rect s e (G.allowed H x) := by
  let M := G.allowed H x
  have hn (i) : (M i).Nonempty := by
    obtain ⟨d,pd⟩ := (x i).some_mass
    exact ⟨d,stay.allowed i d pd⟩
  have fill' (y) (hy : y ∈ rectangle M) := B.fill hs hx stay down hy
  have st (y) (hy : y ∈ rectangle M) := (B.remains hs hx stay down).stay hy
  have equal (y) (hy : y ∈ rectangle M) := B.same_actions hs hx stay down hy (fill' y hy)
  have ok (y) (hy : y ∈ rectangle M) := B.safe hs (fill' y hy) (st y hy)
  obtain ⟨z,hz,pos⟩ := full_support hn
  refine ⟨hn, ?_, fun y hy => ⟨(ok y hy).1, fill' y hy⟩, ?_, ?_, ?_, ?_⟩
  · intro y hy i d
    rw [← equal y hy]
    exact B.best_set hs (fill' y hy) (st y hy) down i d
  · intro y hy i d
    rw [← equal y hy]
    exact mem_allowed i d
  · intro a ha
    obtain ⟨t,pt⟩ := (G.move s a).some_mass
    exact ⟨t, B.corners hs hx stay down a ha t pt,
      B.region.deterministic hs (ok _ (pure_mem ha)) down a
        (by rw [joint_mass]; exact prod_pos fun i _ => by simp [pointMass]) t pt⟩
  · intro i j hi hj
    by_contra ne
    obtain ⟨d, hd, nd⟩ := pos i hi
    obtain ⟨f, hf, nf⟩ := pos j hj
    exact (B.region.one_controller hs (ok _ hz) down ne d f hd hf).elim nd nf
  · intro i hi eq
    obtain ⟨d, hd, nd⟩ := pos i hi
    exact nd (B.region.zero_coordinate hs (ok _ hz) down i eq d hd)

omit B in
theorem Rect.identify {B : Block D η c V H C b w u} (R : B.Rect s e M)
    (hy : y ∈ rectangle M) : M = G.allowed H y := by
  funext i
  ext d
  exact (R.safe y hy i d).trans (mem_allowed _ _).symm

theorem rectangles (hs : s ∈ C) (down : Down D η V s w e) :
    ∃ J, B.Family s e J := by
  classical
  let J := univ.filter (B.Rect s e)
  have mem (M) : M ∈ J ↔ B.Rect s e M := mem_filter.trans (and_iff_right (mem_univ _))
  refine ⟨J, fun M hm => (mem M).mp hm, ?_, ?_⟩
  · intro M hm N hn ne
    apply Set.disjoint_left.mpr
    intro y hy hy'
    exact ne ((((mem M).mp hm).identify hy).trans (((mem N).mp hn).identify hy').symm)
  intro x hx
  rw [B.toPending.top_iff (B.sub hs) hx]
  constructor
  · intro stay
    exact ⟨_, (mem _).mpr (B.classify hs hx stay down), stay.allowed⟩
  rintro ⟨M, hM, hm⟩
  exact (((mem _).mp hM).play x hm).1.mono B.sub

end Block
end

end MathEconLib.GameTheory.Stochastic.Game
end
