/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Allocation.Switch
public import MathEconLib.GameTheory.Stochastic.Nested.Basic
public import MathEconLib.GameTheory.Stochastic.Guardian.Common

/-!
# Allocation Completion

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Filter Topology Discounted Index Occupation Morse
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s : S} {D : G.Data}
variable {η c a b : ℝ} {V : S → (I → ℝ) → ℝ} {u v : S → I → ℝ}

/-! Any completion can be evaluated arbitrarily close to the frozen inputs.
The branch formula thus computes its actual lower indices, even if some
other states have yet to make their choices. -/
section
variable {U W : S → Set (I → ℝ)} {C L T : Set (I → ℝ)}
variable {H R : Finset S} {w e : I → ℝ} {B : Block D η c V H R a w u}
variable {P N : S → Set (I → ℝ)} {q n : S → ℝ}

variable {F : Phase D η c V a U n w H u W} {X : Finset S}
variable {Y M : S → Set (I → ℝ)} {z : S → I → ℝ}

/-- Data completing the selection through a change in level. -/
structure Completion (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ)
    (a : ℝ) (U : S → Set (I → ℝ)) (H : Finset S)
    (W Y : S → Set (I → ℝ)) : Prop where
  tuple : D.Tuple η V a Y
  subset : Y ≤ U
  fixed : ∀ s ∉ H, Y s = W s

namespace Completion

omit [∀ s i, Nonempty (A s i)] in
theorem earlier (h : Completion D η V a U (H \ R) (Phase.add R M W) Y) (hs : R ⊆ H) :
    Completion D η V a U H W Y := by
  refine ⟨h.tuple,h.subset,fun s hn => ?_⟩
  rw [h.fixed s (fun h => hn (Finset.sdiff_subset h))]
  simp only [Phase.add,show s ∉ R from fun h => hn (hs h),↓reduceIte]

omit [∀ s i, Nonempty (A s i)] in
theorem chose (h : Completion D η V a U (H \ R) (Phase.add R M W) Y) (hs : s ∈ R) :
    Y s = M s := by
  rw [h.fixed s (fun h => (Finset.mem_sdiff.mp h).2 hs)]
  simp only [Phase.add,hs,↓reduceIte]

theorem near (h : Completion D η V a U H W Y)
    (F : Phase D η c V a U n w H u W)
    (hz : ∀ t ∈ H, z t = w ∨ z t ∈ Y t) (hf : ∀ t ∉ H, z t = u t)
    {Q : Set (S → I → ℝ)} (hq : Q ∈ 𝓝 z) :
    ∃ v ∈ Q, (∀ t, z t ∈ Y t → v t = z t) ∧ ∀ t, v t ∈ Y t := by
  let L (s : S) : Set (I → ℝ) := if z s ∈ Y s then {z s} else Y s
  have hc : z ∈ closure (Set.univ.pi L) := by
    rw [closure_pi_set]
    intro t _
    change z t ∈ closure (L t)
    unfold L
    split
    · exact subset_closure rfl
    next hn =>
      by_cases ht : t ∈ H
      · rw [(hz _ ht).resolve_right hn]
        have hu := F.unsolved t ht
        exact (F.pending t ht).approach ((h.tuple t).2 hu)
          (closure_minimal (h.subset t) (part_closed ((F.event.upper t).2 hu)
            (through_closed (F.land.potential.smooth t).continuous _ _ _)))
      exfalso
      apply hn
      rw [hf _ ht,h.fixed _ ht]
      by_cases hu : G.Statewise t
      · rw [F.solved t hu,(F.inputs _).1 hu]; exact rfl
      exact (F.frozen _ ht hu).2.1
  obtain ⟨v,hv,hm⟩ := mem_closure_iff_nhds.mp hc _ hq
  refine ⟨v,hv,fun t ht => ?_,fun t => ?_⟩
  · simpa only [L,ht,↓reduceIte,Set.mem_singleton_iff] using hm t (Set.mem_univ _)
  have he := hm t (Set.mem_univ _)
  by_cases ht : z t ∈ Y t
  · simp only [L,ht,↓reduceIte,Set.mem_singleton_iff] at he
    exact he.symm ▸ ht
  simpa only [L,ht,↓reduceIte] using he

theorem frozen_mem (h : Completion D η V a U H W Y)
    (F : Phase D η c V a U n w H u W) {t : S} (ht : t ∉ H) : u t ∈ Y t := by
  rw [h.fixed t ht]
  by_cases hu : G.Statewise t
  · rw [F.solved t hu,(F.inputs _).1 hu]; exact rfl
  exact (F.frozen t ht hu).2.1

theorem positive (h : Completion D η V a U H W Y)
    (F : Phase D η c V a U n w H u W) (hs : s ∉ H) (hu : ¬ G.Statewise s) :
    0 < h.tuple.N s := by
  by_cases he : U s = closure (W s)
  · rw [← h.fixed _ hs] at he
    rw [h.tuple.single F.land F.height hu h.subset he (n := n s)
      (fun v hv => F.event.value v hv s hu)]
    exact F.event.pos s hu
  obtain ⟨v,hv,hw,hy⟩ := h.near F (z := u) (fun t ht => Or.inl (F.fixed t ht))
    (fun _ _ => rfl) (Q := F.window) F.stable
  rw [h.tuple.N_eq F.land F.height hy hu,h.fixed _ hs]
  exact hv (h.tuple.inputs hy) (fun t ht => hw t (h.frozen_mem F ht)) s hs hu he

theorem index (L : F.Switch R)
    (h : Completion D η V a U (H \ R) (Phase.add R (L.side X) W) Y)
    (hs : s ∈ R) : h.tuple.N s = L.value s X := by
  have hz (t) (ht : t ∈ R) : L.labels X t ∈ Y t := by
    rw [h.chose ht]
    by_cases hx : t ∈ X <;> simp only [Phase.Switch.labels,Block.paint,Phase.Switch.side,
      ht,hx,↓reduceIte]
    · exact (L.inside t ht).1
    exact (L.inside t ht).2.1
  have hh (t) (ht : t ∈ H) : L.labels X t = w ∨ L.labels X t ∈ Y t := by
    by_cases hr : t ∈ R
    · exact Or.inr (hz t hr)
    exact Or.inl (by simp [Phase.Switch.labels,Block.paint,hr,F.fixed t ht])
  have hf (t) (ht : t ∉ H) : L.labels X t = u t := by
    simp [Phase.Switch.labels,Block.paint,show t ∉ R from fun hr => ht (L.block.sub hr)]
  have he := (L.rule X).2
  obtain ⟨v,hv,hw,hy⟩ := (h.earlier L.block.sub).near F hh hf (Q := {v |
    D.Inputs η v → (∀ t ∈ R, v t = if t ∈ X then L.z₁ else L.z₀) → ∀ t ∈ R,
      G.allocation t v (L.pos t) = L.q t + G.switchCount t L.e (L.J t) X ∧
      G.allocation t v (L.neg t) = n t - (L.q t + G.switchCount t L.e (L.J t) X)}) he
  have ht := hv (h.tuple.inputs hy)
    (fun t hh => by rw [hw t (hz t hh)]; simp [Phase.Switch.labels,Block.paint,hh]) s hs
  rw [h.tuple.N_eq F.land F.height hy (F.unsolved _ (L.block.sub hs)),h.chose hs]
  by_cases hx : s ∈ X <;>
    simp only [Phase.Switch.side,Phase.Switch.value,Phase.Switch.rowValue,hx,↓reduceIte,ht]

end Completion
end

/-! At a pending saddle every lower-face player has a single action
which can keep the process within the incoming obstruction. -/
section
variable {U W : S → Set (I → ℝ)}
variable {H R : Finset S} {w e : I → ℝ} {B : Block D η c V H R a w u}
variable {P N : S → Set (I → ℝ)} {q n : S → ℝ}
variable {C : Finset S} {Y : S → Set (I → ℝ)} {x : Mix A s}
variable {α : I → ℝ} {i j : I} {d : A s i}
open Guardian

namespace Phase
variable (F : Phase D η c V a U n w H u W)
include F

theorem approach (h : Completion D η V a U H W Y) (hs : s ∈ H) : w ∈ closure (Y s) := by
  have act := F.unsolved s hs
  exact (F.pending s hs).approach ((h.tuple s).2 act)
    (closure_minimal (h.subset s) (part_closed ((F.event.upper s).2 act)
      (through_closed (F.land.potential.smooth s).continuous _ _ _)))

theorem downslope (h : Completion D η V a U H W Y) (hs : s ∈ H) :
    ∃ e, Down D η V s w e := by
  have stat := F.stat s hs
  have bs := F.box hs
  rw [Data.box_eq] at bs
  rcases F.land.generic.birth_or_negative (F.land.potential.smooth s) bs stat with
    hm | ⟨e,he,hn⟩
  · obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp (F.approach h hs) _ hm
    have hb := part_subset ((h.tuple s).2 (F.unsolved s hs)) hz'
    have lt : V s z < V s w := (show V s z < a from hb.2).trans_eq (F.level s hs).symm
    exact (lt.not_gt (hz hb.1 (fun eq => lt.ne (congrArg (V s) eq)))).elim
  exact ⟨e,stat,he,hn⟩

end Phase
namespace Region
variable (reg : Region D η c V C w)
include reg

omit [∀ s i, Nonempty (A s i)] in
theorem safe_unique (hs : s ∈ C) (hx : G.Admits D.m α η C x) (le : α ≤ w)
    (down : Down D η V s w e) {j : I} (hw : w j = D.lo η s j) {d : A s j}
    (st : G.Stays C (Function.update x j (pointMass d))) : x j = pointMass d := by
  obtain ⟨z, _⟩ := (joint x).some_mass
  let a : Joint A s := Function.update z j d
  have eq : a j = d := Function.update_self _ _ _
  have stay' : G.Stays C (Function.update x j (pointMass (a j))) := by rwa [eq]
  have near : ∀ᶠ n in atTop, ∀ i d, G.ordinary s D.m (tremble x a {j} n) i d ≤ w i + 3*η := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun b => ?_
    have lim := ((continuous_play_mean i
      (fun z : Joint A s => (G.move s z).mean (fun t => D.m t i)) b).tendsto x).comp
      (tremble_limit x a {j})
    exact lim.eventually (ge_mem_nhds ((hx.2 i b).trans_lt
      (by linarith only [reg.land.small.1,le i])))
  obtain ⟨n, pn, sn⟩ := ((eventually_gt_atTop 0).and near).exists
  have ad : G.Admits D.m w (3 * η) C (tremble x a {j} n) :=
    ⟨hx.1.mix_one a j stay' n,sn⟩
  have hp : 0 < (tremble x a {j} n j).mass d := by
    simpa [tremble,eq] using blend_pos (x j) (a j) n
  have he : e j = 0 := down.tangent j fun mem => (Morse.mem_free.mp mem).1.ne hw.symm
  have hm := reg.zero_coordinate hs ad down j he d hp
  simp only [tremble,Finset.mem_singleton,↓reduceIte,eq,blend,pointMass,Law.mass_mk,mul_one] at hm
  have pn' : 0 < (n : ℝ) := by exact_mod_cast pn
  field_simp at hm
  exact law_one (mul_left_cancel₀ pn'.ne' (show (n:ℝ) * (x j).mass d = (n:ℝ) * 1 by linarith))

theorem face_protected (hs : s ∈ C) (hx : G.Admits D.m α η C x) (le : α ≤ w)
    (down : Down D η V s w e) (hw : w j = D.lo η s j)
    (strict : ∀ b, ¬ G.Stays C (Function.update x j (pointMass b)) →
      G.ordinary s D.m x j b < D.m s j) (hi : i ≠ j) (d : A s i) :
    0 ≤ (play i x d).mean (reference G D.m (ceiling w η) s j) := by
  obtain ⟨b,hb⟩ := (x j).some_mass
  have st : G.Stays C (Function.update x j (pointMass b)) :=
    Top.hazard_closed (Nested.chance_zero hx.1 j b hb).le
  have fix := reg.safe_unique hs hx le down hw st
  have eq : D.m s j = ceiling w η j := by rw [ceiling,hw,Data.lo,sub_add_cancel]
  have low : (joint x).mean (reference G D.m (ceiling w η) s j) ≤ 0 := by
    unfold reference
    rw [Law.sub,Law.const,← transition_mean]
    exact sub_nonpos.mpr (((transition G x).mono_support fun t ht =>
      sub_le_iff_le_add.mp ((reg.box t (hx.1 t ht) j).1)).trans (Law.const _ _).le)
  refine one_change b x _ (guaranteed (D.floors.converges D.caps) eq) fix ?_ low i hi d
  intro z hz
  have out : ¬ G.Stays C (Function.update x j (pointMass z)) := by
    intro hh
    have he := fix.symm.trans (reg.safe_unique hs hx le down hw hh)
    have h1 := congrArg (fun p : Law (A s j) => p.mass z) he
    simp [pointMass,Law.mass_mk,hz] at h1
  unfold reference
  rw [Law.sub,Law.const]
  exact sub_neg.mpr ((strict _ out).trans_eq eq)

end Region
end

/-! Common lift of both arriving obstruction types. A weak comparison
at the witness extends across the connected tuple, then to the
reference point in its closure. -/
section
variable {U W : S → Set (I → ℝ)}
variable {H R : Finset S} {w e : I → ℝ} {B : Block D η c V H R a w u}
variable {P N : S → Set (I → ℝ)} {q n : S → ℝ}
variable {C : Finset S} {Y : S → Set (I → ℝ)} {x : Mix A s}
variable {α : I → ℝ} {i j : I} {d : A s i}
open Guardian

namespace Phase
variable (F : Phase D η c V a U n w H u W)
include F

theorem no_indifference (h : Completion D η V a U H W Y) (ch : C ⊆ H)
    (reg : Region D η c V C w) (hs : s ∈ C)
    (safe : G.Admits D.m α η C x) (le : α ≤ w)
    (out : ¬ G.Stays C (Function.update x i (pointMass d))) (hv : ∀ t, v t ∈ Y t)
    (protect : ∀ j, i ≠ j → w j = D.lo η s j → ∀ (p : ℝ) (ρ : Law S), 0 < p →
      G.Exit C (Function.update x i (pointMass d)) p ρ → 0 ≤ ρ.mean (offset w v j)) :
    excess G C w v x i d ≠ 0 := by
  intro eq
  obtain ⟨z,_⟩ := (joint x).some_mass
  let f := Function.update z i d
  have he : f i = d := Function.update_self _ _ _
  have outside : ¬ G.Stays C (force x f {i}) := by rwa [force_one,he]
  obtain ⟨K,hK,p,ρ,ex⟩ := safe.1.minimal outside
  have hk : K = {i} := Finset.eq_of_subset_of_card_le hK
    (by rw [Finset.card_singleton]; exact Finset.card_pos.mpr ex.active)
  subst K
  have exit := ex.exit
  rw [force_one,he] at exit
  rw [excess_mean exit] at eq
  have neutral := (mul_eq_zero.mp eq).resolve_left ex.positive.ne'
  have neutral' (j : I) (hj : ({i} : Finset I) = {j}) : ρ.mean (offset w v j) = 0 :=
    (Finset.singleton_inj.mp hj) ▸ neutral
  have low (t : S) (_ : t ∉ C) : G.live V t (v t) < V s w := by
    rw [F.level s (ch hs)]
    by_cases solved : G.Statewise t
    · rw [live,ite_eq_left solved]
      exact F.height
    rw [live,ite_eq_right solved]
    exact (part_subset ((h.tuple t).2 solved) (hv t)).2
  have hu := h.tuple.inputs hv
  have safe' : G.Admits D.m w (3 * η) C x :=
    ⟨safe.1,fun j b => (safe.2 j b).trans (by linarith only [le j,F.land.small.1])⟩
  have neg := ex.negative F.land.potential reg.unsolved reg.box F.land.small.1 F.land.small.2.le hu
    reg.comm hs safe' neutral' low
  let y := fun j => ρ.mean (offset w v j)
  have feas : Morse.Feasible (D.lo η s) (G.high s) w y := by
    intro j
    constructor
    · intro hw
      by_cases hj : i = j
      · subst j; exact neutral.ge
      exact protect j hj hw p ρ ex.positive exit
    intro hw
    refine (ρ.mono (g := fun _ => 0) ?_).trans_eq (ρ.const _)
    intro t
    rw [offset,hw]
    exact sub_nonpos.mpr (((hu.box F.land.small.1.le t) j).2)
  have hp := F.stat s (ch hs) _ feas
  rw [Morse.expand] at hp
  exact neg.not_ge hp

theorem lift (h : Completion D η V a U H W Y) (ch : C ⊆ H)
    (reg : Region D η c V C α) (mins : ∀ t ∈ C, Morse.Minima (Y t) α) (hs : s ∈ C)
    (hx : G.Admits D.m α η C x)
    (weak : ∀ i d, ¬ G.Stays C (Function.update x i (pointMass d)) →
      ∃ v, (∀ t ∉ C, v t ∈ Y t) ∧ excess G C α v x i d ≤ 0)
    (strict : ∀ j, w j = D.lo η s j → ∀ d, ¬ G.Stays C (Function.update x j (pointMass d)) →
      G.ordinary s D.m x j d < D.m s j) : x ∈ eqSet (G.ordinary s u) := by
  have le := (mins s hs).lower w (F.approach h (ch hs))
  have top := reg.at_label le (show w ≤ G.high s from fun i => (F.box (ch hs) i).2)
  obtain ⟨e,down⟩ := F.downslope h (ch hs)
  rw [eqSet_iff]
  intro i d
  have val : G.output u x i = w i :=
    ((transition G x).congr_support (f := fun t => u t i) (g := fun _ => w i)
      (fun t ht => by rw [F.fixed t (ch (hx.1 t ht))])).trans ((transition G x).const _)
  rw [← output_mean,val,← sub_nonpos]
  have eq : G.ordinary s u x i d - w i = excess G C w u x i d := by
    rw [ordinary,← response_mean]
    calc
      _ = (G.response x i d).mean (fun t => u t i - w i) := by rw [Law.sub,Law.const]
      _ = _ := by
        apply Law.congr_support
        intro t _
        by_cases ht : t ∈ C
        · rw [ite_eq_left ht,F.fixed t (ch ht),sub_self]
        rw [ite_eq_right ht]
  rw [eq]
  by_cases st : G.Stays C (Function.update x i (pointMass d))
  · exact (Nested.zero_off (fun t ht => ite_eq_left ht) st).le
  obtain ⟨v,hv,hv'⟩ := weak _ _ st
  let z (t : S) := if t ∈ C then h.tuple.pick t else v t
  have hz : z ∈ Set.univ.pi Y := by
    intro t _
    unfold z
    split
    · exact h.tuple.pick_mem _
    exact hv _ ‹_›
  have hz' : excess G C w z x i d ≤ 0 := by
    refine le_trans (Law.mono _ ?_) hv'
    intro t
    by_cases ht : t ∈ C
    · rw [ite_eq_left ht,ite_eq_left ht]
    rw [ite_eq_right ht,ite_eq_right ht,show z t = v t from ite_eq_right ht]
    exact sub_le_sub_left (le i) _
  have hc : Continuous (fun v => excess G C w v x i d) := by
    unfold excess Law.mean
    apply continuous_finsetSum
    intro t _
    by_cases ht : t ∈ C
    · simp [ht]
      exact continuous_const
    simp only [ht,↓reduceIte]
    fun_prop
  by_contra! hpos
  obtain ⟨r,hr,_,hr'⟩ := h.near F (z := u) (fun t ht => .inl (F.fixed t ht)) (fun _ _ => rfl)
    (hc.continuousAt.eventually (lt_mem_nhds hpos))
  obtain ⟨p,hp,hp'⟩ := h.tuple.preconnected.intermediate_value hz
    (show r ∈ Set.univ.pi Y from fun t _ => hr' t) hc.continuousOn
    (show 0 ∈ Set.Icc (excess G C w z x i d) (excess G C w r x i d) from ⟨hz',le_of_lt hr⟩)
  have hp'' (t) := hp t (Set.mem_univ _)
  refine F.no_indifference h ch top hs hx le st hp'' ?_ hp'
  intro j hj hw p' ρ ppos ex
  exact protected_face ex ppos F.land.small.1 (h.tuple.inputs hp'')
    (fun t ht k => sub_le_iff_le_add.mp (top.box t ht k).1) j rfl
    (top.face_protected hs hx le down hw (strict j hw) hj d)

end Phase
end

end MathEconLib.GameTheory.Stochastic.Game
end
