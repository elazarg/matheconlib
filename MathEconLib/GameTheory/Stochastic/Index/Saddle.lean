/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Index.SaddleEstimate
public import MathEconLib.GameTheory.Stochastic.Nested.Family

/-!
# Index Saddle Local

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

open MathEconLib.BrouwerDegree

/-! Local continuation on a closed slice. It suffices to exclude escape from
the slice near its original equilibria, jointly in point and parameter. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Index
open Filter Topology Discounted

variable {I S : Type} [Fintype I] {A : S → I → Type}
variable [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)] {s : S}
variable {g : Score A s} {M : ∀ i, Finset (A s i)} {x z : Mix A s}

variable {P : Type} [TopologicalSpace P] {F : P → Score A s}
    {R : Set (Mix A s)} {p : P}

omit [Fintype I] in
theorem equilibrium_graph (hc : Continuous (fun q : P × Mix A s => F q.1 q.2)) :
    IsClosed {q : P × Mix A s | q.2 ∈ eqSet (F q.1)} := by
  simp_rw [← nash_iff]
  exact isClosed_eq (continuous_nash (g := fun q : P × Mix A s => F q.1)
    continuous_snd hc) continuous_snd

theorem ind_slice (hc : Continuous (fun q : P × Mix A s => F q.1 q.2))
    (hr : IsClosed R) (he : ∀ x ∈ eqSet (F p) ∩ R, ∀ᶠ q : P × Mix A s in 𝓝 (p,x),
      q.2 ∈ eqSet (F q.1) → q.2 ∈ R) :
    Isolated (F p) (eqSet (F p) ∩ R) ∧
    ∀ᶠ t in 𝓝 p, ind (F t) (eqSet (F t) ∩ R) = ind (F p) (eqSet (F p) ∩ R) := by
  let bad := {q : P × Mix A s | q.2 ∈ eqSet (F q.1) ∧ q.2 ∉ R}
  have cg := equilibrium_graph hc
  have hb : closure bad ⊆ {q : P × Mix A s | q.2 ∈ eqSet (F q.1)} :=
    closure_minimal (fun _ hx => hx.1) cg
  let Q := {t | ∀ x ∈ R, (t,x) ∉ closure bad}
  have hq : Q ∈ 𝓝 p := by
    refine hr.isCompact.eventually_forall_of_forall_eventually
      (P := fun t x => (t,x) ∉ closure bad) ?_
    intro x hx
    refine isClosed_closure.isOpen_compl.mem_nhds ?_
    intro hh
    obtain ⟨q,hq,hq',hq''⟩ := mem_closure_iff_nhds.mp hh _ (he x ⟨hb hh,hx⟩)
    exact hq'' (hq hq')
  have hp := mem_of_mem_nhds hq
  have cc : Continuous (fun q : Q × Mix A s => (q.1.val,q.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hs : IsClosed {q : Q × Mix A s | q.2 ∈ eqSet (F q.1.val) ∩ R} :=
    (cg.preimage cc).inter (hr.preimage continuous_snd)
  have hd : IsClosed {q : Q × Mix A s |
      q.2 ∈ eqSet (F q.1.val) \ (eqSet (F q.1.val) ∩ R)} := by
    have eq : {q : Q × Mix A s | q.2 ∈ eqSet (F q.1.val) \ (eqSet (F q.1.val) ∩ R)} =
        (fun q : Q × Mix A s => (q.1.val,q.2)) ⁻¹' closure bad := by
      ext q
      exact ⟨fun hx => subset_closure ⟨hx.1,fun hy => hx.2 ⟨hx.1,hy⟩⟩,
        fun hx => ⟨hb hx,fun hy => q.1.property _ hy.2 hx⟩⟩
    rw [eq]
    exact isClosed_closure.preimage cc
  have cp : Continuous (fun x : Mix A s => ((⟨p,hp⟩ : Q),x)) :=
    continuous_const.prodMk continuous_id
  refine ⟨⟨Set.inter_subset_left,hs.preimage cp,hd.preimage cp⟩,?_⟩
  rw [← nhdsWithin_eq_nhds.mpr hq,nhdsWithin_eq_map_subtype_coe hp,eventually_map]
  have hc' := hc.comp cc
  simp only [Function.comp_def] at hc'
  exact ind_locally_constant (G := fun t : Q => F t.val) (B := fun t => eqSet (F t.val) ∩ R)
    hc' (fun _ => Set.inter_subset_left) hs hd ⟨p,hp⟩

/- A fixed point in the rectangle is unique if the internal scores pull
strictly toward the given mixed action. -/
omit [Fintype I] [∀ s i, Nonempty (A s i)] in
theorem pull_unique {δ : ℝ} (hd : 0 < δ) (hz : z ∈ rectangle M)
    (hx : x ∈ rectangle M) (hg : x ∈ eqSet g)
    (h : ∀ i d, d ∈ M i → g x i d = δ * ((z i).mass d - (x i).mass d)) : x = z := by
  funext i
  apply mass_injective
  have le (d) : (x i).mass d ≤ (z i).mass d := by
    by_contra! hgt
    have hp := ((z i).pos d).trans_lt hgt
    have hneg : g x i d < 0 := by
      rw [h i d (hx i d hp)]
      exact mul_neg_of_pos_of_neg hd (sub_neg.mpr hgt)
    have lt : ∑ b, (z i).mass b < ∑ b, (x i).mass b := by
      refine Finset.sum_lt_sum (fun b _ => ?_) ⟨d,Finset.mem_univ _,hgt⟩
      rcases ((z i).pos b).eq_or_lt with he | hb
      · exact he.symm.le.trans ((x i).pos b)
      have hh := (hg i d hp b).trans_lt hneg
      rw [h i b (hz i b hb)] at hh
      exact (sub_neg.mp (neg_of_mul_neg_right hh hd.le)).le
    rw [Law.total,Law.total] at lt
    exact lt_irrefl _ lt
  exact funext fun d => le_antisymm (le d) (le_of_not_gt fun hlt => by
    have lt := Finset.sum_lt_sum (s := Finset.univ) (fun b _ => le b)
      ⟨d,Finset.mem_univ _,hlt⟩
    rw [Law.total,Law.total] at lt
    exact lt_irrefl _ lt)

theorem pull_index (hg : Continuous g) {δ : ℝ} (hd : 0 < δ) (hz : z ∈ rectangle M)
    (h : ∀ x ∈ rectangle M, ∀ i d, d ∈ M i →
      g x i d = δ * ((z i).mass d - (x i).mass d))
    (hneg : ∀ i d, d ∉ M i → g z i d < 0) : ind g (eqSet g ∩ rectangle M) = 1 := by
  classical
  let P := Set.Icc (0 : ℝ) 1
  let p₀ : P := ⟨0,le_rfl,zero_le_one⟩
  let p₁ : P := ⟨1,zero_le_one,le_rfl⟩
  let _ : PreconnectedSpace P := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let k : Score A s := fun x i d =>
    if d ∈ M i then δ * ((z i).mass d - (x i).mass d) else -δ-1
  let F : P → Score A s := fun t x i d => (1-t.val) * g x i d + t.val * k x i d
  have hc : Continuous (fun q : P × Mix A s => F q.1 q.2) := by
    have cp : Continuous (fun q : P × Mix A s => q.1.val) :=
      continuous_subtype_val.comp continuous_fst
    refine continuous_pi fun i => continuous_pi fun d => Continuous.add
      ((continuous_const.sub cp).mul ((continuous_apply d).comp
        ((continuous_apply i).comp (hg.comp continuous_snd)))) (cp.mul ?_)
    change Continuous (fun q : P × Mix A s => k q.2 i d)
    by_cases hm : d ∈ M i <;> simp only [k,hm,↓reduceIte]
    · exact continuous_const.mul (continuous_const.sub ((continuous_mass d).comp
        ((continuous_apply i).comp continuous_snd)))
    exact continuous_const
  have hi (t : P) (x) (hx : x ∈ rectangle M) (i) (d) (hm : d ∈ M i) :
      F t x i d = δ * ((z i).mass d - (x i).mass d) := by
    simp only [F,h _ hx i d hm,k,hm,↓reduceIte]; ring
  have hz0 (t : P) (i) (d) (hm : d ∈ M i) : F t z i d = 0 := by
    simp [hi t z hz i d hm]
  have ho (t : P) (i) (d) (hm : d ∉ M i) : F t z i d < 0 := by
    simp only [F,k,hm,↓reduceIte]
    rcases t.property.2.eq_or_lt with he | ht
    · rw [he]; linarith
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr ht) (hneg i d hm))
      (mul_nonpos_of_nonneg_of_nonpos t.property.1 (by linarith))
  have sub (t) : {z} ⊆ eqSet (F t) := by
    rintro x rfl i d hp b
    rw [hz0 t i d (hz i d hp)]
    by_cases hm : b ∈ M i
    · exact (hz0 _ _ _ hm).le
    exact (ho _ _ _ hm).le
  have eq (t) : eqSet (F t) ∩ rectangle M = {z} := by
    ext x
    exact ⟨fun hx => pull_unique hd hz hx.2 hx.1 (hi _ _ hx.2),
      fun hx => ⟨sub _ hx, (Set.mem_singleton_iff.mp hx).symm ▸ hz⟩⟩
  have other : IsClosed {q : P × Mix A s | q.2 ∈ eqSet (F q.1) \ {z}} := by
    have es : {q : P × Mix A s | q.2 ∈ eqSet (F q.1) \ {z}} =
        {q : P × Mix A s | q.2 ∈ eqSet (F q.1)} ∩
          ⋃ i, ⋃ d ∉ M i, ⋂ b, {q : P × Mix A s | F q.1 q.2 i b ≤ F q.1 q.2 i d} := by
      ext q
      simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iUnion,Set.mem_iInter]
      constructor
      · rintro ⟨hx,hn⟩
        have hno : ¬ ∀ i d, 0 < (q.2 i).mass d → d ∈ M i :=
          fun hh => hn ((eq q.1) ▸ (show q.2 ∈ eqSet (F q.1) ∩ rectangle M from ⟨hx,hh⟩))
        push Not at hno
        obtain ⟨i,d,hp,hm⟩ := hno
        exact ⟨hx,i,d,hm,hx i d hp⟩
      rintro ⟨hx,i,d,hm,hh⟩
      refine ⟨hx,fun he => ?_⟩
      obtain ⟨b,hb⟩ := (z i).some_mass
      have hh' := hh b
      rw [Set.mem_singleton_iff.mp he,hz0 _ _ _ (hz i b hb)] at hh'
      exact (ho _ _ _ hm).not_ge hh'
    rw [es]
    exact (equilibrium_graph hc).inter (isClosed_iUnion_of_finite fun i =>
      isClosed_iUnion_of_finite fun d => isClosed_iUnion_of_finite fun _ =>
        isClosed_iInter fun b => isClosed_le
          ((continuous_apply b).comp ((continuous_apply i).comp hc))
          ((continuous_apply d).comp ((continuous_apply i).comp hc)))
  have he : eqSet (F p₁) = {z} := by
    refine Set.Subset.antisymm ?_ (sub _)
    intro x hx
    rw [← eq p₁]
    refine ⟨hx,fun i d hp => ?_⟩
    obtain ⟨b,hb⟩ := (z i).some_mass
    by_contra hn
    have hh := hx i d hp b
    simp [F,p₁,k,hn,hz _ _ hb] at hh
    have lower := mul_le_mul_of_nonneg_left
      (show (-1:ℝ) ≤ (z i).mass b - (x i).mass b by
        linarith only [(z i).pos b, mass_le_one (x i) b]) hd.le
    linarith
  have hz' : F p₀ = g := by funext x i d; simp [F,p₀]
  rw [← hz',eq,ind_constant (G := F) (B := fun _ => {z}) hc sub
    (isClosed_singleton.preimage continuous_snd) other p₀ p₁,← he]
  exact ind_all (hc.comp (continuous_const.prodMk continuous_id))

end MathEconLib.GameTheory.Stochastic.Index
end

open MathEconLib.BrouwerDegree

/-! Raise the outside scores, optionally adding a pull to the internal
scores of the unique varying player. At a local equilibrium the pull
costs nothing in the comparison with the protective distribution. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Saddle
open Finset Filter Topology Discounted Occupation Index Nested Guardian Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {D : G.Data} {C : Finset S}
variable {m : S → I → ℝ} {M : ∀ i, Finset (A s i)} {x z : Mix A s}
variable {α : I → ℝ} {η : ℝ} {T : Device I S}

/-- Score adjustment selecting the specified rectangle and target mixture. -/
def bonus (M : ∀ i, Finset (A s i)) (z : Mix A s) (p : Bool) : Score A s :=
  fun x i d => if d ∈ M i then
    (if p = true ∧ 1 < (M i).card then (z i).mass d - (x i).mass d else 0)
    else 1

/-- Perturb the scores by a scaled rectangle bonus. -/
def perturb (g : Score A s) (M : ∀ i, Finset (A s i)) (z : Mix A s) (p : Bool)
    (t : ℝ) : Score A s := fun x i d => g x i d + |t| * bonus M z p x i d

/-- Cost assigned to an action relative to a rectangle. -/
def cost (M : ∀ i, Finset (A s i)) (i : I) (t : ℝ) (x : Mix A s) :=
  ∑ d, (x i).mass d * (if d ∈ M i then 0 else -|t|)

variable {g : Score A s} {p : Bool} {t : ℝ}

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem continuous_perturb (hg : Continuous g) :
    Continuous (fun q : ℝ × Mix A s => perturb g M z p q.1 q.2) := by
  refine continuous_pi fun i => continuous_pi fun d => ?_
  have hb : Continuous (fun x => bonus M z p x i d) := by
    unfold bonus
    split
    · split
      · exact continuous_const.sub ((continuous_mass d).comp (continuous_apply i))
      exact continuous_const
    exact continuous_const
  exact ((continuous_apply d).comp ((continuous_apply i).comp (hg.comp continuous_snd))).add
    (continuous_fst.abs.mul (hb.comp continuous_snd))

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem near_best (h : x ∈ eqSet (perturb g M z p t))
    (i : I) (d : A s i) (hd : 0 < (x i).mass d) (e : A s i) :
    g x i e ≤ g x i d + 2 * |t| := by
  have bound (b : A s i) : -1 ≤ bonus M z p x i b ∧ bonus M z p x i b ≤ 1 := by
    unfold bonus
    split
    · split
      · constructor <;> linarith only [(x i).pos b,(z i).pos b,
          mass_le_one (x i) b,mass_le_one (z i) b]
      norm_num
    norm_num
  have hh := h i d hd e
  unfold perturb at hh
  linarith only [hh,mul_le_mul_of_nonneg_left (bound d).2 (abs_nonneg t),
    mul_le_mul_of_nonneg_left (bound e).1 (abs_nonneg t)]

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem comparison (h : x ∈ eqSet (perturb g M z p t))
    (i : I) (q : Law (A s i)) (hq : p = true ∧ 1 < (M i).card → q = z i) :
    q.mean (g x i) + cost M i t x ≤ (x i).mean (g x i) := by
  have hh := (q.mono ((eqSet_iff _ _).mp h i)).trans_eq (q.const _)
  let f := perturb g M z p t x i
  have help : q.mean (g x i) + cost M i t x + (x i).mean f ≤
      (x i).mean (g x i) + q.mean f := by
    simp only [Law.mean,cost,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    dsimp only [f,perturb,bonus]
    by_cases hd : d ∈ M i
    · simp only [hd,↓reduceIte]
      split
      · next hp =>
        rw [hq hp]
        nlinarith only [mul_nonneg (abs_nonneg t)
          (sq_nonneg ((z i).mass d - (x i).mass d))]
      exact le_of_eq (by ring)
    simp only [hd,↓reduceIte]
    nlinarith only [mul_nonneg (q.pos d) (abs_nonneg t)]
  exact le_of_add_le_add_right ((help.trans (add_le_add_right hh _)))

namespace Wall
variable (W : Wall G C s M)
include W

theorem cost_lower (hx : x ∈ rectangle M) (i : I) :
    Lower (𝓝 ((0 : ℝ),x)) (fun q => hazard G C q.2) (fun q => cost M i q.1 q.2) := by
  unfold cost
  refine Lower.sum (fun _ => hazard_nonneg _) _ (F := fun d (q : ℝ × Mix A s) =>
    (q.2 i).mass d * (if d ∈ M i then 0 else -|q.1|)) (fun d _ => ?_)
  by_cases hd : d ∈ M i
  · simp only [hd,↓reduceIte,mul_zero]
    exact Lower.zero (fun _ => hazard_nonneg _)
  simp only [hd,↓reduceIte]
  exact W.small continuous_snd hx hd continuous_fst.abs.neg (by simp)

theorem weighted (h : T.Sound D.m η α C) (hx : x ∈ rectangle M) (hs : s ∈ C)
    (hz : p = true → Allowed G D.m (ceiling α η) s M z) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ q : ℝ × Mix A s in 𝓝 (0,x),
      q.2 ∈ eqSet (perturb (T.score G s) M z p q.1) →
      -ε * hazard G C q.2 ≤ ∑ i, T.w i * (q.2 i).mean (T.score G s q.2 i) := by
  let score (i : I) (q : ℝ × Mix A s) := T.w i * (q.2 i).mean (T.score G s q.2 i)
  let g (q : ℝ × Mix A s) (i : I) :=
    if q.2 ∈ eqSet (perturb (T.score G s) M z p q.1) then score i q else 0
  let l := 𝓝 ((0 : ℝ),x)
  let f (q : ℝ × Mix A s) := hazard G C q.2
  have pos (q) : 0 ≤ f q := hazard_nonneg _
  have hem (i) : Lower l f (fun q => g q i) := by
    by_cases hw : T.w i = 0
    · simp only [g,score,hw,zero_mul,ite_self]
      exact Lower.zero pos
    have wi := lt_of_le_of_ne (h.nonneg i) (Ne.symm hw)
    have hc := W.cost_lower hx i
    by_cases hp : p = true ∧ 1 < (M i).card
    · have hq := (W.compare_allowed h hx (hz hp.1) hs i hp.2 hw).comp
        (continuous_snd.tendsto ((0 : ℝ),x))
      intro ε he
      filter_upwards [((hq.add hc).smul wi) ε he] with q hq'
      unfold g
      split
      · exact hq'.trans (mul_le_mul_of_nonneg_left
          (Saddle.comparison ‹_› i (z i) (fun _ => rfl)) wi.le)
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le) (pos q)
    intro ε he
    filter_upwards [(hc.smul wi) ε he] with q hq
    unfold g
    split
    · next heq =>
      obtain ⟨d,hd⟩ := (D.recur s i).2 (T.tilt G q.2 i)
      have hd' : 0 ≤ T.score G s q.2 i d := by
        apply le_trans _ (h.dominates G q.2 i d)
        apply sub_nonneg.mpr
        exact (h.tight i hw s hs).ge.trans hd
      have hh := Saddle.comparison heq i (pointMass d) (fun hh => (hp hh).elim)
      rw [pointMass_mean] at hh
      exact hq.trans (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_left hd').trans hh) wi.le)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le) (pos q)
  have he := Lower.sum (l := l) pos univ (F := fun i q => g q i) (fun i _ => hem i)
  intro ε hp
  filter_upwards [he ε hp] with q hq hh
  simpa only [g,hh,↓reduceIte,score,f] using hq

end Wall
end MathEconLib.GameTheory.Stochastic.Game.Saddle
end

open MathEconLib.BrouwerDegree

/-! The local zero-exit index at a saddle rectangle. First raise all
outside scores to obtain a strict test. Then pull the varying player's
internal mixture toward an arbitrary prescribed protective distribution. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Saddle
open Finset Filter Topology Discounted Occupation Index Nested Guardian Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {D : G.Data} {C : Finset S}
variable {m : S → I → ℝ} {M : ∀ i, Finset (A s i)} {x z : Mix A s}
variable {α : I → ℝ} {η : ℝ} {T : Device I S}

/-- Every excluded action has strictly negative score. -/
def Strict (T : Device I S) (G : Game A) (s : S) (M : ∀ i, Finset (A s i)) (x : Mix A s) :=
  ∀ i d, d ∉ M i → T.score G s x i d < 0

/-- Local equilibrium set near the designated rectangle. -/
def localSet (T : Device I S) (G : Game A) (s : S) (M : ∀ i, Finset (A s i)) :=
  eqSet (T.score G s) ∩ rectangle M

variable [∀ s i, Nonempty (A s i)]

/-- Index contributed by the local equilibrium set. -/
def localIndex (T : Device I S) (G : Game A) (s : S) (M : ∀ i, Finset (A s i)) :=
  ind (T.score G s) (localSet T G s M)

namespace Wall
variable (W : Wall G C s M)
include W

omit [∀ s i, Nonempty (A s i)] in
theorem local_eq : localSet T G s M = T.Z G C s ∩ rectangle M := by
  ext x
  exact ⟨fun hx => ⟨⟨hx.1,hazard_zero (W.stays hx.2)⟩,hx.2⟩,fun hx => ⟨hx.1.1,hx.2⟩⟩

theorem stability (h : T.Sound D.m η α C) (loss : T.Loss G C s) (hs : s ∈ C)
    (p : Bool) (z : Mix A s) (hz : p = true → Allowed G D.m (ceiling α η) s M z) :
    Isolated (T.score G s) (localSet T G s M) ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), ind (perturb (T.score G s) M z p t)
      (eqSet (perturb (T.score G s) M z p t) ∩ rectangle M) = localIndex T G s M := by
  let f := perturb (T.score G s) M z p
  have zero : f 0 = T.score G s := by funext x i d; simp [f,perturb]
  have hc : Continuous (fun q : ℝ × Mix A s => f q.1 q.2) :=
    continuous_perturb (T.continuous_score G s)
  have he : ∀ x ∈ eqSet (f 0) ∩ rectangle M, ∀ᶠ q : ℝ × Mix A s in 𝓝 (0,x),
      q.2 ∈ eqSet (f q.1) → q.2 ∈ rectangle M := by
    intro x hx
    rw [zero] at hx
    have hz' : x ∈ T.Z G C s := ⟨hx.1,hazard_zero (W.stays hx.2)⟩
    obtain ⟨b,ξ,hb,hξ,hlo⟩ := loss
    have hsmall : ∀ᶠ q : ℝ × Mix A s in 𝓝 (0,x), 2 * |q.1| < ξ :=
      (continuous_const.mul continuous_fst.abs).continuousAt.eventually
        (gt_mem_nhds (show (2:ℝ) * |((0,x) : ℝ × Mix A s).1| < ξ by simpa))
    filter_upwards [hsmall,W.weighted h hx.2 hs hz _ (half_pos hb),
      continuous_snd.continuousAt.eventually (hlo x hz'),
      continuous_snd.continuousAt.eventually (W.confined hx.2)] with q hξ' hw hl hc' hq
    have hle := hl (fun i d hp e => (near_best hq i d hp e).trans
      (add_le_add_right hξ'.le _))
    exact hc' (le_antisymm (by nlinarith only [(hw hq).trans hle,hb]) (hazard_nonneg _))
  have hr := ind_slice hc (rectangle_closed M) he
  rw [zero] at hr
  exact hr

theorem first (h : T.Sound D.m η α C) (loss : T.Loss G C s) (hs : s ∈ C)
    (hn : localIndex T G s M ≠ 0) : ∃ x ∈ rectangle M, Saddle.Strict T G s M x := by
  have he : (localSet T G s M).Nonempty := by
    by_contra hem
    exact hn (by rw [localIndex,Set.not_nonempty_iff_eq_empty.mp hem,
      ind_empty (T.continuous_score G s)])
  obtain ⟨z,_⟩ := he
  obtain ⟨t,ht,hi⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((W.stability h loss hs false z (by simp)).2.filter_mono nhdsWithin_le_nhds)).exists
  have cp : Continuous (fun x : Mix A s => (t,x)) := continuous_const.prodMk continuous_id
  have hc := (continuous_perturb (M := M) (z := z) (p := false)
    (T.continuous_score G s)).comp cp
  simp only [Function.comp_def] at hc
  have ne : (eqSet (perturb (T.score G s) M z false t) ∩ rectangle M).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty.mp hem,ind_empty hc] at hi
    exact hn hi.symm
  obtain ⟨x,hx,hM⟩ := ne
  refine ⟨x,hM,fun i d hd => ?_⟩
  obtain ⟨b,hb⟩ := (x i).some_mass
  have hh := hx i b hb d
  simp [perturb,bonus,hM i b hb,hd,W.internal h hM i b (hM i b hb),abs_of_pos ht] at hh
  linarith

theorem exists_allowed (h : T.Sound D.m η α C) (loss : T.Loss G C s) (hs : s ∈ C)
    (hm : Top.Converges G D.m) (box : ∀ t ∈ C, ∀ i, D.m t i ≤ ceiling α η i)
    (hn : localIndex T G s M ≠ 0) : ∃ z, Allowed G D.m (ceiling α η) s M z := by
  obtain ⟨x,hx,hstrict⟩ := W.first h loss hs hn
  have cont : Contact G D.m (ceiling α η) C s M := by
    refine ⟨box,W.unique,W.stay,x,hx,fun i d hd => ?_⟩
    have hh := (h.dominates G x i d).trans_lt (hstrict i d hd)
    rw [h.untilted (W.stays hx) i] at hh
    unfold reference
    rw [Law.sub,Law.const]
    exact hh
  by_cases hk : ∃ k, 1 < (M k).card ∧ D.m s k = ceiling α η k
  · obtain ⟨k,hk,ht⟩ := hk
    have ctrl : Controls M k := fun j hj hh => hj (W.unique j k hh hk)
    obtain ⟨a,ha⟩ := (joint x).some_mass
    have hm' : ∀ i, a i ∈ M i := fun i => hx _ _ (supported_coord ha i)
    obtain ⟨y,hy,hp⟩ := cont.protect hm ctrl hm' ht
    have hy' : y ∈ rectangle M := fun i d hd => (mem_filter.mp (hy i d hd)).1
    refine ⟨y,hy',fun j hj _ => ?_⟩
    obtain rfl := W.unique j k hj hk
    unfold Protect at hp
    rwa [ctrl.baseline_eq hm' hy',neg_zero] at hp
  exact ⟨x,hx,fun k h1 h2 => (hk ⟨k,h1,h2⟩).elim⟩

omit W [Fintype I] [DecidableEq I] [Fintype S] [∀ s i, Nonempty (A s i)] in
theorem single_mass {i : I} (hx : x ∈ rectangle M) (hz : z ∈ rectangle M)
    (hi : ¬ 1 < (M i).card) (d : A s i) : (x i).mass d = (z i).mass d := by
  obtain ⟨b,hb⟩ := (x i).some_mass
  have he (y : Mix A s) (hy : y ∈ rectangle M) :
      (y i).mean (fun e => if e = d then (1:ℝ) else 0) = (if b = d then 1 else 0) := by
    refine ((y i).congr_support (g := fun _ => if b = d then (1:ℝ) else 0) ?_).trans (Law.const _ _)
    intro e hp
    have eq : e = b := by_contra fun hn =>
      hi (Finset.one_lt_card.mpr ⟨_,hy i e hp,_,hx i b hb,hn⟩)
    rw [eq]
  simpa [Law.mean] using (he _ hx).trans (he _ hz).symm

theorem classify (h : T.Sound D.m η α C) (loss : T.Loss G C s) (hs : s ∈ C)
    (hz : Allowed G D.m (ceiling α η) s M z) :
    localIndex T G s M = if Saddle.Strict T G s M z then 1 else 0 := by
  let f := perturb (T.score G s) M z true
  have hc : Continuous (fun q : ℝ × Mix A s => f q.1 q.2) :=
    continuous_perturb (T.continuous_score G s)
  have hc' (t) : Continuous (f t) := by
    have cp : Continuous (fun x : Mix A s => (t,x)) := continuous_const.prodMk continuous_id
    have hr := hc.comp cp
    simp only [Function.comp_def] at hr
    exact hr
  have hi (t : ℝ) (x) (hx : x ∈ rectangle M) (i) (d) (hd : d ∈ M i) :
      f t x i d = |t| * ((z i).mass d - (x i).mass d) := by
    by_cases hcard : 1 < (M i).card
    · simp [f,perturb,bonus,hd,hcard,W.internal h hx i d hd]
    simp [f,perturb,bonus,hd,hcard,W.internal h hx i d hd,single_mass hx hz.1 hcard d]
  have hidx : ∀ᶠ t in 𝓝[>] (0 : ℝ), ind (f t) (eqSet (f t) ∩ rectangle M) = localIndex T G s M :=
    (W.stability h loss hs true z (fun _ => hz)).2.filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  split
  · next ht =>
    have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i d, d ∉ M i → f t z i d < 0 := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun d => eventually_all.mpr fun hd => ?_
      have hg : Continuous (fun t => f t z i d) :=
        (continuous_apply d).comp ((continuous_apply i).comp
          (hc.comp (continuous_id.prodMk continuous_const)))
      have zero : f 0 z i d < 0 := by simpa [f,perturb] using ht i d hd
      exact (hg.continuousAt.eventually (gt_mem_nhds zero)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t,ht,he,hsmall⟩ := (hpos.and (hidx.and he)).exists
    rw [← he]
    exact pull_index (hc' t) (abs_pos.mpr ht.ne') hz.1 (hi t) hsmall
  next hn =>
    obtain ⟨t,ht,he⟩ := (hpos.and hidx).exists
    have hem : eqSet (f t) ∩ rectangle M = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx,hm⟩
      obtain rfl := pull_unique (abs_pos.mpr ht.ne') hz.1 hm hx (hi t _ hm)
      apply hn
      intro i d hd
      obtain ⟨b,hb⟩ := (x i).some_mass
      have hh := hx i b hb d
      rw [hi t x hm i b (hm _ _ hb)] at hh
      simp only [f,perturb,bonus,hd,↓reduceIte,mul_one,sub_self,mul_zero] at hh
      linarith only [hh,abs_pos.mpr ht.ne']
    rw [← he,hem,ind_empty (hc' t)]

theorem index (h : T.Sound D.m η α C) (loss : T.Loss G C s) (hs : s ∈ C)
    (hm : Top.Converges G D.m) (box : ∀ t ∈ C, ∀ i, D.m t i ≤ ceiling α η i) :
    localIndex T G s M = 0 ∨
      localIndex T G s M = 1 ∧ (∃ z, Allowed G D.m (ceiling α η) s M z) ∧
        ∀ z, Allowed G D.m (ceiling α η) s M z → Saddle.Strict T G s M z := by
  by_cases hn : localIndex T G s M = 0
  · exact Or.inl hn
  obtain ⟨z,hz⟩ := W.exists_allowed h loss hs hm box hn
  have he (y) (hy : Allowed G D.m (ceiling α η) s M y) : Saddle.Strict T G s M y := by
    by_contra hh
    exact hn (by rw [W.classify h loss hs hy,ite_eq_right hh])
  exact Or.inr ⟨by rw [W.classify h loss hs hz,ite_eq_left (he _ hz)],⟨z,hz⟩,he⟩

end Wall
end MathEconLib.GameTheory.Stochastic.Game.Saddle
end

open MathEconLib.BrouwerDegree

/-! Add the disjoint local saddle indices. With a fixed finite collection
of rectangles, the sets contributing one can be held fixed on a cofinal
set of cutoffs, hence the tests have simultaneous strict witnesses. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Saddle
open Finset Filter Topology Discounted Occupation Index Nested Guardian Game.Top

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {D : G.Data} {C : Finset S}
variable {m : S → I → ℝ} {M : ∀ i, Finset (A s i)} {x z : Mix A s}
variable {α : I → ℝ} {η : ℝ} {T : Device I S}

variable [∀ s i, Nonempty (A s i)]
variable {J : Finset (∀ i, Finset (A s i))}

/-- Local pieces of the equilibrium set for the index calculation. -/
def pieces (T : Device I S) (G : Game A) (s : S) (J : Finset (∀ i, Finset (A s i))) :
    Set (Mix A s) := {x | ∃ M ∈ J, x ∈ localSet T G s M}

theorem partition (h : T.Sound D.m η α C) (loss : T.Loss G C s) (hs : s ∈ C)
    (hw : ∀ M ∈ J, Wall G C s M)
    (hd : ∀ M ∈ J, ∀ N ∈ J, M ≠ N → Disjoint (rectangle M) (rectangle N)) :
    Isolated (T.score G s) (pieces T G s J) ∧
    ind (T.score G s) (pieces T G s J) = ∑ M ∈ J, localIndex T G s M := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    have eq : pieces T G s ∅ = ∅ := by ext x; simp [pieces]
    rw [eq,ind_empty (T.continuous_score G s)]
    exact ⟨⟨Set.empty_subset _,isClosed_empty,
      by simpa using isClosed_eqSet (T.continuous_score G s)⟩,by simp⟩
  | @insert M J hm ih =>
    have hi := Finset.mem_insert_self M J
    have hj : J ⊆ insert M J := Finset.subset_insert M J
    obtain ⟨h₁,h₂⟩ := ih (fun _ hm => hw _ (hj hm))
      (fun A ha N hn => hd _ (hj ha) _ (hj hn))
    have hc : Isolated (T.score G s) (localSet T G s M) := by
      obtain ⟨x,_⟩ := (Index.eqSet_nonempty (T.continuous_score G s))
      exact ((hw _ hi).stability h loss hs false x (by simp)).1
    have dis : Disjoint (localSet T G s M) (pieces T G s J) := by
      refine Set.disjoint_left.mpr ?_
      rintro x hx ⟨N,hn,hy⟩
      exact Set.disjoint_left.mp (hd M hi N (hj hn) (fun he => hm (he.symm ▸ hn))) hx.2 hy.2
    have eq : pieces T G s (insert M J) = localSet T G s M ∪ pieces T G s J := by
      ext x
      simp [pieces]
    rw [eq,ind_union (T.continuous_score G s) hc h₁ dis,h₂,Finset.sum_insert hm]
    refine ⟨⟨Set.union_subset hc.1 h₁.1,hc.2.1.union h₁.2.1,?_⟩,rfl⟩
    rw [show eqSet (T.score G s) \ (localSet T G s M ∪ pieces T G s J) =
      (eqSet (T.score G s) \ localSet T G s M) ∩ (eqSet (T.score G s) \ pieces T G s J) by
        ext x; simp; tauto]
    exact hc.2.2.inter h₁.2.2

theorem count (h : T.Sound D.m η α C) (loss : T.Loss G C s) (hs : s ∈ C)
    (hm : Top.Converges G D.m) (box : ∀ t ∈ C, ∀ i, D.m t i ≤ ceiling α η i)
    (hw : ∀ M ∈ J, Wall G C s M)
    (hd : ∀ M ∈ J, ∀ N ∈ J, M ≠ N → Disjoint (rectangle M) (rectangle N))
    (cover : ∀ x ∈ T.Z G C s, ∃ M ∈ J, x ∈ rectangle M) :
    ∃ K ⊆ J, T.number G C s = (K.card : ℝ) ∧ ∀ M ∈ K,
      (∃ z, Allowed G D.m (ceiling α η) s M z) ∧
        ∀ z, Allowed G D.m (ceiling α η) s M z → Saddle.Strict T G s M z := by
  have eq : T.Z G C s = pieces T G s J := by
    ext x
    constructor
    · intro hx
      obtain ⟨M,hm,hM⟩ := cover x hx
      exact ⟨M,hm,hx.1,hM⟩
    rintro ⟨M,hM,hx⟩
    exact ⟨hx.1,hazard_zero ((hw M hM).stays hx.2)⟩
  let K := J.filter fun M => localIndex T G s M ≠ 0
  have valid (M) (hM : M ∈ K) := ((hw M (mem_filter.mp hM).1).index h loss hs hm box).resolve_left
    (mem_filter.mp hM).2
  refine ⟨K,filter_subset _ _,?_,fun M hM => (valid M hM).2⟩
  rw [Device.number,eq,(partition h loss hs hw hd).2]
  calc
    _ = ∑ M ∈ K, localIndex T G s M :=
      (Finset.sum_subset (filter_subset _ _) fun M hM hnot => by_contra fun hn =>
        hnot (mem_filter.mpr ⟨hM,hn⟩)).symm
    _ = ∑ _M ∈ K, (1:ℝ) := Finset.sum_congr rfl fun M hM => (valid M hM).1
    _ = _ := by simp

end MathEconLib.GameTheory.Stochastic.Game.Saddle
end
