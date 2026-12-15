/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Topology.BrouwerDegree.Degree
public import MathEconLib.GameTheory.Stochastic.Top.Rows

/-!
# Degree and stability of isolated groups of equilibria

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

open MathEconLib.BrouwerDegree

/-! The equilibrium index of an isolated set of score equilibria.
Use the concrete Brouwer degree of the projected best-response residual.
The selection may be any relatively clopen part of the equilibrium set. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Index
open Filter Topology Discounted
variable {I S : Type} [Fintype I] {A : S → I → Type}
variable [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)] {s : S}
variable {g : Score A s} {T U : Set (Mix A s)} {O V : Set (Space A s)}

open Classical in
/-- Local fixed point index of a set of stage equilibria. -/
def ind (g : Score A s) (T : Set (Mix A s)) : ℝ :=
  if h : ∃ O, Isolates g T O then degree (residual g) h.choose else 0

/-- A common change of baseline for all of a player's actions leaves
the entire projected response map, and hence every local index, unchanged. -/
theorem ind_sub_const {f : Score A s} {w : I → ℝ}
    (h : ∀ x i d, g x i d = f x i d - w i) (T : Set (Mix A s)) :
    ind g T = ind f T := by
  have hn : nash g = nash f := by
    funext x i
    exact project_eq_of_sub_const (c := w i) fun d => by simp [Pi.add_apply,h,add_sub_assoc]
  have he : eqSet g = eqSet f := by ext x; rw [← nash_iff,← nash_iff,hn]
  have ho : Isolates g T = Isolates f T := by
    funext O
    exact propext ⟨fun h => ⟨h.opened,h.bounded,h.inside,he ▸ h.exclude⟩,
      fun h => ⟨h.opened,h.bounded,h.inside,he.symm ▸ h.exclude⟩⟩
  unfold ind residual
  rw [hn,ho]

private theorem degree_empty {n : ℕ} (f : Vec n → Vec n) : degree f ∅ = 0 := by
  have h := additivity f ∅ ∅ ∅ isOpen_empty Bornology.isBounded_empty (by simp)
    isOpen_empty isOpen_empty subset_rfl subset_rfl (Set.disjoint_empty _) (by simp)
  linarith

theorem Isolates.excise (ho : Isolates g T O) (hg : Continuous g)
    (hv : IsOpen V) (hs : V ⊆ O) (hin : ∀ x ∈ T, embed x ∈ V) :
    degree (residual g) O = degree (residual g) V := by
  have eq := additivity (residual g) O V ∅ ho.opened (bounded_box.subset ho.bounded)
    (continuous_residual hg).continuousOn hv isOpen_empty hs (Set.empty_subset _)
    (Set.disjoint_empty _) (by
      rintro z ⟨hz, hn⟩ hzero
      obtain ⟨x, hx, rfl⟩ := (residual_zero g z).mp hzero
      exact hn (Or.inl (hin x (ho.exclude x hx hz))))
  rwa [degree_empty, add_zero] at eq

theorem ind_eq (hg : Continuous g) (ho : Isolates g T O) :
    ind g T = degree (residual g) O := by
  have hex : ∃ V, Isolates g T V := ⟨O, ho⟩
  rw [ind, dite_eq_left hex]
  have hv := hex.choose_spec
  have op := hv.opened.inter ho.opened
  have sub (x) (hx : x ∈ T) := And.intro (hv.inside x hx) (ho.inside x hx)
  exact (hv.excise hg op Set.inter_subset_left sub).trans
    (ho.excise hg op Set.inter_subset_right sub).symm

theorem ind_empty (hg : Continuous g) : ind g ∅ = 0 := by
  have h : Isolates g ∅ ∅ :=
    ⟨isOpen_empty, Set.empty_subset _, by simp, by simp⟩
  rw [ind_eq hg h, degree_empty]

theorem ind_all (hg : Continuous g) : ind g (eqSet g) = 1 := by
  have ho : Isolates g (eqSet g) (box (dim A s)) :=
    ⟨open_box, subset_rfl, fun x _ => embed_mem x, fun _ hx _ => hx⟩
  rw [ind_eq hg ho]
  let F (z : Space A s) := embed (nash g (retract z))
  have hF : Continuous F := continuous_embed.comp
    (continuous_nash (g := fun _ => g) continuous_retract (hg.comp continuous_retract))
  have hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ frontier (box (dim A s)), z - t • F z ≠ 0 := by
    intro t ht z hfront hzero
    rw [sub_eq_zero] at hzero
    rw [open_box.frontier_eq] at hfront
    apply hfront.2
    intro k _
    have eq := congrFun hzero k
    simp only [Pi.smul_apply, smul_eq_mul] at eq
    have bd : 0 ≤ F z k ∧ F z k ≤ 1 := embed_bound _ _
    have h₀ := mul_nonneg ht.1 bd.1
    have h₁ := mul_le_of_le_one_left bd.1 ht.2
    exact ⟨by linarith, by linarith [bd.2]⟩
  have hc : Continuous (fun q : ℝ × Space A s => q.2 - q.1 • F q.2) :=
    continuous_snd.sub (continuous_fst.smul (hF.comp continuous_snd))
  have hh := homotopy (fun t z => z - t • F z) _ open_box bounded_box hc.continuousOn hz
  have hzero : (0 : Space A s) ∈ box (dim A s) :=
    fun _ _ => by simp
  have first := normalization _ 0 open_box bounded_box hzero
  simp only [zero_smul, one_smul] at hh
  exact hh.symm.trans first

theorem eqSet_nonempty (hg : Continuous g) : (eqSet g).Nonempty := by
  by_contra he
  have h := ind_all hg
  rw [Set.not_nonempty_iff_eq_empty.mp he, ind_empty hg] at h
  exact zero_ne_one h

omit [∀ s i, Nonempty (A s i)] in
theorem Isolates.shrink (ho : Isolates g T O) (hv : IsOpen V) (hs : V ⊆ O)
    (hin : ∀ x ∈ T, embed x ∈ V) : Isolates g T V :=
  ⟨hv, hs.trans ho.bounded, hin, fun x hx h => ho.exclude x hx (closure_mono hs h)⟩

omit [∀ s i, Nonempty (A s i)] in
theorem Isolates.remove (ho : Isolates g T O) (hv : Isolates g U V)
    (ht : T ⊆ eqSet g) (hd : Disjoint T U) :
    Isolates g T (O ∩ (closure V)ᶜ) := by
  refine ho.shrink (ho.opened.inter isClosed_closure.isOpen_compl) Set.inter_subset_left ?_
  exact fun x hx => ⟨ho.inside x hx, fun hm => Set.disjoint_left.mp hd hx (hv.exclude x (ht hx) hm)⟩

omit [∀ s i, Nonempty (A s i)] in
theorem Isolates.union (ho : Isolates g T O) (hv : Isolates g U V) :
    Isolates g (T ∪ U) (O ∪ V) := by
  refine ⟨ho.opened.union hv.opened, Set.union_subset ho.bounded hv.bounded, ?_, ?_⟩
  · exact fun x h => Or.imp (ho.inside x) (hv.inside x) h
  · intro x hx hh
    rw [closure_union] at hh
    exact Or.imp (ho.exclude x hx) (hv.exclude x hx) hh

theorem ind_union (hg : Continuous g) (ht : Isolated g T) (hu : Isolated g U)
    (hd : Disjoint T U) : ind g (T ∪ U) = ind g T + ind g U := by
  obtain ⟨O, ho⟩ := exists_isolates ht
  obtain ⟨V, hv⟩ := exists_isolates hu
  have h₁ := ho.remove hv ht.1 hd
  have h₂ := hv.remove ho hu.1 hd.symm
  have both := h₁.union h₂
  rw [ind_eq hg both, ind_eq hg h₁, ind_eq hg h₂]
  refine additivity _ _ _ _ both.opened (bounded_box.subset both.bounded)
    (continuous_residual hg).continuousOn h₁.opened h₂.opened Set.subset_union_left
    Set.subset_union_right (Set.disjoint_left.mpr fun _ a b => a.2 (subset_closure b.1)) ?_
  rintro z ⟨hz, hn⟩ hzero
  obtain ⟨x, hx, rfl⟩ := (residual_zero _ _).mp hzero
  exact hn (both.inside x (both.exclude x hx hz))

theorem Isolates.avoids (ho : Isolates g T O) (z : Space A s) (hz : z ∈ frontier O) :
    residual g z ≠ 0 := by
  intro eq
  obtain ⟨x, hx, rfl⟩ := (residual_zero g z).mp eq
  rw [ho.opened.frontier_eq] at hz
  exact hz.2 (ho.inside x (ho.exclude x hx hz.1))

variable {P : Type} [TopologicalSpace P] {G : P → Score A s}
    {B : P → Set (Mix A s)}

omit [Fintype I] in
theorem equilibrium_graph {F : P → Score A s} (hc : Continuous (fun q : P × Mix A s => F q.1 q.2)) :
    IsClosed {q : P × Mix A s | q.2 ∈ eqSet (F q.1)} := by
  simp_rw [← nash_iff]
  exact isClosed_eq (continuous_nash (g := fun q : P × Mix A s => F q.1)
    continuous_snd hc) continuous_snd

/-- Classify equilibria at a single parameter. If each classification persists
locally on the equilibrium graph, the same isolating open set works for all
nearby admissible parameters. The admissible set need not be connected. -/
theorem ind_local (hg : Continuous (fun q : P × Mix A s => G q.1 q.2))
    (hsub : ∀ p, B p ⊆ eqSet (G p)) {E : P → Prop} {p : P} (hp : E p)
    (he : ∀ x ∈ eqSet (G p), ∀ᶠ q : P × Mix A s in 𝓝 (p,x),
      E q.1 → q.2 ∈ eqSet (G q.1) → (q.2 ∈ B q.1 ↔ x ∈ B p)) :
    Isolated (G p) (B p) ∧ ∀ᶠ q in 𝓝 p, E q → ind (G q) (B q) = ind (G p) (B p) := by
  have slice (p : P) : Continuous (G p) :=
    hg.comp (continuous_const.prodMk continuous_id)
  have iso : Isolated (G p) (B p) := by
    have closed := isClosed_iff_nhds.mp (isClosed_eqSet (slice p))
    have local_eq (x) (hx : x ∈ eqSet (G p)) :=
      (continuous_const.prodMk continuous_id : Continuous (fun y => (p,y))).continuousAt.eventually
        (he x hx)
    refine ⟨hsub p, isClosed_iff_nhds.mpr fun x hx => ?_, isClosed_iff_nhds.mpr fun x hx => ?_⟩
    · have h := closed x (fun U hu => (hx U hu).mono (Set.inter_subset_inter_right _ (hsub p)))
      obtain ⟨y, hy, hy'⟩ := hx _ (local_eq x h)
      exact (hy hp (hsub _ hy')).mp hy'
    · have h := closed x (fun U hu =>
        (hx U hu).mono (Set.inter_subset_inter_right _ Set.sdiff_subset))
      obtain ⟨y, hy, hy'⟩ := hx _ (local_eq x h)
      exact ⟨h, fun hn => hy'.2 ((hy hp hy'.1).mpr hn)⟩
  refine ⟨iso, ?_⟩
  obtain ⟨O, ho⟩ := exists_isolates iso
  have good : ∀ᶠ q in 𝓝 p, ∀ x ∈ (Set.univ : Set (Mix A s)), E q → x ∈ eqSet (G q) →
      (x ∈ B q → embed x ∈ O) ∧ (embed x ∈ closure O → x ∈ B q) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun q x => E q → x ∈ eqSet (G q) →
        (x ∈ B q → embed x ∈ O) ∧ (embed x ∈ closure O → x ∈ B q)) ?_
    intro x _
    by_cases hx : x ∈ eqSet (G p)
    · have ct := (continuous_embed.comp continuous_snd).tendsto (p,x)
      by_cases h : x ∈ B p
      · filter_upwards [he x hx, ct.eventually (ho.opened.mem_nhds (ho.inside x h))]
          with q hq hq' hE hX
        exact ⟨fun _ => hq', fun _ => (hq hE hX).mpr h⟩
      · filter_upwards [he x hx, ct.eventually (isClosed_closure.isOpen_compl.mem_nhds
          (show embed x ∈ (closure O)ᶜ from fun hh => h (ho.exclude x hx hh)))]
          with q hq hq' hE hX
        exact ⟨fun hb => (h ((hq hE hX).mp hb)).elim, fun hh => (hq' hh).elim⟩
    · filter_upwards [(equilibrium_graph hg).isOpen_compl.mem_nhds
        (show (p,x) ∈ _ from hx)] with q hq
      exact fun _ h => (hq h).elim
  have hb := bounded_box.subset ho.bounded
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ frontier O) :=
    isCompact_Icc.prod (MathEconLib.Brouwer.isCompact_frontier_of_isBounded hb)
  let H (q : P) (t : ℝ) (z : Space A s) :=
    residual (G p) z + t • (residual (G q) z - residual (G p) z)
  have hc : Continuous (fun r : P × ℝ × Space A s => H r.1 r.2.1 r.2.2) := by
    have hc₀ : Continuous (fun r : P × ℝ × Space A s => residual (G p) r.2.2) :=
      (continuous_residual (slice p)).comp (continuous_snd.comp continuous_snd)
    exact hc₀.add ((continuous_fst.comp continuous_snd).smul
      (((continuous_family hg).comp (continuous_fst.prodMk
        (continuous_snd.comp continuous_snd))).sub hc₀))
  have stay : ∀ᶠ q in 𝓝 p, ∀ w ∈ Set.Icc (0 : ℝ) 1 ×ˢ frontier O, H q w.1 w.2 ≠ 0 := by
    refine hK.eventually_forall_of_forall_eventually
      (P := fun q w => H q w.1 w.2 ≠ 0) ?_
    intro w hw
    exact hc.continuousAt.eventually_ne (by simpa [H] using ho.avoids _ hw.2)
  filter_upwards [good, stay] with q hq hstay hE
  have hq' : Isolates (G q) (B q) O :=
    ⟨ho.opened, ho.bounded, fun x hx => (hq x (Set.mem_univ _) hE (hsub q hx)).1 hx,
      fun x hx => (hq x (Set.mem_univ _) hE hx).2⟩
  rw [ind_eq (slice q) hq', ind_eq (slice p) ho]
  have eq := homotopy (H q) O ho.opened hb
    (hc.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun t ht z hz => hstay (t,z) ⟨ht,hz⟩)
  simpa only [H, zero_smul, add_zero, one_smul, add_sub_cancel] using eq.symm

/-- For a closed slice it suffices to rule out escape from the slice at its equilibria. -/
theorem ind_slice {F : P → Score A s} {R : Set (Mix A s)} {p : P}
    (hc : Continuous (fun q : P × Mix A s => F q.1 q.2))
    (hr : IsClosed R) (he : ∀ x ∈ eqSet (F p) ∩ R, ∀ᶠ q : P × Mix A s in 𝓝 (p,x),
      q.2 ∈ eqSet (F q.1) → q.2 ∈ R) :
    Isolated (F p) (eqSet (F p) ∩ R) ∧
    ∀ᶠ t in 𝓝 p, ind (F t) (eqSet (F t) ∩ R) = ind (F p) (eqSet (F p) ∩ R) := by
  refine (ind_local (G := F) (B := fun t => eqSet (F t) ∩ R) hc (fun _ => Set.inter_subset_left)
    (E := fun _ => True) (p := p) trivial ?_).imp id (fun hs => hs.mono fun _ ht => ht trivial)
  intro x hx
  by_cases hR : x ∈ R
  · filter_upwards [he x ⟨hx,hR⟩] with q hq _ hq'
    exact iff_of_true ⟨hq',hq hq'⟩ ⟨hx,hR⟩
  filter_upwards [(continuous_snd.tendsto (p,x)).eventually (hr.isOpen_compl.mem_nhds hR)]
    with q hq _ _
  exact iff_of_false (fun h => hq h.2) (fun h => hR h.2)

end MathEconLib.GameTheory.Stochastic.Index
end

open MathEconLib.BrouwerDegree

/-! A rectangle has index one if every equilibrium of the game
restricted to it strictly excludes all outside actions. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Index
open Filter Topology Discounted

variable {I S : Type} [Fintype I] {A : S → I → Type}
variable [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)] {s : S}
variable {g : Score A s} {D : ∀ i, Finset (A s i)}

/-- Mixed profiles supported on the specified action sets. -/
def rectangle (D : ∀ i, Finset (A s i)) : Set (Mix A s) :=
  {x | ∀ i d, 0 < (x i).mass d → d ∈ D i}

omit [Fintype I] [∀ s i, Nonempty (A s i)] in
theorem rectangle_closed (D : ∀ i, Finset (A s i)) : IsClosed (rectangle D) := by
  have eq : rectangle D = ⋂ i, ⋂ d ∉ D i, {x : Mix A s | (x i).mass d ≤ 0} := by
    ext x
    simp only [rectangle, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i d hd => le_of_not_gt fun hh => hd (h i d hh),
      fun h i d hd => by_contra fun hn => hd.not_ge (h i d hn)⟩
  rw [eq]
  exact isClosed_iInter fun i => isClosed_iInter fun d => isClosed_iInter fun _ =>
    isClosed_le ((continuous_mass d).comp (continuous_apply i)) continuous_const

omit [Fintype I] [∀ s i, Nonempty (A s i)] in
/-- A strictly inferior action stays unused at nearby equilibria. -/
theorem eventually_rectangle [Finite I] {P : Type} [TopologicalSpace P]
    {F : P → Score A s} {p : P} {x : Mix A s}
    (hc : Continuous (fun q : P × Mix A s => F q.1 q.2))
    (h : ∀ i d, (∀ b, F p x i b ≤ F p x i d) → d ∈ D i) :
    ∀ᶠ q : P × Mix A s in 𝓝 (p,x), q.2 ∈ eqSet (F q.1) → q.2 ∈ rectangle D := by
  have stay : ∀ᶠ q : P × Mix A s in 𝓝 (p,x),
      ∀ i d, (∀ b, F q.1 q.2 i b ≤ F q.1 q.2 i d) → d ∈ D i := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun d => ?_
    by_cases hd : d ∈ D i
    · exact Eventually.of_forall fun _ _ => hd
    obtain ⟨b,hb⟩ := not_forall.mp (mt (h i d) hd)
    have hi := (continuous_apply i).comp hc
    filter_upwards [((continuous_apply d).comp hi).continuousAt.eventually_lt
      ((continuous_apply b).comp hi).continuousAt (lt_of_not_ge hb)] with q hq hq'
    exact (hq.not_ge (hq' b)).elim
  exact stay.mono fun _ hq he i d hd => hq i d (he i d hd)

/-- Best response inequalities with deviations restricted to the given action sets. -/
def restricted (g : Score A s) (D : ∀ i, Finset (A s i)) (x : Mix A s) : Prop :=
  ∀ i d, 0 < (x i).mass d → ∀ b ∈ D i, g x i b ≤ g x i d

/-- Penalize only outside actions. The restricted game stays fixed. At the
end every equilibrium is internal, so the original rectangle has total index one. -/
theorem ind_rectangle (hg : Continuous g) (hne : ∀ i, (D i).Nonempty)
    (strict : ∀ x ∈ rectangle D, restricted g D x →
      ∀ i d, (∀ b ∈ D i, g x i b ≤ g x i d) → d ∈ D i) :
    Isolated g (eqSet g ∩ rectangle D) ∧ ind g (eqSet g ∩ rectangle D) = 1 := by
  classical
  choose a ha using hne
  let penalty (x : Mix A s) (i) (d : A s i) :=
    if d ∈ D i then (0 : ℝ) else max (g x i d - g x i (a i)) 0 + 1
  let F (t : ℝ) : Score A s := fun x i d => g x i d - max t 0 * penalty x i d
  have hc : Continuous (fun q : ℝ × Mix A s => F q.1 q.2) := by
    refine continuous_pi fun i => continuous_pi fun d => ?_
    have hi := (continuous_apply i).comp (hg.comp (continuous_snd (X := ℝ)))
    refine ((continuous_apply d).comp hi).sub ((continuous_fst.max continuous_const).mul ?_)
    by_cases hd : d ∈ D i <;> simp only [penalty,hd,↓reduceIte]
    · exact continuous_const
    exact ((((continuous_apply d).comp hi).sub
      ((continuous_apply (a i)).comp hi)).max continuous_const).add continuous_const
  have same (t x i d) (hd : d ∈ D i) : F t x i d = g x i d := by simp [F,penalty,hd]
  have keep (t : ℝ) := ind_slice (F := F) (p := t) hc (rectangle_closed D) (by
    rintro x ⟨hx,hm⟩
    refine eventually_rectangle (F := F) hc ?_
    have hr : restricted g D x := fun i d hd b hb => by
      rw [← same t x i b hb, ← same t x i d (hm i d hd)]
      exact hx i d hd b
    intro i d hd
    apply strict x hm hr i d
    intro b hb
    rw [← same t x i b hb]
    refine (hd b).trans (sub_le_self _ (mul_nonneg (le_max_right _ _) ?_))
    unfold penalty
    split <;> positivity)
  have locally : IsLocallyConstant (fun t => ind (F t) (eqSet (F t) ∩ rectangle D)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun t => (keep t).2
  have last : eqSet (F 1) ⊆ rectangle D := by
    intro x hx i d hd
    by_contra hn
    have h := hx i d hd (a i)
    rw [same _ _ _ _ (ha i)] at h
    simp only [F,penalty,hn,↓reduceIte,max_eq_left zero_le_one,one_mul] at h
    linarith only [h,le_max_left (g x i d - g x i (a i)) 0]
  have eq : F 0 = g := by funext x i d; simp [F]
  rw [← eq]
  refine ⟨(keep 0).1, (locally.apply_eq_of_preconnectedSpace 0 1).trans ?_⟩
  rw [Set.inter_eq_self_of_subset_left last]
  exact ind_all (hc.comp (continuous_const.prodMk continuous_id))

theorem rectangle_index (hg : Continuous g) (hne : ∀ i, (D i).Nonempty)
    (hbest : ∀ x ∈ rectangle D, ∀ i d, d ∈ D i ↔ ∀ b, g x i b ≤ g x i d) :
    Isolated g (rectangle D) ∧ ind g (rectangle D) = 1 := by
  have sub : rectangle D ⊆ eqSet g := fun x hx i d hd => (hbest x hx i d).mp (hx i d hd)
  rw [← Set.inter_eq_self_of_subset_right sub]
  refine ind_rectangle hg hne fun x hx _ i d hd => (hbest x hx i d).mpr fun b => ?_
  obtain ⟨a,ha⟩ := hne i
  exact ((hbest x hx i a).mp ha b).trans (hd a ha)

end MathEconLib.GameTheory.Stochastic.Index
end

/-! Persistence under small perturbations. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Index
open Filter Topology Discounted

variable {I S : Type} [Fintype I] {A : S → I → Type}
variable [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)] {s : S}

/-- A nonzero index supplies an equilibrium near the chosen set in each
nearby game. The state and the perturbation can be chosen independently. -/
theorem robust {g : ∀ s, Score A s} {Z : ∀ s, Set (Mix A s)}
    (C : Finset S) (hg : ∀ s ∈ C, Continuous (g s))
    (hz : ∀ s ∈ C, Isolated (g s) (Z s)) (hi : ∀ s ∈ C, ind (g s) (Z s) ≠ 0) :
    Game.Top.Robust C g Z := by
  intro s hs U hu Δ hΔ h0
  obtain ⟨sub, closed, other⟩ := hz s hs
  obtain ⟨V, op, hv, inc⟩ := normal_exists_closure_subset closed
    (isOpen_interior.inter other.isOpen_compl)
    (fun x hx => ⟨mem_interior_iff_mem_nhds.mpr (hu x hx), fun h => h.2 hx⟩)
  let F := fun t => g s + Δ t
  have cont : Continuous (fun q : ℝ × Mix A s => F q.1 q.2) :=
    ((hg s hs).comp continuous_snd).add hΔ
  have eq : F 0 = g s := by simp [F, h0]
  have slice : eqSet (F 0) ∩ closure V = Z s := by
    rw [eq]
    exact Set.Subset.antisymm (fun x h => by_contra fun hn => (inc h.2).2 ⟨h.1, hn⟩)
      (fun x hx => ⟨sub hx, subset_closure (hv hx)⟩)
  have keep := (ind_slice (p := 0) (F := F) cont (R := closure V) isClosed_closure
    (fun x hx => ((continuous_snd.tendsto (0,x)).eventually
      (op.mem_nhds (hv (slice ▸ hx)))).mono fun _ hy _ => subset_closure hy)).2
  rw [slice, eq] at keep
  filter_upwards [keep] with t ht
  obtain ⟨x, hx, hV⟩ := Set.nonempty_iff_ne_empty.mpr (show eqSet (F t) ∩ closure V ≠ ∅ from by
    intro he
    rw [he, ind_empty (g := F t) (cont.comp (continuous_const.prodMk continuous_id))] at ht
    exact hi s hs ht.symm)
  exact ⟨x, interior_subset (inc hV).1, hx⟩

end MathEconLib.GameTheory.Stochastic.Index
end
