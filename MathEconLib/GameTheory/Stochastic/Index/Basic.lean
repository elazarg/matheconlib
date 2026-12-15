/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Topology.BrouwerDegree.Product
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

theorem ind_locally_constant (hg : Continuous (fun q : P × Mix A s => G q.1 q.2))
    (hsub : ∀ p, B p ⊆ eqSet (G p))
    (hs : IsClosed {q : P × Mix A s | q.2 ∈ B q.1})
    (hd : IsClosed {q : P × Mix A s | q.2 ∈ eqSet (G q.1) \ B q.1}) (p : P) :
    ∀ᶠ q in 𝓝 p, ind (G q) (B q) = ind (G p) (B p) := by
  have slice (p : P) : Continuous (G p) :=
    hg.comp (continuous_const.prodMk continuous_id)
  have iso : Isolated (G p) (B p) :=
    ⟨hsub p, hs.preimage (continuous_const.prodMk continuous_id),
      hd.preimage (continuous_const.prodMk continuous_id)⟩
  obtain ⟨O, ho⟩ := exists_isolates iso
  let bad : Set (P × Mix A s) :=
    ({q | q.2 ∈ B q.1} ∩ (fun q => embed q.2) ⁻¹' Oᶜ) ∪
    ({q | q.2 ∈ eqSet (G q.1) \ B q.1} ∩ (fun q => embed q.2) ⁻¹' closure O)
  have cb : IsClosed bad := (hs.inter (ho.opened.isClosed_compl.preimage
    (continuous_embed.comp continuous_snd))).union (hd.inter (isClosed_closure.preimage
      (continuous_embed.comp continuous_snd)))
  have good : ∀ᶠ q in 𝓝 p, ∀ x ∈ (Set.univ : Set (Mix A s)), (q,x) ∉ bad := by
    refine isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun q x => (q,x) ∉ bad) ?_
    intro x _
    refine cb.isOpen_compl.mem_nhds ?_
    rintro (⟨hx, hno⟩ | ⟨⟨hx, hn⟩, hcl⟩)
    · exact hno (ho.inside x hx)
    · exact hn (ho.exclude x hx hcl)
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
  filter_upwards [good, stay] with q hq hstay
  have hq' : Isolates (G q) (B q) O := by
    refine ⟨ho.opened, ho.bounded, fun x hx => ?_, fun x hx hcl => ?_⟩
    · by_contra hn
      exact hq x (Set.mem_univ _) (Or.inl ⟨hx, hn⟩)
    · by_contra hn
      exact hq x (Set.mem_univ _) (Or.inr ⟨⟨hx, hn⟩, hcl⟩)
  rw [ind_eq (slice q) hq', ind_eq (slice p) ho]
  have eq := homotopy (H q) O ho.opened hb
    (hc.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun t ht z hz => hstay (t,z) ⟨ht,hz⟩)
  simpa only [H, zero_smul, add_zero, one_smul, add_sub_cancel] using eq.symm

/-- Continuation for any connected parameter space, with a clopen
partition of the graph of equilibria. No path or differentiability is required. -/
theorem ind_constant [PreconnectedSpace P]
    (hg : Continuous (fun q : P × Mix A s => G q.1 q.2))
    (hsub : ∀ p, B p ⊆ eqSet (G p))
    (hs : IsClosed {q : P × Mix A s | q.2 ∈ B q.1})
    (hd : IsClosed {q : P × Mix A s | q.2 ∈ eqSet (G q.1) \ B q.1}) (p q : P) :
    ind (G p) (B p) = ind (G q) (B q) :=
  ((IsLocallyConstant.iff_eventually_eq (fun t => ind (G t) (B t))).2
    (ind_locally_constant hg hsub hs hd)).apply_eq_of_preconnectedSpace p q

end MathEconLib.GameTheory.Stochastic.Index
end

open MathEconLib.BrouwerDegree

/-! A rectangle on which the best-response sets are constant has index one.
Linear interpolation to constant scores preserves the rectangle. Every equilibrium
outside it admits an outside best response, a closed obstruction along the homotopy. -/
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

theorem rectangle_complement {P : Type} [TopologicalSpace P] {F : P → Score A s}
    (hc : Continuous (fun q : P × Mix A s => F q.1 q.2))
    (hbest : ∀ p x, x ∈ rectangle D → ∀ i d, (∀ b, F p x i b ≤ F p x i d) → d ∈ D i) :
    IsClosed {q : P × Mix A s | q.2 ∈ eqSet (F q.1) \ rectangle D} := by
  have eq : {q : P × Mix A s | q.2 ∈ eqSet (F q.1) \ rectangle D} =
      {q : P × Mix A s | nash (F q.1) q.2 = q.2} ∩
        ⋃ i, ⋃ d ∉ D i, ⋂ b, {q : P × Mix A s | F q.1 q.2 i b ≤ F q.1 q.2 i d} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, nash_iff]
    constructor
    · rintro ⟨hx, hn⟩
      change ¬ ∀ i d, 0 < (q.2 i).mass d → d ∈ D i at hn
      push Not at hn
      obtain ⟨i,d,hd,hn⟩ := hn
      exact ⟨hx, i,d,hn,hx i d hd⟩
    rintro ⟨hx, i,d,hn,hd⟩
    exact ⟨hx, fun hr => hn (hbest _ _ hr i d hd)⟩
  rw [eq]
  refine (isClosed_eq (continuous_nash (g := fun q : P × Mix A s => F q.1)
    continuous_snd hc) continuous_snd).inter ?_
  exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun d =>
    isClosed_iUnion_of_finite fun _ => isClosed_iInter fun b =>
      isClosed_le ((continuous_apply b).comp ((continuous_apply i).comp hc))
        ((continuous_apply d).comp ((continuous_apply i).comp hc))

theorem rectangle_index (hg : Continuous g) (hne : ∀ i, (D i).Nonempty)
    (hbest : ∀ x ∈ rectangle D, ∀ i d, d ∈ D i ↔ ∀ b, g x i b ≤ g x i d) :
    Isolated g (rectangle D) ∧ ind g (rectangle D) = 1 := by
  classical
  let P := Set.Icc (0 : ℝ) 1
  let p₀ : P := ⟨0,⟨le_rfl,zero_le_one⟩⟩
  let p₁ : P := ⟨1,⟨zero_le_one,le_rfl⟩⟩
  let _ : PreconnectedSpace P := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let k (i : I) (d : A s i) : ℝ := if d ∈ D i then 1 else 0
  let F : P → Score A s := fun p x i d => (1-p.val) * g x i d + p.val * k i d
  have hc : Continuous (fun q : P × Mix A s => F q.1 q.2) := by
    have cp : Continuous (fun q : P × Mix A s => q.1.val) :=
      continuous_subtype_val.comp continuous_fst
    exact continuous_pi fun i => continuous_pi fun d =>
      ((continuous_const.sub cp).mul ((continuous_apply d).comp
        ((continuous_apply i).comp (hg.comp continuous_snd)))).add (cp.mul continuous_const)
  have he (p : P) : rectangle D ⊆ eqSet (F p) := by
    intro x hx i d hd b
    have hd' := hx i d hd
    exact add_le_add (mul_le_mul_of_nonneg_left ((hbest x hx i d).mp hd' b)
      (sub_nonneg.mpr p.property.2)) (mul_le_mul_of_nonneg_left
        (show k i b ≤ k i d by simp only [k, ite_eq_left hd']; split <;> norm_num) p.property.1)
  have hclosed : IsClosed {q : P × Mix A s | q.2 ∈ eqSet (F q.1) \ rectangle D} := by
    apply rectangle_complement hc
    intro p x hx i d hd
    by_contra hn
    obtain ⟨b,hb⟩ := hne i
    have lt : g x i d < g x i b := by
      by_contra! h
      exact hn ((hbest x hx i d).mpr (fun e => ((hbest x hx i b).mp hb e).trans h))
    have bad := hd b
    simp only [F, k, ite_eq_left hb, ite_eq_right hn, mul_one, mul_zero] at bad
    rcases p.property.2.eq_or_lt with h | h
    · rw [h] at bad
      linarith
    have hlt := mul_lt_mul_of_pos_left lt (sub_pos.mpr h)
    linarith only [bad,hlt,p.property.1]
  have atZero : F p₀ = g := by funext x i d; simp [F,p₀]
  have atOne : eqSet (F p₁) = rectangle D := by
    refine Set.Subset.antisymm ?_ (he _)
    intro x hx i d hd
    obtain ⟨b,hb⟩ := hne i
    by_contra hn
    have hh := hx i d hd b
    norm_num [F,p₁,k,hb,hn] at hh
  rw [← atZero]
  refine ⟨⟨he _,rectangle_closed D, ?_⟩, ?_⟩
  · have cp : Continuous (fun x : Mix A s => (p₀,x)) := continuous_const.prodMk continuous_id
    exact hclosed.preimage cp
  · rw [ind_constant (G := F) (B := fun _ => rectangle D) hc he
      ((rectangle_closed D).preimage continuous_snd) hclosed p₀ p₁, ← atOne]
    exact ind_all (hc.comp (continuous_const.prodMk continuous_id))

end MathEconLib.GameTheory.Stochastic.Index
end

open MathEconLib.BrouwerDegree

/-! Simultaneous perturbation of isolated score equilibria. Each local
index is computed in the original player-action space. The perturbed
scores may depend on the entire table of independent mixed actions. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Index
open Filter Topology Discounted

variable {I S : Type} [Fintype I] {A : S → I → Type}
variable [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)] {s : S}

/-- Score function with an action-dependent perturbation. -/
def shift (g : Score A s) (b : ∀ i, A s i → ℝ) : Score A s :=
  fun x => g x + b

/-- Uniform in the original profile, via compactness of the product of
the mixed-action simplexes. -/
theorem nash_stable {g : Score A s} (hg : Continuous g) {r : ℝ} (hr : 0 < r) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : Mix A s, ∀ b : ∀ i, A s i → ℝ,
      (∀ i d, |b i d| ≤ η) →
      ‖embed (nash (shift g b) x) - embed (nash g x)‖ < r := by
  let B := ∀ i, A s i → ℝ
  let F (p : B × Mix A s) := embed (nash (shift g p.1) p.2) - embed (nash g p.2)
  have hc : Continuous F :=
    (continuous_embed.comp (continuous_nash (g := fun p : B × Mix A s => shift g p.1)
      continuous_snd ((hg.comp continuous_snd).add continuous_fst))).sub
      (continuous_embed.comp (continuous_nash (g := fun _ => g)
        continuous_snd (hg.comp continuous_snd)))
  have he : ∀ᶠ b : B in 𝓝 0, ∀ x ∈ (Set.univ : Set (Mix A s)), ‖F (b,x)‖ < r := by
    refine isCompact_univ.eventually_forall_of_forall_eventually (P := fun b x => ‖F (b,x)‖ < r) ?_
    intro x _
    have eq : shift g 0 = g := by funext x; exact add_zero _
    exact hc.norm.continuousAt.eventually (gt_mem_nhds (by simpa [F, eq] using hr))
  obtain ⟨δ, hp, ok⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ / 2, half_pos hp, fun x b hb => ok (y := b) ?_ x (Set.mem_univ _)⟩
  rw [dist_zero_right]
  exact (pi_norm_lt_iff hp).mpr fun i => (pi_norm_lt_iff hp).mpr fun d => by
    rw [Real.norm_eq_abs]
    exact (hb i d).trans_lt (half_lt_self hp)

theorem isolate_inside {g : Score A s} {Z U : Set (Mix A s)}
    (hz : Isolated g Z) (hu : ∀ x ∈ Z, U ∈ 𝓝 x) :
    ∃ O, Isolates g Z O ∧ ∀ z ∈ O, retract z ∈ U := by
  obtain ⟨O, ho⟩ := exists_isolates hz
  let V := O ∩ retract ⁻¹' interior U
  have inside (x) (hx : x ∈ Z) : embed x ∈ V := by
    refine ⟨ho.inside x hx, ?_⟩
    rw [Set.mem_preimage, retract_embed]
    exact mem_interior_iff_mem_nhds.mpr (hu x hx)
  exact ⟨V, ho.shrink (ho.opened.inter (isOpen_interior.preimage continuous_retract))
    Set.inter_subset_left inside, fun _ h => interior_subset h.2⟩

variable [Fintype S] {g : ∀ s, Score A s} {Z : ∀ s, Set (Mix A s)}

/-- Convert a table of ambient vectors into mixed actions at every state. -/
def table (z : ∀ s, Space A s) : ∀ s, Mix A s := fun s => retract (z s)

omit [Fintype S] in
private theorem continuous_table : Continuous (table (A := A)) :=
  continuous_pi fun s => continuous_retract.comp (continuous_apply s)

omit [Fintype S] in
private theorem continuous_shift_residual {s : S} {g : Score A s}
    {B : Type} [TopologicalSpace B] {z : B → Space A s} {b : B → ∀ i, A s i → ℝ}
    (hg : Continuous g) (hz : Continuous z) (hb : Continuous b) :
    Continuous (fun t => residual (shift g (b t)) (z t)) := by
  have hn := continuous_nash (g := fun t => shift g (b t))
    (x := fun t => retract (z t)) (continuous_retract.comp hz)
    ((hg.comp (continuous_retract.comp hz)).add hb)
  exact hz.sub (continuous_embed.comp hn)

private theorem robust_all (hg : ∀ s, Continuous (g s)) (hz : ∀ s, Isolated (g s) (Z s))
    (hi : ∀ s, ind (g s) (Z s) ≠ 0)
    (U : ∀ s, Set (Mix A s)) (hu : ∀ s, ∀ x ∈ Z s, U s ∈ 𝓝 x) :
    ∃ η : ℝ, 0 < η ∧ ∀ Δ : (∀ s, Mix A s) → ∀ s i, A s i → ℝ,
      (∀ s i d, Continuous (fun X => Δ X s i d)) →
      (∀ X s i d, |Δ X s i d| ≤ η) →
      ∃ X : ∀ s, Mix A s, ∀ s, X s ∈ U s ∧
        ∀ i, Best (X s i) (fun d => g s (X s) i d + Δ X s i d) := by
  choose O ho hin using fun s => isolate_inside (hz s) (hu s)
  let f (s : S) := residual (g s)
  have nonzero (s : S) : degree (f s) (O s) ≠ 0 := (ind_eq (hg s) (ho s)) ▸ hi s
  obtain ⟨r, hr, stable⟩ := product_stable (d := dim A) (f := f) (O := O)
    (fun s => continuous_residual (hg s)) (fun s => (ho s).opened)
    (fun s => bounded_box.subset (ho s).bounded) (fun s => (ho s).avoids) nonzero
  choose δ hp close using fun s => nash_stable (hg s) hr
  have tail : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ s, η ≤ δ s := by
    refine eventually_all.mpr fun s => ?_
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (hp s))] with η hη
    exact le_of_lt hη
  obtain ⟨η, le, pe⟩ := (tail.and self_mem_nhdsWithin).exists
  refine ⟨η, pe, fun Δ hc hb => ?_⟩
  let H (z : Blocks (dim A)) (s : S) := residual (shift (g s) (Δ (table z) s)) (z s)
  have cont : Continuous H := by
    refine continuous_pi fun s => ?_
    have hd : Continuous (fun z : Blocks (dim A) => Δ (table z) s) :=
      continuous_pi fun i => continuous_pi fun d => (hc s i d).comp continuous_table
    exact continuous_shift_residual (z := fun z : Blocks (dim A) => z s)
      (hg s) (continuous_apply s) hd
  have near (z : Blocks (dim A)) : ‖H z - productMap f z‖ < r := by
    refine (pi_norm_lt_iff hr).mpr fun s => ?_
    simp only [H, productMap, f, residual, Pi.sub_apply, sub_sub_sub_cancel_left]
    rw [norm_sub_rev]
    exact close s (retract (z s)) (Δ (table z) s) fun i d =>
      (hb (table z) s i d).trans (le s)
  obtain ⟨z, hz', eq⟩ := stable H cont (fun z _ => near z)
  refine ⟨table z, fun s => ⟨hin s (z s) (hz' s (Set.mem_univ _)), ?_⟩⟩
  have he : residual (shift (g s) (Δ (table z) s)) (z s) = 0 := congrFun eq s
  obtain ⟨x, hx, ex⟩ := (residual_zero _ _).mp he
  have et : x = table z s := by
    change x = retract (z s)
    rw [← ex, retract_embed]
  rw [et] at hx
  exact hx

/-- Simultaneous persistence on a selected set of states, with no
restrictions on the score data at other states. -/
theorem robust (C : Finset S) (hg : ∀ s ∈ C, Continuous (g s))
    (hz : ∀ s ∈ C, Isolated (g s) (Z s)) (hi : ∀ s ∈ C, ind (g s) (Z s) ≠ 0) :
    Game.Top.Robust C g Z := by
  classical
  intro U hu
  let f (s : S) : Score A s := if s ∈ C then g s else 0
  let T (s : S) := if s ∈ C then Z s else eqSet (f s)
  let V (s : S) := if s ∈ C then U s else Set.univ
  have hc (s : S) : Continuous (f s) := by
    by_cases h : s ∈ C
    · simpa only [f, ite_eq_left h] using hg s h
    · simp only [f, ite_eq_right h]
      exact continuous_const
  have hs (s : S) : Isolated (f s) (T s) := by
    by_cases h : s ∈ C
    · simpa only [f, T, ite_eq_left h] using hz s h
    · simp only [T, ite_eq_right h]
      exact ⟨subset_rfl, isClosed_eqSet (hc s), by simp⟩
  have hn (s : S) : ind (f s) (T s) ≠ 0 := by
    by_cases h : s ∈ C
    · simpa only [f, T, ite_eq_left h] using hi s h
    · simp only [T, ite_eq_right h, ind_all (hc s)]
      exact one_ne_zero
  have hv (s : S) : ∀ x ∈ T s, V s ∈ 𝓝 x := by
    by_cases h : s ∈ C
    · simpa only [V, T, ite_eq_left h] using hu s h
    · simp [V, h]
  obtain ⟨η, hp, ok⟩ := robust_all hc hs hn V hv
  refine ⟨η, hp, fun Δ hd hb => ?_⟩
  obtain ⟨X, hX⟩ := ok Δ hd hb
  exact ⟨X, fun s h => by simpa only [f, V, ite_eq_left h] using hX s⟩

end MathEconLib.GameTheory.Stochastic.Index
end
