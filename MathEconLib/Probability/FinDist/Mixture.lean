/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import Mathlib.Analysis.Convex.Caratheodory
public import MathEconLib.Probability.FinDist.Law
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Finite mixtures subject to equality and inequality constraints

Carathéodory bounds the number of terms in a mixture. This makes the feasible
set compact and allows strict separation even when some inequalities bind.
-/

@[expose] public section

namespace MathEconLib
open Set Module Probability

/-- In finite dimensions the convex hull of a compact set is compact. -/
theorem isCompact_convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) : IsCompact (convexHull ℝ K) := by
  let := isCompact_iff_compactSpace.mp hK
  let mix (n : ℕ) (p : Law (Fin n) × (Fin n → K)) := ∑ i, p.1.val i • (p.2 i).val
  have eq : convexHull ℝ K = ⋃ n : Fin (finrank ℝ E + 2), range (mix n) := by
    ext x
    simp only [mem_iUnion, mem_range]
    constructor
    · intro hx
      obtain ⟨ι, _, z, w, hz, hi, hw, h, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin ι).symm
      refine ⟨⟨Fintype.card ι, Nat.lt_succ_of_le
        (hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) _))⟩,
        (⟨fun i => w (e i), fun i => (hw _).le, (e.sum_comp w).trans h⟩,
         fun i => ⟨z (e i), hz (mem_range_self _)⟩), ?_⟩
      exact e.sum_comp (fun i => w i • z i)
    · rintro ⟨n, p, rfl⟩
      exact (convex_convexHull ℝ K).sum_mem (fun i _ => p.1.property.1 i)
        p.1.property.2 (fun i _ => subset_convexHull ℝ K (p.2 i).property)
  rw [eq]
  exact isCompact_iUnion fun n => isCompact_range (by
    unfold mix
    exact continuous_finsetSum _ fun i _ => ((continuous_mass i).comp continuous_fst).smul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)))

namespace Probability

/-- Either a finite mixture has zero mean in the first coordinates and nonnegative
mean in the second, or a common price vector strictly separates every point.
Only the prices on the inequality constraints must be nonnegative. -/
theorem mixture_or_prices {S I : Type} [Fintype S] [Fintype I]
    {K : Set ((S → ℝ) × (I → ℝ))} (hK : IsCompact K) :
    (∃ (D : Type) (_ : Fintype D) (p : Law D) (v : D → (S → ℝ) × (I → ℝ)),
      (∀ d, v d ∈ K) ∧ (∀ s, p.mean (fun d => (v d).1 s) = 0) ∧
        ∀ i, 0 ≤ p.mean (fun d => (v d).2 i)) ∨
    ∃ (f : S → ℝ) (w : I → ℝ) (e : ℝ), 0 ≤ w ∧ 0 < e ∧ ∀ v ∈ K,
      (∑ i, w i * v.2 i) + (∑ s, v.1 s * f s) < -e := by
  classical
  let T := ({0} : Set (S → ℝ)) ×ˢ Ici (0 : I → ℝ)
  by_cases h : Disjoint (convexHull ℝ K) T
  · right
    obtain ⟨L, a, b, ha, hab, hb⟩ := geometric_hahn_banach_compact_closed
      (convex_convexHull ℝ K) (isCompact_convexHull hK)
      (Convex.prod (convex_singleton _) (convex_Ici _)) (isClosed_singleton.prod isClosed_Ici) h
    have neg : b < 0 := by simpa using hb 0 ⟨rfl, mem_Ici.mpr le_rfl⟩
    let u (s : S) : (S → ℝ) × (I → ℝ) := (Pi.single s 1, 0)
    let r (i : I) : (S → ℝ) × (I → ℝ) := (0, Pi.single i 1)
    refine ⟨fun s => L (u s), fun i => L (r i), -a, ?_, neg_pos.mpr (hab.trans neg), ?_⟩
    · intro i
      change 0 ≤ L (r i)
      by_contra! hi
      have h' : (b / L (r i)) • r i ∈ T :=
        ⟨by simp [r], mem_Ici.mpr (smul_nonneg (div_pos_of_neg_of_neg neg hi).le
          (Pi.single_nonneg.mpr zero_le_one))⟩
      have lt := hb _ h'
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hi.ne] at lt
      exact lt.false
    · intro v hv
      have eq : (∑ i, v.2 i • r i) + ∑ s, v.1 s • u s = v := by
        ext <;> simp [Prod.fst_sum, Prod.snd_sum, r, u, Finset.sum_apply, Pi.single_apply]
      have lt := ha v (subset_convexHull ℝ K hv)
      rw [← eq, map_add, map_sum, map_sum] at lt
      simpa only [map_smul, smul_eq_mul, neg_neg, mul_comm] using lt
  · left
    obtain ⟨x, hx, hx₁, hx₂⟩ := Set.not_disjoint_iff.mp h
    obtain ⟨D, _, v, w, hv, _, hw, ht, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
    refine ⟨D, ‹_›, ⟨w, fun i => (hw i).le, ht⟩, v, fun d => hv (mem_range_self _), ?_, ?_⟩
    · intro s
      simpa [Prod.fst_sum, Finset.sum_apply, Law.mean, Law.mass] using
        congrFun (mem_singleton_iff.mp hx₁) s
    · intro i
      simpa [Prod.snd_sum, Finset.sum_apply, Law.mean, Law.mass] using (mem_Ici.mp hx₂) i

namespace Law

variable {D S : Type} [Fintype D] [Fintype S] (p : Law D) (s : D → S)

open Classical in
/-- Joint law of a deterministic observation and the underlying outcome. -/
noncomputable def graph : Law (S × D) where
  val q := if q.1 = s q.2 then p.mass q.2 else 0
  property := by
    refine ⟨fun q => ite_nonneg (p.pos _) le_rfl, ?_⟩
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa using p.total

theorem graph_support (q : S × D) (h : 0 < (p.graph s).mass q) : q.1 = s q.2 := by
  by_contra ne
  simp [graph, mass_mk, ne] at h

theorem graph_mean (f : S × D → ℝ) :
    (p.graph s).mean f = p.mean (fun d => f (s d, d)) := by
  classical
  unfold mean
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [graph, mass_mk, ite_mul]

end Law
end Probability
end MathEconLib

namespace MathEconLib.Probability

open Finset

/-- Pick a vector from each of finitely many compact sets. There is a nonempty
subfamily with a common choice on the coordinates in J. A mixture of the choices landing in
any set of the subfamily can only use members of the subfamily.

At each coordinate minimize within each set, then retain the largest of these
minima. An average attaining the bound uses only maximizers. No convexity of
the sets is required. -/
theorem exists_common_choice {S I : Type} [Fintype S]
    {K : S → Set (I → ℝ)} (compact : ∀ s, IsCompact (K s)) (ne : ∀ s, (K s).Nonempty)
    {C : Finset S} (hc : C.Nonempty) (J : Finset I) :
    ∃ u : S → I → ℝ, (∀ s, u s ∈ K s) ∧ ∃ B ⊆ C, B.Nonempty ∧
      (∀ s ∈ B, ∀ t ∈ B, ∀ i ∈ J, u s i = u t i) ∧
      ∀ s ∈ B, ∀ p : Law S, (∀ t, 0 < p.mass t → t ∈ C) →
        (fun i => p.mean fun t => u t i) ∈ K s → ∀ t, 0 < p.mass t → t ∈ B := by
  classical
  induction J using Finset.induction_on generalizing K C with
  | empty =>
    choose u hu using ne
    exact ⟨u, hu, C, Subset.refl _, hc, by simp, fun _ _ _ hp _ => hp⟩
  | @insert i J _ ih =>
    choose z hz using fun s => (compact s).exists_isMinOn (ne s) (continuous_apply i).continuousOn
    obtain ⟨r, hr, top⟩ := C.exists_max_image (fun t => z t i) hc
    let F := C.filter fun s => z s i = z r i
    let L (s : S) := K s ∩ {y | y i = z s i}
    have cp (s) : IsCompact (L s) :=
      (compact s).inter_right (isClosed_eq (continuous_apply i) continuous_const)
    obtain ⟨u, hu, B, sub, hb, eq, mix⟩ := ih cp (fun s => ⟨z s,(hz s).1,rfl⟩)
      (show F.Nonempty from ⟨r,mem_filter.mpr ⟨hr,rfl⟩⟩)
    have bound (s) (hs : s ∈ F) : u s i = z r i :=
      (show u s i = z s i from (hu s).2).trans (mem_filter.mp hs).2
    refine ⟨u, fun s => (hu s).1, B, sub.trans (filter_subset _ _), hb, ?_, ?_⟩
    · intro s hs t ht j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact (bound s (sub hs)).trans (bound t (sub ht)).symm
      exact eq s hs t ht j hj
    intro s hs p hp avg
    have on (t) (ht : 0 < p.mass t) : u t i ≤ z r i :=
      (show u t i = z t i from (hu t).2).le.trans (top t (hp t ht))
    have mx := (mem_filter.mp (sub hs)).2
    have lo : z r i ≤ p.mean (fun t => u t i) := mx.ge.trans ((hz s).2 avg)
    refine mix s hs p (fun t ht => mem_filter.mpr ⟨hp t ht, ?_⟩) ⟨avg,?_⟩
    · exact (show u t i = z t i from (hu t).2).symm.trans (p.at_ceiling lo on t ht)
    exact (le_antisymm ((p.mono_support on).trans_eq (p.const _)) lo).trans mx.symm

end MathEconLib.Probability
