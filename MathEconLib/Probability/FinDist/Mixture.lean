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
