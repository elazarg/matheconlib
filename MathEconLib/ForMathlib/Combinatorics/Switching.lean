/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.FiniteDimensionalImports

/-!
# Switching

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

/-! Binary switching, merger §3. The rows with Boolean output one form
a finite set. The real offset can have either sign. -/
open Finset
namespace MathEconLib.Switching
variable {S D : Type*} [DecidableEq S] [DecidableEq D]

/-- Row counts and admissible low and high selections in a finite switching problem. -/
structure Data (S D : Type*) [DecidableEq S] [DecidableEq D] where
  /-- Total weight at each vertex. -/
  N : S → ℝ
  /-- Fixed contribution to the high side. -/
  p : S → ℝ
  /-- Rows counted on the high side of a given split. -/
  rows : S → Finset S → Finset D
  mono : ∀ s {X Y}, X ⊆ Y → rows s X ⊆ rows s Y
  /-- Rows offered for a block on the low side. -/
  lo : S → Finset S → Finset S → Finset D
  /-- Rows offered for a block on the high side. -/
  hi : S → Finset S → Finset S → Finset D
  forceLo : ∀ {s X E}, s ∈ E → Disjoint E X → lo s X E ⊆ rows s (X ∪ E) \ rows s X
  forceHi : ∀ {s Y K}, s ∈ K → K ⊆ Y → hi s Y K ⊆ rows s Y \ rows s (Y \ K)
  overlap : ∀ {X Y E K : Finset S}, X ⊆ Y → E ⊆ Y \ X → K ⊆ Y \ X →
    (E ∩ K).Nonempty → ∃ s ∈ E ∩ K, ((lo s X E ∩ hi s Y K).card : ℝ) < N s

namespace Data
variable (a : Data S D)

/-- High weight including the fixed contribution. -/
def J (s : S) (X : Finset S) : ℝ := a.p s + (a.rows s X).card
/-- Weight on the side containing the vertex. -/
def selected (s : S) (X : Finset S) : ℝ := if s ∈ X then a.J s X else a.N s - a.J s X

/-- Every nonempty low block has a vertex with spare low weight. -/
def LowOK (X : Finset S) : Prop :=
  ∀ E : Finset S, Disjoint E X → E.Nonempty →
    ∃ s ∈ E, ((a.lo s X E).card : ℝ) < a.N s - a.J s X

/-- Every nonempty high block has a vertex with spare high weight. -/
def HighOK (X : Finset S) : Prop :=
  ∀ K : Finset S, K ⊆ X → K.Nonempty → ∃ s ∈ K, ((a.hi s X K).card : ℝ) < a.J s X

/-- At every future extension all high-side tests touching a flipped state pass. -/
def Stable (X : Finset S) : Prop :=
  ∀ Y : Finset S, X ⊆ Y → ∀ K : Finset S, K ⊆ Y → ¬ Disjoint K X →
    ∃ s ∈ K, ((a.hi s Y K).card : ℝ) < a.J s Y

theorem flip {X E : Finset S} (good : a.Stable X) (dis : Disjoint E X)
    (bad : ∀ s ∈ E, a.N s - a.J s X ≤ ((a.lo s X E).card : ℝ)) :
    a.Stable (X ∪ E) := by
  intro Y hY K hK touch
  have xy : X ⊆ Y := subset_trans subset_union_left hY
  by_cases kx : Disjoint K X
  · obtain ⟨t, tk, tu⟩ := not_disjoint_iff.mp touch
    have te := (mem_union.mp tu).resolve_left (disjoint_left.mp kx tk)
    obtain ⟨s, hs, small⟩ := a.overlap xy
      (subset_sdiff.mpr ⟨subset_trans subset_union_right hY, dis⟩)
      (subset_sdiff.mpr ⟨hK, kx⟩) ⟨t, mem_inter.mpr ⟨te, tk⟩⟩
    obtain ⟨se, sk⟩ := mem_inter.mp hs
    refine ⟨s, sk, ?_⟩
    have sub : X ⊆ Y \ K := subset_sdiff.mpr ⟨xy, kx.symm⟩
    have cover : a.lo s X E ∪ a.hi s Y K ⊆ a.rows s Y \ a.rows s X := by
      intro d hd
      rcases mem_union.mp hd with hl | hh
      · obtain ⟨i, j⟩ := mem_sdiff.mp (a.forceLo se dis hl)
        exact mem_sdiff.mpr ⟨a.mono s hY i, j⟩
      · obtain ⟨i, j⟩ := mem_sdiff.mp (a.forceHi sk hK hh)
        exact mem_sdiff.mpr ⟨i, fun h => j (a.mono s sub h)⟩
    have count := card_le_card cover
    rw [card_sdiff_of_subset (a.mono s xy)] at count
    have inc := card_union_add_card_inter (a.lo s X E) (a.hi s Y K)
    have mn := card_le_card (a.mono s xy)
    have large := bad s se
    unfold J at large ⊢
    have bound := (Nat.cast_le (α := ℝ)).mpr count
    rw [Nat.cast_sub mn] at bound
    have equality := congrArg (Nat.cast : ℕ → ℝ) inc
    simp only [Nat.cast_add] at equality
    linarith only [equality, large, small, bound]
  · exact good Y xy K hK kx

theorem binary [Fintype S] :
    ∃ X, a.LowOK X ∧ a.HighOK X ∧ ∀ s, 0 < a.selected s X := by
  classical
  have empty : a.Stable ∅ := by
    intro Y _ K _ h
    exact (h (by simp)).elim
  obtain ⟨X, hx, maximal⟩ := exists_max_image (univ.filter a.Stable) card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, empty⟩⟩
  have good := (mem_filter.mp hx).2
  have low : a.LowOK X := by
    intro E dis ne
    by_contra fail
    have bad : ∀ s ∈ E, a.N s - a.J s X ≤ ((a.lo s X E).card : ℝ) :=
      fun s se => le_of_not_gt fun h => fail ⟨s, se, h⟩
    have bound := maximal (X ∪ E) (mem_filter.mpr ⟨mem_univ _, a.flip good dis bad⟩)
    obtain ⟨t, te⟩ := ne
    exact (not_lt_of_ge bound) (card_lt_card
      ((ssubset_iff_of_subset subset_union_left).mpr
        ⟨t, mem_union_right _ te, disjoint_left.mp dis te⟩))
  have high : a.HighOK X := by
    intro K kx ne
    obtain ⟨t, tk⟩ := ne
    exact good X (Subset.refl _) K kx (not_disjoint_iff.mpr ⟨t, tk, kx tk⟩)
  refine ⟨X, low, high, fun s => ?_⟩
  unfold selected
  split
  · next h =>
      obtain ⟨t, ht, eq⟩ := high {s} (singleton_subset_iff.mpr h) (singleton_nonempty s)
      obtain rfl := mem_singleton.mp ht
      exact lt_of_le_of_lt (by positivity) eq
  · next h =>
      obtain ⟨t, ht, eq⟩ := low {s} (disjoint_singleton_left.mpr h) (singleton_nonempty s)
      obtain rfl := mem_singleton.mp ht
      exact lt_of_le_of_lt (by positivity) eq

end Data
end MathEconLib.Switching
