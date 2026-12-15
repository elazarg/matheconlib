/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Combinatorics.BottomComponent
public import MathEconLib.ForMathlib.Combinatorics.Switching

/-!
# Restrictions on finite families of choices

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

/-! Incoming §3 and Guardian §6.2. Low restrictions may omit actions.
The graph is drawn only using the intersection of retained actions. -/
noncomputable section
namespace MathEconLib.Switching
open Finset
variable {S D A : Type} [DecidableEq S] [DecidableEq D] [DecidableEq A]

/-- A finite set of choices with destinations and a rule for testing a subset. -/
structure Row (S A : Type) where
  /-- Available choices. -/
  acts : Finset A
  /-- Vertex reached by a choice. -/
  target : A → S
  /-- Use an existential test when true and a universal test otherwise. -/
  highOne : Bool

namespace Row
variable (r : Row S A)

/-- The row counts toward the selected subset under its testing rule. -/
def One (X : Finset S) : Prop :=
  if r.highOne then ∃ a ∈ r.acts, r.target a ∈ X else ∀ a ∈ r.acts, r.target a ∈ X

/-- All retained actions land in the tested block. All actions going
to high targets must be retained, including actions of zero mass. -/
def Witness (X E : Finset S) (L : Finset A) : Prop :=
  L.Nonempty ∧ L ⊆ r.acts ∧ (∀ a ∈ L, r.target a ∈ E) ∧
  ∀ a ∈ r.acts, (r.target a ∈ X ↔ r.highOne = true) → a ∈ L

variable {X Y E K : Finset S} {L M : Finset A}

omit [DecidableEq S] [DecidableEq A] in
theorem mono (xy : X ⊆ Y) (h : r.One X) : r.One Y := by
  unfold One at *
  by_cases side : r.highOne = true
  · simp only [ite_eq_left side] at h ⊢
    obtain ⟨a, ha, hx⟩ := h
    exact ⟨a, ha, xy hx⟩
  · simp only [ite_eq_right side] at h ⊢
    exact fun a ha => xy (h a ha)

omit [DecidableEq A] in
theorem force_zero (dis : Disjoint E X) (w : r.Witness X E L) :
    r.One (X ∪ E) ∧ ¬r.One X := by
  obtain ⟨⟨a, ha⟩, sub, land, keep⟩ := w
  have out := disjoint_left.mp dis (land a ha)
  unfold One
  by_cases side : r.highOne = true
  · simp only [ite_eq_left side]
    refine ⟨⟨a, sub ha, mem_union_right _ (land a ha)⟩, ?_⟩
    rintro ⟨b, hb, bx⟩
    exact disjoint_left.mp dis (land b (keep b hb (iff_of_true bx side))) bx
  · simp only [ite_eq_right side]
    refine ⟨?_, fun all => out (all a (sub ha))⟩
    intro b hb
    by_cases bx : r.target b ∈ X
    · exact mem_union_left _ bx
    · exact mem_union_right _ (land b (keep b hb (iff_of_false bx side)))

omit [DecidableEq A] in
theorem force_one (ky : K ⊆ Y) (w : r.Witness Y K M) :
    r.One Y ∧ ¬r.One (Y \ K) := by
  obtain ⟨⟨a, ha⟩, sub, land, keep⟩ := w
  unfold One
  by_cases side : r.highOne = true
  · simp only [ite_eq_left side]
    refine ⟨⟨a, sub ha, ky (land a ha)⟩, ?_⟩
    rintro ⟨b, hb, hy⟩
    obtain ⟨by', bk⟩ := mem_sdiff.mp hy
    exact bk (land b (keep b hb (iff_of_true by' side)))
  · simp only [ite_eq_right side]
    refine ⟨?_, fun all => (mem_sdiff.mp (all a (sub ha))).2 (land a ha)⟩
    intro b hb
    by_contra miss
    exact miss (ky (land b (keep b hb (iff_of_false miss side))))

theorem retained (ey : E ⊆ Y \ X) (ky : K ⊆ Y \ X)
    (w : r.Witness X E L) (v : r.Witness Y K M) :
    (L ∩ M).Nonempty ∧ (L ∩ M = if r.highOne then L else M) ∧
      ∀ a ∈ L ∩ M, r.target a ∈ E ∩ K := by
  refine ⟨?_, ?_, fun a ha => mem_inter.mpr
    ⟨w.2.2.1 a (mem_inter.mp ha).1, v.2.2.1 a (mem_inter.mp ha).2⟩⟩
  · by_cases side : r.highOne = true
    · obtain ⟨a, ha⟩ := w.1
      exact ⟨a, mem_inter.mpr ⟨ha, v.2.2.2 a (w.2.1 ha)
        (iff_of_true (mem_sdiff.mp (ey (w.2.2.1 a ha))).1 side)⟩⟩
    · obtain ⟨a, ha⟩ := v.1
      exact ⟨a, mem_inter.mpr ⟨w.2.2.2 a (v.2.1 ha)
        (iff_of_false (mem_sdiff.mp (ky (v.2.2.1 a ha))).2 side), ha⟩⟩
  · split
    · next side =>
      exact inter_eq_left.mpr fun a ha => v.2.2.2 a (w.2.1 ha)
        (iff_of_true (mem_sdiff.mp (ey (w.2.2.1 a ha))).1 side)
    · next side =>
      exact inter_eq_right.mpr fun a ha => w.2.2.2 a (v.2.1 ha)
        (iff_of_false (mem_sdiff.mp (ky (v.2.2.1 a ha))).2 side)
end Row

end MathEconLib.Switching
