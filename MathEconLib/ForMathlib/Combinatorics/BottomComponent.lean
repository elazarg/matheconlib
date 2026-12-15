/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Logic.Relation

/-!
# Closed communicating classes of finite graphs

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open Finset
namespace MathEconLib.FiniteGraph
variable {S : Type*}

/-- Every edge starting in the set ends in it. -/
def ClosedUnder (r : S → S → Prop) (C : Finset S) : Prop :=
  ∀ s ∈ C, ∀ t, r s t → t ∈ C

/-- A nonempty closed strongly connected set. -/
def Bottom (r : S → S → Prop) (C : Finset S) : Prop :=
  C.Nonempty ∧ ClosedUnder r C ∧ ∀ s ∈ C, ∀ t ∈ C, Relation.ReflTransGen r s t

theorem bottom_exists (r : S → S → Prop) {B : Finset S} (ne : B.Nonempty)
    (closed : ClosedUnder r B) : ∃ C ⊆ B, Bottom r C := by
  classical
  let candidates := B.powerset.filter fun C => C.Nonempty ∧ ClosedUnder r C
  have mem : B ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), ne, closed⟩
  obtain ⟨C, hc, smallest⟩ := exists_min_image candidates card ⟨B, mem⟩
  obtain ⟨cb, nc, cc⟩ := mem_filter.mp hc
  have sub := mem_powerset.mp cb
  refine ⟨C, sub, nc, cc, fun s hs t ht => ?_⟩
  let R := C.filter fun u => Relation.ReflTransGen r s u
  have rc : R ⊆ C := filter_subset _ _
  have ok : R ∈ candidates := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_trans rc sub),
      ⟨s, mem_filter.mpr ⟨hs, Relation.ReflTransGen.refl⟩⟩, ?_⟩
    intro x hx y hxy
    exact mem_filter.mpr ⟨cc x (rc hx) y hxy, (mem_filter.mp hx).2.tail hxy⟩
  have eq := eq_of_subset_of_card_le rc (smallest R ok)
  have tr : t ∈ R := eq.symm ▸ ht
  exact (mem_filter.mp tr).2

/-- A nonempty closed communicating class contained in a prescribed set of vertices. -/
def BottomIn (E : S → S → Prop) (C B : Finset S) : Prop :=
  B.Nonempty ∧ B ⊆ C ∧ ClosedUnder E B ∧ ∀ s ∈ B, ∀ t ∈ B, Relation.ReflTransGen E s t

theorem exists_bottomIn {C : Finset S} (E : S → S → Prop) (h : ∀ s t, E s t → t ∈ C)
    (hc : C.Nonempty) : ∃ B, BottomIn E C B := by
  obtain ⟨B, sub, ne, closed, conn⟩ := bottom_exists E hc (fun s _ t ↦ h s t)
  exact ⟨B, ne, sub, closed, conn⟩

end MathEconLib.FiniteGraph
