/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.Morse.Minima

/-!
# Branch Motion

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

/-! Exterior label variation at a cut. The index is locally constant
on preconnected parameter sets, so adjoining a single boundary contact
to each open component suffices. -/
noncomputable section
namespace MathEconLib.Morse
open Filter Set Topology
variable {I J : Type}
local notation "E" => I → ℝ
variable {V : (I → ℝ) → ℝ} {lo hi x y : I → ℝ} {b : ℝ} {X : Set (I → ℝ)}

theorem preconnected_contact (h : X ∈ parts (below V lo hi b)) (hx : x ∈ closure X) :
    IsPreconnected (insert x X) :=
  (part_preconnected h).subset_closure (subset_insert _ _) (insert_subset hx subset_closure)

theorem contact_members (hv : Continuous V) (h : X ∈ parts (below V lo hi b))
    (hx : x ∈ closure X) (hy : y ∈ insert x X) :
    y ∈ Icc lo hi ∧ V y ≤ b ∧ (y ≠ x → V y < b) := by
  rcases hy with rfl | hy
  · have hh := part_closure_subset hv h hx
    exact ⟨hh.1,hh.2,fun hn => (hn rfl).elim⟩
  have hh := part_subset h hy
  exact ⟨hh.1,(show V y < b from hh.2).le,fun _ => hh.2⟩

/-- All newly exterior labels can be moved at once. The common initial
tuple consists of the retained owner contacts. -/
theorem move_exterior [Fintype I] {F : J → (E) → ℝ} {l u w : J → I → ℝ}
    {U : J → Set (E)} (hv : ∀ j, Continuous (F j)) (hb : ∀ j i, l j i < u j i)
    (h : ∀ j, U j ∈ parts (below (F j) (l j) (u j) b)) (hw : ∀ j, w j ∈ closure (U j)) :
    ∃ (P : Set (J → I → ℝ)) (z : J → I → ℝ), IsPreconnected P ∧ w ∈ P ∧ z ∈ P ∧
      (∀ j, z j ∈ U j ∧ ∀ i, l j i < z j i ∧ z j i < u j i) ∧
      ∀ p ∈ P, ∀ j, p j ∈ Icc (l j) (u j) ∧ F j (p j) ≤ b ∧
        (p j ≠ w j → p j ∈ U j ∧ F j (p j) < b) := by
  choose z hz _ hi using fun j => part_interior (hv j) (hb j) (h j) (hw j) univ_mem
  refine ⟨univ.pi (fun j => insert (w j) (U j)),z,
    isPreconnected_univ_pi (fun j => preconnected_contact (h j) (hw j)),
    fun j _ => mem_insert _ _,fun j _ => mem_insert_of_mem _ (hz j),
    fun j => ⟨hz j,hi j⟩,fun p hp j => ?_⟩
  have hm := hp j (mem_univ j)
  obtain ⟨h₁,h₂,h₃⟩ := contact_members (hv j) (h j) (hw j) hm
  exact ⟨h₁,h₂,fun ne => ⟨(mem_insert_iff.mp hm).resolve_left ne,h₃ ne⟩⟩

end MathEconLib.Morse
