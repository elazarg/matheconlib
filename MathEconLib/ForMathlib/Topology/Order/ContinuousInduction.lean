/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import Mathlib.Topology.Order.IsLUB

/-!
# Continuous induction on a half-open interval

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

public section

namespace MathEconLib
open Filter Set Topology

/-- A property holds throughout a half-open interval if its validity on
every initial segment implies it holds at the next point and just beyond. -/
theorem continuousInduction_Ico {α : Type*} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] {a b : α} {P : α → Prop}
    (progress : ∀ r ∈ Ico a b, (∀ t ∈ Ico a r, P t) → P r ∧ ∀ᶠ t in 𝓝[>] r, P t) :
    ∀ r ∈ Ico a b, P r := by
  intro r hr
  by_contra hn
  let Y := {t ∈ Ico a b | ¬ P t}
  have hy : r ∈ Y := ⟨hr,hn⟩
  have hb : a ∈ lowerBounds Y := fun t ht => ht.1.1
  have ne : Y.Nonempty := ⟨r,hy⟩
  have hm := isGLB_csInf ne ⟨a,hb⟩
  have lt := (hm.1 hy).trans_lt hr.2
  obtain ⟨hp,he⟩ := progress (sInf Y) ⟨hm.2 hb,lt⟩
    (fun t ht => by_contra fun h => ht.2.not_ge (hm.1 ⟨⟨ht.1,ht.2.trans lt⟩,h⟩))
  obtain ⟨t,ht,ht'⟩ := ((hm.frequently_nhds_mem ne).and_eventually
    (eventually_nhdsWithin_iff.mp he)).exists
  exact ht.2 (ht' (lt_of_le_of_ne (hm.1 ht) fun eq => ht.2 (eq ▸ hp)))

end MathEconLib
