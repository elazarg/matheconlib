/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.Morse.Stationary

/-!
# Morse Levels

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

noncomputable section
namespace MathEconLib.Morse
open Filter Set Topology
open scoped ContDiff
variable {I S : Type} [Fintype I] [DecidableEq I]
local notation "E" => I → ℝ
variable {V : (I → ℝ) → ℝ} {lo hi x y d : I → ℝ} {a : ℝ} {C D T L : Set (I → ℝ)}
variable {W : S → (I → ℝ) → ℝ} {l u : S → I → ℝ} {s : S}

/-- Constrained critical labels of exact height a. -/
def peaks (V : (E) → ℝ) (lo hi : E) (a : ℝ) : Set (E) :=
  {x | x ∈ Icc lo hi ∧ V x = a ∧ Stationary V lo hi x}

theorem Generic.peak_eq (hg : Generic W l u) {t : S}
    (hx : x ∈ peaks (W s) (l s) (u s) a) (hy : y ∈ peaks (W t) (l t) (u t) a) :
    x = y :=
  hg.unique _ _ _ _ _ _ x y (hx.2.2.critical hx.1) (hy.2.2.critical hy.1)
    (hx.2.1.trans hy.2.1.symm)

theorem Generic.peaks_subsingleton (hg : Generic W l u) (s : S) (a : ℝ) :
    (peaks (W s) (l s) (u s) a).Subsingleton :=
  fun _ hx _ hy => hg.peak_eq hx hy

theorem peak_height (hx : x ∈ peaks (W s) (l s) (u s) a) : a ∈ heights W l u :=
  mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨_, mem_iUnion.mpr
    ⟨_, ⟨x, hx.2.2.critical hx.1, hx.2.1⟩⟩⟩⟩

omit [DecidableEq I] in
theorem through_cover (hv : ContDiff ℝ ∞ V) (hx : x ∈ through V lo hi a) :
    x ∈ peaks V lo hi a ∨ ∃ C ∈ parts (below V lo hi a), x ∈ closure C := by
  rcases (show V x ≤ a from hx.2).eq_or_lt with he | hl
  · by_cases hs : Stationary V lo hi x
    · exact .inl ⟨hx.1, he, hs⟩
    obtain ⟨C, hc, hcx, _⟩ := nonstationary_single hv hx.1 hs
    rw [he] at hc
    exact .inr ⟨C, hc, hcx⟩
  have ht : x ∈ below V lo hi a := ⟨hx.1, hl⟩
  exact .inr ⟨_, ⟨x, ht, rfl⟩, subset_closure (mem_connectedComponentIn ht)⟩

omit [DecidableEq I] in
theorem peak_of_inter (hv : ContDiff ℝ ∞ V) (hc : C ∈ parts (below V lo hi a))
    (hd : D ∈ parts (below V lo hi a)) (hne : C ≠ D)
    (hxc : x ∈ closure C) (hxd : x ∈ closure D) : x ∈ peaks V lo hi a := by
  have hx := part_closure_subset hv.continuous hc hxc
  rcases (show V x ≤ a from hx.2).eq_or_lt with he | hl
  · refine ⟨hx.1, he, ?_⟩
    by_contra hs
    obtain ⟨E', _, _, hu⟩ := nonstationary_single hv hx.1 hs
    rw [he] at hu
    exact hne ((hu C hc hxc).trans (hu D hd hxd).symm)
  exact (hne (part_eq_of_meet hc hd (part_mem_of_closure hc ⟨hx.1, hl⟩ hxc)
    (part_mem_of_closure hd ⟨hx.1, hl⟩ hxd))).elim

omit [DecidableEq I] [Fintype I] in
theorem closure_into_through (hv : Continuous V) (hc : C ∈ parts (below V lo hi a))
    (hl : L ∈ parts (through V lo hi a)) (hxc : x ∈ closure C) (hxl : x ∈ L) :
    closure C ⊆ L := by
  rw [part_eq hl hxl]
  exact (part_preconnected hc).closure.subset_connectedComponentIn hxc
    (part_closure_subset hv hc)

theorem Generic.finite_through (hg : Generic W l u) (hv : ∀ s, ContDiff ℝ ∞ (W s))
    (s : S) (a : ℝ) : (parts (through (W s) (l s) (u s) a)).Finite := by
  let T := through (W s) (l s) (u s) a
  let F (C : Set (E)) := ⋃ x ∈ closure C, connectedComponentIn T x
  have hh := ((hg.peaks_subsingleton s a).finite.image (connectedComponentIn T)).union
    ((hg.finite_parts hv s a).image F)
  apply hh.subset
  rintro _ ⟨x, hx, rfl⟩
  rcases through_cover (hv s) hx with hp | ⟨C, hc, hxc⟩
  · exact .inl ⟨x, hp, rfl⟩
  right
  refine ⟨C, hc, Set.Subset.antisymm ?_ ?_⟩
  · intro y hy
    obtain ⟨z, hz, hy'⟩ := mem_iUnion₂.mp hy
    have hz' := (part_preconnected hc).closure.subset_connectedComponentIn hxc
      (part_closure_subset (hv s).continuous hc) hz
    rw [connectedComponentIn_eq hz']
    exact hy'
  · exact fun _ hy => mem_iUnion₂.mpr ⟨x, hxc, hy⟩

/-- A lower closure containing no stationary point of this exact height
is a whole connected component of the closed sublevel. -/
theorem Generic.whole_closure (hg : Generic W l u) (hv : ∀ s, ContDiff ℝ ∞ (W s))
    (hc : C ∈ parts (below (W s) (l s) (u s) a))
    (hl : L ∈ parts (through (W s) (l s) (u s) a))
    (hxc : x ∈ closure C) (hxl : x ∈ L)
    (hn : ∀ z ∈ closure C, z ∉ peaks (W s) (l s) (u s) a) :
    L = closure C := by
  let B := {D ∈ parts (below (W s) (l s) (u s) a) | C ≠ D}
  let P := peaks (W s) (l s) (u s) a
  let Z := P ∪ ⋃ D ∈ B, closure D
  have hb : B.Finite := (hg.finite_parts hv s a).sep _
  have hz : IsClosed Z := (hg.peaks_subsingleton s a).isClosed.union
    (hb.isClosed_biUnion (fun _ _ => isClosed_closure))
  have hs : L ⊆ closure C ∪ Z := by
    intro z hzl
    rcases through_cover (hv s) (part_subset hl hzl) with hp | ⟨D,hd,hz'⟩
    · exact .inr (.inl hp)
    by_cases h : C = D
    · exact .inl (h.symm ▸ hz')
    exact .inr (.inr (mem_iUnion₂.mpr ⟨D, ⟨hd,h⟩, hz'⟩))
  apply Set.Subset.antisymm _ (closure_into_through (hv s).continuous hc hl hxc hxl)
  intro z hzl
  by_contra hz'
  obtain ⟨y, _, hyc, hyp⟩ := isPreconnected_closed_iff.mp (part_preconnected hl)
    _ _ isClosed_closure hz hs ⟨x, hxl, hxc⟩ ⟨z, hzl, (hs hzl).resolve_left hz'⟩
  apply hn y hyc
  rcases hyp with hp | hi
  · exact hp
  obtain ⟨D, ⟨hd,h⟩, hyd⟩ := mem_iUnion₂.mp hi
  exact peak_of_inter (hv s) hc hd h hyc hyd

theorem Generic.incident (hg : Generic W l u) (hv : ∀ s, ContDiff ℝ ∞ (W s))
    (hl : L ∈ parts (through (W s) (l s) (u s) a))
    (hxl : x ∈ L) (hp : x ∈ peaks (W s) (l s) (u s) a)
    (hyl : y ∈ L) (hne : y ≠ x) :
    ∃ C ∈ parts (below (W s) (l s) (u s) a), x ∈ closure C ∧ y ∈ closure C := by
  rcases through_cover (hv s) (part_subset hl hyl) with hy | ⟨C,hc,hy⟩
  · exact (hne (hg.peak_eq hy hp)).elim
  refine ⟨C,hc,?_,hy⟩
  by_cases hh : ∃ z ∈ closure C, z ∈ peaks (W s) (l s) (u s) a
  · obtain ⟨z,hz,hz'⟩ := hh
    exact hg.peak_eq hz' hp ▸ hz
  push Not at hh
  exact hg.whole_closure hv hc hl hy hyl hh ▸ hxl

/-- Classification of a component of the closed sublevel. In the merger
case the two components are distinct globally, and intersect only at the
distinguished label. The ray test also identifies which side is which. -/
inductive Shape (V : (E) → ℝ) (lo hi : E) (a : ℝ) (L : Set (E)) : Prop
  | birth (x : E) (hp : x ∈ peaks V lo hi a) (he : L = {x})
      (hs : ∀ᶠ y in 𝓝 x, y ∈ Icc lo hi → y ≠ x → V x < V y)
  | single (C : Set (E)) (hc : C ∈ parts (below V lo hi a)) (he : L = closure C)
  | merger (x d : E) (C D : Set (E)) (hp : x ∈ peaks V lo hi a)
      (ht : Tangent lo hi x d) (hn : Bend V x d < 0)
      (hc : C ∈ parts (below V lo hi a)) (hd : D ∈ parts (below V lo hi a))
      (hne : C ≠ D) (he : L = closure C ∪ closure D)
      (hi' : closure C ∩ closure D = {x})
      (hr : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • d ∈ C ∧ x - t • d ∈ D)
      (hs : ∀ᶠ z in 𝓝 x, z ∈ below V lo hi a →
        (fderiv ℝ V z d ≤ 0 → z ∈ C) ∧ (0 ≤ fderiv ℝ V z d → z ∈ D))

theorem Generic.classify (hg : Generic W l u) (hv : ∀ s, ContDiff ℝ ∞ (W s))
    (hl : L ∈ parts (through (W s) (l s) (u s) a)) : Shape (W s) (l s) (u s) a L := by
  by_cases hh : ∃ z ∈ L, z ∈ peaks (W s) (l s) (u s) a
  · obtain ⟨x, hxl, hp⟩ := hh
    rcases hg.birth_or_negative (hv s) hp.1 hp.2.2 with hm | ⟨d,ht,hn⟩
    · refine .birth x hp (eq_singleton_iff_unique_mem.mpr ⟨hxl, ?_⟩) hm
      intro y hyl
      by_contra hne
      obtain ⟨C,hc,hxc,_⟩ := hg.incident hv hl hxl hp hyl hne
      obtain ⟨z,hz,hzc⟩ := mem_closure_iff_nhds.mp hxc _ hm
      have hh := part_subset hc hzc
      have hza : W s z < W s x := lt_of_lt_of_eq hh.2 hp.2.1.symm
      exact (hz hh.1 (fun e => hza.ne (congrArg (W s) e))).not_ge hza.le
    obtain ⟨C,D,hc,hd,hxc,hxd,hr,hs,hh'⟩ :=
      negative_branches (hv s) hp.1 ht.feasible ht.neg.feasible hp.2.2 hn
    rw [hp.2.1] at hc hd hs hh'
    have hcl := closure_into_through (hv s).continuous hc hl hxc hxl
    have hdl := closure_into_through (hv s).continuous hd hl hxd hxl
    have he : L = closure C ∪ closure D := by
      apply Set.Subset.antisymm _ (union_subset hcl hdl)
      intro y hy
      by_cases h : y = x
      · exact .inl (h.symm ▸ hxc)
      obtain ⟨B,hb,hxb,hyb⟩ := hg.incident hv hl hxl hp hy h
      rcases hh' B hb hxb with rfl | rfl
      · exact .inl hyb
      · exact .inr hyb
    by_cases h : C = D
    · subst D
      exact .single C hc (by simpa using he)
    refine .merger x d C D hp ht hn hc hd h he ?_ hr hs
    exact eq_singleton_iff_unique_mem.mpr ⟨⟨hxc,hxd⟩,
      fun y hy => hg.peak_eq (peak_of_inter (hv s) hc hd h hy.1 hy.2) hp⟩
  push Not at hh
  obtain ⟨x,hxl⟩ := part_nonempty hl
  obtain ⟨C,hc,hxc⟩ := (through_cover (hv s) (part_subset hl hxl)).resolve_left (hh x hxl)
  have hcl := closure_into_through (hv s).continuous hc hl hxc hxl
  exact .single C hc (hg.whole_closure hv hc hl hxc hxl (fun z hz => hh z (hcl hz)))

theorem Generic.no_peak_single (hg : Generic W l u) (hv : ∀ s, ContDiff ℝ ∞ (W s))
    (hl : L ∈ parts (through (W s) (l s) (u s) a)) (ha : a ∉ heights W l u) :
    ∃ C ∈ parts (below (W s) (l s) (u s) a), L = closure C := by
  cases hg.classify hv hl with
  | birth _ hp => exact (ha (peak_height hp)).elim
  | single C hc he => exact ⟨C,hc,he⟩
  | merger _ _ _ _ hp => exact (ha (peak_height hp)).elim

end MathEconLib.Morse
