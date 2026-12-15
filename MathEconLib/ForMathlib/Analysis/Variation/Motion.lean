/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.Variation.Algebra

/-!
# Infinitesimal motion along a family of real curves

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

noncomputable section
namespace MathEconLib.Variation
open Filter Finset Topology
variable {α : Type} {u : Ultrafilter α}
/-- An algebraic derivation acts on all germs simultaneously. Its chosen real
representatives give directions in each of the original finite-dimensional problems. -/
structure Motion (u : Ultrafilter α) where
  /-- Additive derivation on germs. -/
  D : FieldAt u →+ FieldAt u
  mul : ∀ a b, D (a * b) = a * D b + D a * b
  fixed : ∀ r, D (scalar u r) = 0

namespace Motion
variable (m : Motion u)

theorem representative (x : FieldAt u) : ∃ f, point u f = x :=
  Germ.inductionOn x fun f => ⟨f, rfl⟩

/-- A representative of the derivative of the germ of `f`. -/
def velocity (f : α → ℝ) : α → ℝ := (representative (m.D (point u f))).choose

theorem point_velocity (f : α → ℝ) :
    point u (m.velocity f) = m.D (point u f) := (representative _).choose_spec

/-- Affine motion with the prescribed initial velocity. -/
def line (f : α → ℝ) (i : α) (h : ℝ) := f i + h * m.velocity f i

@[simp] theorem line_zero (f : α → ℝ) (i : α) : m.line f i 0 = f i := by simp [line]

/-- A real path has the derivative prescribed by the single algebraic derivation. -/
def Jet (F : α → ℝ → ℝ) : Prop :=
  ∃ q : α → ℝ, (∀ᶠ i in (u : Filter α), HasDerivAt (F i) (q i) 0) ∧
    point u q = m.D (point u fun i => F i 0)

theorem jet_line (f : α → ℝ) : m.Jet (m.line f) := by
  refine ⟨m.velocity f, Eventually.of_forall ?_, by simp [point_velocity]⟩
  intro i
  have hd := (hasDerivAt_const (0 : ℝ) (f i)).add
    ((hasDerivAt_id' (0 : ℝ)).mul_const (m.velocity f i))
  rw [zero_add, one_mul] at hd
  exact hd

theorem jet_static {f : α → ℝ} (hf : m.D (point u f) = 0) :
    m.Jet (fun i _ => f i) :=
  ⟨0, Eventually.of_forall (fun _ => hasDerivAt_const _ _), (map_zero _).trans hf.symm⟩

theorem jet_const (x : ℝ) : m.Jet (fun _ _ => x) := m.jet_static (m.fixed x)

variable {m} {F G : α → ℝ → ℝ}

theorem Jet.add (hf : m.Jet F) (hg : m.Jet G) :
    m.Jet (fun i h => F i h + G i h) := by
  obtain ⟨q, hq, eq⟩ := hf
  obtain ⟨r, hr, er⟩ := hg
  refine ⟨q + r, (hq.and hr).mono (fun i hi => hi.1.add hi.2), ?_⟩
  change _ = m.D (point u ((fun i => F i 0) + (fun i => G i 0)))
  rw [map_add, eq, er, map_add, map_add]

theorem Jet.sub (hf : m.Jet F) (hg : m.Jet G) :
    m.Jet (fun i h => F i h - G i h) := by
  obtain ⟨q, hq, eq⟩ := hf
  obtain ⟨r, hr, er⟩ := hg
  refine ⟨q - r, (hq.and hr).mono (fun i hi => hi.1.sub hi.2), ?_⟩
  change _ = m.D (point u ((fun i => F i 0) - (fun i => G i 0)))
  rw [map_sub, eq, er, map_sub, map_sub]

theorem Jet.mul (hf : m.Jet F) (hg : m.Jet G) :
    m.Jet (fun i h => F i h * G i h) := by
  obtain ⟨q, hq, eq⟩ := hf
  obtain ⟨r, hr, er⟩ := hg
  let f := fun i => F i 0
  let g := fun i => G i 0
  refine ⟨q * g + f * r, (hq.and hr).mono (fun i hi => hi.1.mul hi.2), ?_⟩
  change _ = m.D (point u (f * g))
  rw [map_add, map_mul, map_mul, eq, er, map_mul, m.mul, add_comm]

theorem jet_sum {β : Type} (s : Finset β) (F : β → α → ℝ → ℝ)
    (hf : ∀ b, m.Jet (F b)) : m.Jet (fun i h => ∑ b ∈ s, F b i h) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m.jet_const 0
  | insert a s ha ih => simpa only [sum_insert ha] using (hf a).add ih

theorem jet_prod {β : Type} (s : Finset β) (F : β → α → ℝ → ℝ)
    (hf : ∀ b, m.Jet (F b)) : m.Jet (fun i h => ∏ b ∈ s, F b i h) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m.jet_const 1
  | insert a s ha ih => simpa only [prod_insert ha] using (hf a).mul ih

theorem Jet.flat (hf : m.Jet F) :
    ∀ᶠ i in (u : Filter α), ContinuousAt (F i) 0 ∧
      (F i 0 = 0 → HasDerivAt (F i) 0 0) := by
  obtain ⟨q, hq, eq⟩ := hf
  have he : ∀ᶠ i in (u : Filter α), F i 0 ≠ 0 ∨ F i 0 = 0 :=
    Eventually.of_forall fun _ => ne_or_eq _ _
  rcases Ultrafilter.eventually_or.mp he with hn | hz
  · filter_upwards [hq, hn] with i hi hne
    exact ⟨hi.continuousAt, fun h => (hne h).elim⟩
  have h0 : point u (fun i => F i 0) = point u 0 := (point_eq u).mpr hz
  rw [h0, map_zero, map_zero, ← map_zero (point u)] at eq
  filter_upwards [hq, (point_eq u).mp eq] with i hi heq
  change q i = 0 at heq
  exact ⟨hi.continuousAt, fun _ => heq ▸ hi⟩

theorem Jet.lower (hf : m.Jet F) (hn : ∀ i, 0 ≤ F i 0) :
    ∀ᶠ i in (u : Filter α), ∀ δ : ℝ, 0 < δ → ∀ᶠ h in 𝓝 0, -(δ * |h|) ≤ F i h := by
  filter_upwards [hf.flat] with i hi
  intro δ hd
  rcases (hn i).eq_or_lt with hz | hp
  · filter_upwards [((hi.2 hz.symm).isLittleO.def hd)] with h hh
    simp only [← hz, smul_zero, sub_zero, Real.norm_eq_abs] at hh
    exact (abs_le.mp hh).1
  · filter_upwards [hi.1.eventually (eventually_gt_nhds hp)] with h hh
    exact (neg_nonpos.mpr (mul_nonneg hd.le (abs_nonneg h))).trans hh.le

variable (m)

theorem line_nonneg (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∀ᶠ i in (u : Filter α), ∀ᶠ h in 𝓝 0, 0 ≤ m.line f i h := by
  filter_upwards [(m.jet_line f).flat] with i hi
  rcases (hf i).eq_or_lt with hz | hp
  · have hq := hi.2 (by simp [hz.symm])
    have hd := (hasDerivAt_const (0 : ℝ) (f i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (m.velocity f i))
    rw [zero_add, one_mul] at hd
    have hv : m.velocity f i = 0 := hd.unique hq
    exact Eventually.of_forall fun h => by simp [line, hv, hz.symm]
  · have h0 : 0 < m.line f i 0 := by simpa using hp
    exact (hi.1.eventually (eventually_gt_nhds h0)).mono fun _ ht => ht.le

theorem line_total {β : Type} [Fintype β] (f : β → α → ℝ)
    (hf : ∀ i, ∑ b, f b i = 1) :
    ∀ᶠ i in (u : Filter α), ∀ h, ∑ b, m.line (f b) i h = 1 := by
  have he : (∑ b, f b) = fun _ => (1 : ℝ) := by
    funext i
    simpa [sum_apply] using hf i
  have hv : point u (∑ b, m.velocity (f b)) = point u 0 := by
    rw [map_sum, map_zero]
    simp_rw [point_velocity]
    rw [← map_sum, ← map_sum, he]
    exact m.fixed 1
  filter_upwards [(point_eq u).mp hv] with i hi
  have hi' : ∑ b, m.velocity (f b) i = 0 := by simpa [sum_apply] using hi
  intro h
  simp only [line, sum_add_distrib, ← mul_sum, hi', hf, mul_zero, add_zero]

end Motion
end MathEconLib.Variation
