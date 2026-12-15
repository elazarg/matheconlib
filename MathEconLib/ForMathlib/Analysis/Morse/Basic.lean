/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.Morse.Face

/-!
# Morse

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

/-! Common linear perturbation of a finite family of smooth functions on boxes.
The same small parameter works for every face, including vertices. -/
noncomputable section
namespace MathEconLib.Morse
open Filter Set Topology
open scoped ContDiff
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
local notation "E" => I → ℝ

/-- The nonfree coordinates of a face are fixed at their upper or lower endpoints. -/
def endpoints (lo hi : E) (upper : Finset I) : E :=
  fun i => if i ∈ upper then hi i else lo i

/-- All critical points on a closed face, including its relative boundary. -/
def points (V : (E) → ℝ) (lo hi : E) (free upper : Finset I) : Set (E) :=
  {x | x ∈ Icc lo hi ∧ (∀ i, i ∉ free → x i = endpoints lo hi upper i) ∧
    Critical V free x}

/-- Genericity used in the level argument. The states are allowed to share
critical heights when their critical labels are identical. -/
structure Generic (V : S → (E) → ℝ) (lo hi : S → (E)) : Prop where
  regular : ∀ s a b x, x ∈ points (V s) (lo s) (hi s) a b → Nondegenerate (V s) a x
  interior : ∀ s a b x, x ∈ points (V s) (lo s) (hi s) a b →
    ∀ j ∈ a, lo s j < x j ∧ x j < hi s j
  finite : ∀ s a b, (points (V s) (lo s) (hi s) a b).Finite
  unique : ∀ s t a b c d x y, x ∈ points (V s) (lo s) (hi s) a b →
    y ∈ points (V t) (lo t) (hi t) c d → V s x = V t y → x = y

omit [DecidableEq I] in
private theorem generic_slice {F : (E) → (E)} (h : ContDiff ℝ 1 F) (i : I) (c : ℝ) :
    ∀ᶠ p in residual (E), ∀ x, F x = p → x i ≠ c := by
  let Z : Set (E) := {x | x i = c}
  have hz : IsClosed Z := isClosed_eq (continuous_apply i) continuous_const
  have he : interior Z = ∅ := by
    change interior ((Function.eval i : (E) → ℝ) ⁻¹' ({c} : Set ℝ)) = ∅
    rw [← (isOpenMap_eval i).preimage_interior_eq_interior_preimage (continuous_apply i),
      interior_singleton, preimage_empty]
  filter_upwards [generic_no_boundary h hz he] with p hp
  exact fun x hx hxi => hp x hxi hx

private theorem finite_points {U : (E) → ℝ} (h : ContDiff ℝ ∞ U)
    (lo hi : E) (a b : Finset I) {p : E}
    (hr : ∀ x, parameter U a (endpoints lo hi b) x = p →
      (fderiv ℝ (parameter U a (endpoints lo hi b)) x).det ≠ 0) :
    (points (tilt U p) lo hi a b).Finite := by
  let D := endpoints lo hi b
  let F := parameter U a D
  have hk : IsCompact (label a p '' Icc lo hi) :=
    isCompact_Icc.image (label_smooth a p).continuous
  have hf := finite_regular_fiber (parameter_smooth h a D) hr hk
  apply (hf.image (label a D)).subset
  intro x hx
  obtain ⟨hl, he⟩ := critical_parameter h hx.2.1 hx.2.2
  exact ⟨label a p x, ⟨⟨x, hx.1, rfl⟩, he⟩, hl⟩

private theorem generic_pair {U W : (E) → ℝ} (hu : ContDiff ℝ ∞ U) (hw : ContDiff ℝ ∞ W)
    (l₁ h₁ l₂ h₂ : E) (a b c d : Finset I) :
    ∀ᶠ p in residual (E), ∀ x y, x ∈ points (tilt U p) l₁ h₁ a b →
      y ∈ points (tilt W p) l₂ h₂ c d → tilt U p x = tilt W p y → x = y := by
  let B := endpoints l₁ h₁ b
  let D := endpoints l₂ h₂ d
  have he := generic_coincidence
    (parameter_smooth hu a B) (parameter_smooth hw c D)
    (L := fun x => linear (label a B x)) (M := fun y => linear (label c D y))
    (height_deriv hu a B) (height_deriv hw c D)
  filter_upwards [he] with p hp
  intro x y hx hy hxy
  obtain ⟨hx', fx⟩ := critical_parameter hu hx.2.1 hx.2.2
  obtain ⟨hy', fy⟩ := critical_parameter hw hy.2.1 hy.2.2
  have hv : height U a B (label a p x) = height W c D (label c p y) := by
    unfold height B D
    rw [fx, fy, hx', hy']
    exact hxy
  have hl := linear_injective (hp _ _ fx fy hv)
  exact hx'.symm.trans (hl.trans hy')

theorem generic_perturbation {U : S → (E) → ℝ} (h : ∀ s, ContDiff ℝ ∞ (U s))
    (lo hi : S → (E)) :
    ∀ᶠ p in residual (E), Generic (fun s => tilt (U s) p) lo hi := by
  let D (s : S) (b : Finset I) := endpoints (lo s) (hi s) b
  let F (s : S) (a b : Finset I) := parameter (U s) a (D s b)
  have hc (s : S) (a b : Finset I) : ContDiff ℝ 1 (F s a b) := parameter_smooth (h s) a _
  have hr : ∀ᶠ p in residual (E), ∀ s a b x, F s a b x = p →
      (fderiv ℝ (F s a b) x).det ≠ 0 :=
    eventually_all.mpr fun s => eventually_all.mpr fun a => eventually_all.mpr fun b =>
      generic_regular (hc s a b)
  have hb (v : S → (E)) : ∀ᶠ p in residual (E), ∀ s a b j x,
      F s a b x = p → x j ≠ v s j :=
    eventually_all.mpr fun s => eventually_all.mpr fun a => eventually_all.mpr fun b =>
      eventually_all.mpr fun j => generic_slice (hc s a b) j (v s j)
  have he : ∀ᶠ p in residual (E), ∀ s t a b c d x y,
      x ∈ points (tilt (U s) p) (lo s) (hi s) a b →
      y ∈ points (tilt (U t) p) (lo t) (hi t) c d →
      tilt (U s) p x = tilt (U t) p y → x = y :=
    eventually_all.mpr fun s => eventually_all.mpr fun t =>
      eventually_all.mpr fun a => eventually_all.mpr fun b =>
      eventually_all.mpr fun c => eventually_all.mpr fun d =>
        generic_pair (h s) (h t) _ _ _ _ a b c d
  filter_upwards [hr, hb lo, hb hi, he] with p hr' hl hh he'
  refine ⟨?_, ?_, fun s a b => finite_points (h s) _ _ a b (hr' s a b), he'⟩
  · intro s a b x hx
    obtain ⟨heq, hp⟩ := critical_parameter (h s) hx.2.1 hx.2.2
    have H := regular_nondegenerate (h s) a (D s b) _ p (hr' s a b _ hp)
    unfold D at H
    rw [heq] at H
    exact H
  · intro s a b x hx j hj
    obtain ⟨_, hp⟩ := critical_parameter (h s) hx.2.1 hx.2.2
    have h₁ := hl s a b j _ hp
    have h₂ := hh s a b j _ hp
    simp only [label, hj, ite_true] at h₁ h₂
    exact ⟨lt_of_le_of_ne (hx.1.1 j) h₁.symm, lt_of_le_of_ne (hx.1.2 j) h₂⟩

theorem exists_generic {U : S → (E) → ℝ} (h : ∀ s, ContDiff ℝ ∞ (U s))
    (lo hi : S → (E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : I → ℝ, ‖p‖ < ε ∧ Generic (fun s => tilt (U s) p) lo hi := by
  have hd : Dense {p | Generic (fun s => tilt (U s) p) lo hi} :=
    dense_of_mem_residual (generic_perturbation h lo hi)
  obtain ⟨p, hp, hg⟩ := hd.inter_open_nonempty (Metric.ball 0 ε) Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self hε⟩
  exact ⟨p, by simpa [Metric.mem_ball] using hp, hg⟩

omit [Fintype I] [Fintype S] in
/-- The nonfree normal derivatives cannot vanish. A zero would make
the same label critical on an adjacent larger face at a boundary point. -/
theorem Generic.normal_ne {V : S → (E) → ℝ} {lo hi : S → (E)}
    (hg : Generic V lo hi) {s : S} {a b : Finset I} {x : E}
    (hx : x ∈ points (V s) (lo s) (hi s) a b) {j : I} (hj : j ∉ a) :
    fderiv ℝ (V s) x (Pi.single j 1) ≠ 0 := by
  intro hz
  have hh : x ∈ points (V s) (lo s) (hi s) (insert j a) b := by
    refine ⟨hx.1, fun i hi' => hx.2.1 i (fun h => hi' (Finset.mem_insert_of_mem h)), ?_⟩
    intro i hi'
    rcases Finset.mem_insert.mp hi' with rfl | ha
    · exact hz
    · exact hx.2.2 i ha
  have hc := hg.interior s _ _ x hh j (Finset.mem_insert_self _ _)
  have he := hx.2.1 j hj
  unfold endpoints at he
  split at he
  · exact hc.2.ne he
  · exact hc.1.ne he.symm

/-- Critical values attained on faces of the boxes. -/
def heights (V : S → (E) → ℝ) (lo hi : S → (E)) : Set ℝ :=
  ⋃ s, ⋃ a, ⋃ b, (V s) '' points (V s) (lo s) (hi s) a b

theorem Generic.finite_heights {V : S → (E) → ℝ} {lo hi : S → (E)}
    (hg : Generic V lo hi) : (heights V lo hi).Finite :=
  finite_iUnion fun s => finite_iUnion fun a => finite_iUnion fun b =>
    (hg.finite s a b).image (V s)

end MathEconLib.Morse
