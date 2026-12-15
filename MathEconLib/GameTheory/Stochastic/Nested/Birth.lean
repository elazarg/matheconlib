/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Nested.Contact

/-!
# Nested Birth

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

/-! A common cutoff near the initial input. Pick one upper envelope
inside the potential gap neighborhood. Its exit estimates remain valid
for every nearby smaller increment with the same seed. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Nested.Birth
open Filter Topology Finset Discounted Occupation Index Morse Game.Top SharedContact

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s s₀ : S} {C H : Finset S} {η c b g r z : ℝ} {D : G.Data}
    {w : I → ℝ} {u v y : S → I → ℝ} {V : S → (I → ℝ) → ℝ}

theorem family_input (D : G.Data) (η : ℝ) (C : Finset S) (w : I → ℝ)
    (F : (I → ℝ) → ℝ) (z : ℝ) :
    Scheme.Family (fun v => scheme D η C w v F z) := by
  have hc (i : I) (t : S) : Continuous (fun v => delta C w v i t) := by
    by_cases ht : t ∈ C
    · simp only [delta,ht,↓reduceIte]
      exact continuous_const
    simp only [delta,ht,↓reduceIte]
    fun_prop
  refine ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ => continuous_const,?_,
    hc,fun _ _ => continuous_const,fun _ _ => continuous_const⟩
  intro i t
  by_cases hi : i ∈ members D η C w
  · simp only [scheme,hi,↓reduceIte,interp]
    exact (continuous_const.mul (hc i t)).add continuous_const
  simpa only [scheme,hi,↓reduceIte] using hc i t

/-- Truncating a small positive shift gives a common upper bound for
all nearby admissible inputs, even at a ceiling or solved state. -/
theorem envelope (hu : D.Inputs η u) {P : (S → I → ℝ) → Prop}
    (h : ∀ᶠ y in 𝓝 u, P y) :
    ∃ y, D.Inputs η y ∧ P y ∧ ∀ᶠ v in 𝓝 u, D.Inputs η v → v ≤ y := by
  classical
  let f (δ : ℝ) (t : S) (i : I) :=
    if G.Statewise t then D.v t i else min (G.B+1) (u t i + δ)
  have hc : Continuous f := by
    refine continuous_pi fun t => continuous_pi fun i => ?_
    by_cases ht : G.Statewise t
    · simp only [f,ht,↓reduceIte]
      exact continuous_const
    simp only [f,ht,↓reduceIte]
    fun_prop
  have h₀ : f 0 = u := by
    funext t i
    by_cases ht : G.Statewise t
    · simp [f,ht,(hu t).1 ht]
    simp [f,ht,min_eq_right (((hu t).2 ht) i).2]
  have hl : Tendsto f (𝓝[>] 0) (𝓝 u) := by
    have hh := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [h₀] at hh
  obtain ⟨δ,hδ,hd⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (hl.eventually h)).exists
  refine ⟨f δ,?_,hd,?_⟩
  · intro t
    refine ⟨fun ht => by funext i; simp [f,ht],fun ht i => ?_⟩
    obtain ⟨ha,hb⟩ := (hu t).2 ht i
    simp only [f,ht,↓reduceIte]
    exact ⟨le_min (ha.trans hb) (ha.trans (le_add_of_nonneg_right hδ.le)),min_le_left _ _⟩
  have all : ∀ᶠ v in 𝓝 u, ∀ t i, v t i ≤ u t i + δ := by
    refine eventually_all.mpr fun t => eventually_all.mpr fun i => ?_
    exact (((continuous_apply i).comp (continuous_apply t)).tendsto u).eventually
      (ge_mem_nhds (lt_add_of_pos_right _ hδ))
  filter_upwards [all] with v hv h' t i
  by_cases ht : G.Statewise t
  · simp [f,ht,(h' t).1 ht]
  simp only [f,ht,↓reduceIte]
  exact le_min (((h' t).2 ht) i).2 (hv t i)

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem delta_mono (h : v ≤ y) (i : I) (t : S) : delta C w v i t ≤ delta C w y i t := by
  unfold delta
  split
  · exact le_rfl
  exact sub_le_sub (h t i) le_rfl

theorem envelope_tests (B : Block D η c V H C b w u) (hs₀ : s₀ ∈ C)
    (hy : D.Inputs η y) (hg : 0 < g) (gap : SeedGap G D η V C w y b g) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ hr : 0 < r, ∀ v ≤ y, D.Inputs η v →
      SeedGap G D η V C w v b g → ∀ s ∈ C,
      ((scheme D η C w v (V s₀) 1).game r hr).Tested G C s := by
  let L := fun v => scheme D η C w v (V s₀) 1
  obtain ⟨M,hM,hb⟩ := (L y).bounded
  have av : (L y).book.Valid G D.m η w C := valid B hs₀ hy hg gap
  filter_upwards [Scheme.common_tests av hg hM] with r tests hr v hle hv gv s hs
  have ok : (L v).Ready G D.m η w C g :=
    ready B hs₀ hv (Set.right_mem_Icc.mpr zero_le_one) hg gv
  have bd : (L v).Bounded M := fun i t => (delta_mono hle i t).trans (hb i t)
  let F : Scheme I S := { L v with
    book := (L y).book
    seed_nonneg := (L y).seed_nonneg
    diagonal := fun _ => rfl }
  have corr : F.Correct D.m η w C := by
    refine ⟨ok.tight,ok.vanish,ok.ray,ok.floor,fun i hi t => ?_⟩
    exact ⟨delta_mono hle i t,(ok.floor i t).2.trans (delta_mono hle i t),le_rfl⟩
  have hi : F.High G D.m η w C g M := ok.rates.high ok.toCorrect ok.sup bd
  exact tests hr F rfl w le_rfl corr hi s hs

variable [∀ s i, Nonempty (A s i)]
variable {U W : S → Set (I → ℝ)} {n : S → ℝ} {F : Phase D η c V b U n w H u W}

theorem carries_near (h : F.Birth C) (hs : s ∈ C) (hs₀ : s₀ ∈ C) (hg : 0 < g)
    (gap : ∀ᶠ v in 𝓝 u, SeedGap G D η V C w v b g) :
    ∀ᶠ v in 𝓝 u, D.Inputs η v → (scheme D η C w v (V s₀) 1).Carries G C s (n s) := by
  obtain ⟨y,hy,gy,near⟩ := envelope h.1.inputs gap
  let Z := {v | v ≤ y ∧ D.Inputs η v ∧ SeedGap G D η V C w v b g}
  have hu : u ∈ Z :=
    ⟨near.self_of_nhds h.1.inputs,h.1.inputs,gap.self_of_nhds⟩
  have tests := envelope_tests h.1 hs₀ hy hg gy
  have hn := Scheme.nearby (β := fun _ => w) (D := D) (η := η)
    (family_input D η C w (V s₀) 1) hs Z hu
    (fun v hv => correct h.1 hv.2.1 (Set.right_mem_Icc.mpr zero_le_one) (V s₀))
    (tests.mono fun r hr hr' v hv => hr hr' v hv.1 hv.2.1 hv.2.2 s hs)
  filter_upwards [near,gap,hn] with v h₁ h₂ h₃ hv
  exact (h₃ ⟨h₁ hv,hv,h₂⟩ (n s)).mpr (carries_one h hs hs₀ hg gap.self_of_nhds)

end MathEconLib.GameTheory.Stochastic.Game.Nested.Birth

namespace MathEconLib.GameTheory.Stochastic.Game.Phase.Birth
open Filter Topology Nested Nested.Birth SharedContact

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {s₀ : S} {C H : Finset S} {η c b : ℝ} {D : G.Data}
    {w : I → ℝ} {u : S → I → ℝ} {V : S → (I → ℝ) → ℝ}
    {U W : S → Set (I → ℝ)} {n : S → ℝ} {F : Phase D η c V b U n w H u W}

/-- The seed cutoff and the gap are uniform under small admissible
changes of all exterior inputs. The values of the input on the birth
set can be replaced by w without changing any seed increment. -/
theorem start_near (h : F.Birth C) (hs₀ : s₀ ∈ C) :
    ∃ g : ℝ, 0 < g ∧ ∀ᶠ v in 𝓝 u, D.Inputs η v →
      (scheme D η C w v (V s₀) 1).Ready G D.m η w C g ∧
      (∀ s ∈ C, (scheme D η C w v (V s₀) 1).Carries G C s (n s)) ∧
      SeedGap G D η V C w v b g := by
  obtain ⟨g,hg,gap⟩ := h.1.seed_gap
  have carry : ∀ᶠ v in 𝓝 u, ∀ s ∈ C, D.Inputs η v →
      (scheme D η C w v (V s₀) 1).Carries G C s (n s) :=
    eventually_all.mpr fun s => eventually_all.mpr fun hs => carries_near h hs hs₀ hg gap
  refine ⟨g,hg,?_⟩
  filter_upwards [gap,carry] with v hv hcarry hinput
  exact ⟨ready h.1 hs₀ hinput (Set.right_mem_Icc.mpr zero_le_one) hg hv,
    fun s hs => hcarry s hs hinput,hv⟩

theorem start (h : F.Birth C) (hs₀ : s₀ ∈ C) :
    ∃ g : ℝ, 0 < g ∧ ∀ᶠ v in 𝓝 u, D.Inputs η v → (∀ t ∈ C, v t = w) →
      (scheme D η C w v (V s₀) 1).Ready G D.m η w C g ∧
      (∀ s ∈ C, (scheme D η C w v (V s₀) 1).Carries G C s (n s)) ∧
      SeedGap G D η V C w v b g := by
  obtain ⟨g,hg,near⟩ := h.start_near hs₀
  exact ⟨g,hg,near.mono (fun _ hv hi _ => hv hi)⟩

end MathEconLib.GameTheory.Stochastic.Game.Phase.Birth
end

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Nested.Birth
open Filter Topology Finset Discounted Occupation Index Morse Game.Top SharedContact
open scoped ContDiff
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s s₀ : S} {C H : Finset S} {η c b g r z : ℝ} {D : G.Data}
    {w α : I → ℝ} {u v E : S → I → ℝ} {V : S → (I → ℝ) → ℝ}
    {y : I → I → ℝ}

/-! Continuation of the birth indices to the open components just above
the event. The account uses a fixed upper envelope of all nearby exterior
inputs, while the actual payoffs and the free contacts move. -/
section
/-- Parameters used to follow the appearance of a new component. -/
abbrev Args (I S : Type) := (I → ℝ) × (I → I → ℝ) × (S → I → ℝ)

/-- Free owners use the derivative at their own point. On a frozen
owner the point remains the seed. -/
def rise (D : G.Data) (η : ℝ) (C : Finset S) (w : I → ℝ) (E : S → I → ℝ)
    (Q : (I → ℝ) → ℝ) (p : Args I S) : Scheme I S where
  book := Account.initial C (members D η C w) (seedWeights Q w) (delta C w E)
  low i := if i ∈ members D η C w then Scheme.delta D.m η p.1 i
    else delta C p.1 p.2.2 i
  high := delta C p.1 p.2.2
  ray _ := outside C
  row i := weights Q (p.2.1 i) i (seedWeights Q w)
  seed_nonneg := seedWeights_nonneg _ _
  row_nonneg i := weights_nonneg _ _ _ (seedWeights_nonneg _ _ i)
  diagonal _ := weights_self _ _ _ _

theorem rise_family (D : G.Data) (η : ℝ) (C : Finset S) (w : I → ℝ)
    (E : S → I → ℝ) {Q : (I → ℝ) → ℝ} (hQ : ContDiff ℝ ∞ Q) :
    Scheme.Family (rise D η C w E Q) := by
  have hc (i : I) (t : S) : Continuous (fun p : Args I S => delta C p.1 p.2.2 i t) := by
    by_cases ht : t ∈ C
    · simp only [delta,ht,↓reduceIte]
      exact continuous_const
    simp only [delta,ht,↓reduceIte]
    fun_prop
  refine ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ => continuous_const,?_,
    hc,fun _ _ => continuous_const,?_⟩
  · intro i t
    by_cases hi : i ∈ members D η C w
    · simp only [rise,hi,↓reduceIte,Scheme.delta]
      fun_prop
    simpa only [rise,hi,↓reduceIte] using hc i t
  intro i j
  exact (continuous_apply j).comp ((continuous_weights hQ i (seedWeights Q w)).comp
    ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))

omit [Fintype I] [Fintype S] in
theorem weights_seed (Q : (I → ℝ) → ℝ) (w : I → ℝ) (i : I) :
    weights Q w i (seedWeights Q w) = seedWeights Q w := by
  funext j
  by_cases h : j = i
  · subst j
    exact weights_self _ _ _ _
  simp [weights,h]

theorem rise_game (D : G.Data) (η : ℝ) (C : Finset S) (w : I → ℝ)
    (E u : S → I → ℝ) (Q : (I → ℝ) → ℝ) (hr : 0 < r) :
    (rise D η C w E Q (w,fun _ => w,u)).game r hr = (scheme D η C w u Q 1).game r hr := by
  have hel : (rise D η C w E Q (w,fun _ => w,u)).low = (scheme D η C w u Q 1).low := by
    funext i t
    by_cases hi : i ∈ members D η C w <;>
      simp only [rise,scheme,hi,↓reduceIte,interp_one,Scheme.delta,Data.lo]
  unfold Scheme.game
  rw [hel]
  simp only [Scheme.price,rise,scheme,weights_seed]
  rfl

/-- Conditions for the uniform cutoff. The frozen points are equal
to the birth point and all other points have height at least the birth
level. The contacts need not be continuous functions of the level. -/
structure Moving (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ) (b : ℝ)
    (C : Finset S) (w : I → ℝ) (E : S → I → ℝ) (g : ℝ)
    (α : I → ℝ) (y : I → I → ℝ) (v : S → I → ℝ) : Prop where
  input : D.Inputs η v
  limit : v ≤ E
  gap : SeedGap G D η V C w v b g
  le : α ≤ w
  lower : ∀ s ∈ C, D.lo η s ≤ α
  strict : ∀ i, i ∉ members D η C w → ∀ s ∈ C, D.lo η s i < α i
  frozen : ∀ i ∈ members D η C w, y i = w
  above : ∀ i, α ≤ y i
  owner : ∀ i, y i i = α i
  share : ∀ i, i ∉ members D η C w → SharedContact D η c V C (y i)
  face : ∀ i, i ∉ members D η C w → ∀ s ∈ C, Facing (V s) (D.lo η s) (G.high s) i (y i)
  height : ∀ i, i ∉ members D η C w → ∀ s ∈ C, b ≤ V s (y i)

theorem moving_base (B : Block D η c V H C b w u) (hle : u ≤ E)
    (gap : SeedGap G D η V C w u b g) :
    Moving D η c V b C w E g w (fun _ => w) u := by
  have hs (i : I) (hi : i ∉ members D η C w) (s : S) (h : s ∈ C) :
      D.lo η s i < w i := lt_of_le_of_ne ((B.bounds h).1 i)
    (fun e => hi ((mem_iff B h i).mpr e.symm))
  refine ⟨B.inputs,hle,gap,le_rfl,fun _ h => (B.bounds h).1,hs,
    fun _ _ => rfl,fun _ => le_rfl,fun _ => rfl,fun _ _ => B.region.contact,?_,
    fun _ _ s h => (B.level s (B.sub h)).ge⟩
  intro i hi s h
  have stat := B.stat s (B.sub h)
  exact ⟨B.bounds h,stat.down (hs i hi s h),fun _ _ hh => stat.up hh,fun _ hh => stat.down hh⟩

namespace Moving
variable (h : Moving D η c V b C w E g α y v)
include h

theorem fixed (i : I) (hi : i ∈ members D η C w) : α i = w i := by
  rw [← h.owner i,h.frozen i hi]

theorem tight (B : Block D η c V H C b w u)
    (i : I) (hi : i ∈ members D η C w) (s : S) (hs : s ∈ C) :
    α i = D.lo η s i := (h.fixed i hi).trans ((mem_iff B hs i).mp hi)

theorem correct (B : Block D η c V H C b w u) (Q : (I → ℝ) → ℝ) :
    (rise D η C w E Q (α,y,v)).Correct D.m η α C := by
  have hl (i : I) (t : S) : Scheme.delta D.m η α i t ≤ delta C α v i t := by
    unfold delta
    split
    · exact sub_nonpos.mpr (h.lower t ‹_› i)
    exact sub_le_sub ((h.input.box B.land.small.1.le t i).1) le_rfl
  refine ⟨?_,?_,fun _ _ => ⟨le_rfl,le_rfl⟩,?_,?_⟩
  · intro i hi t ht
    have eq := h.tight B i hi t ht
    unfold Data.lo at eq
    linarith only [eq]
  · intro i t ht
    by_cases hi : i ∈ members D η C w
    · simp only [rise,hi,↓reduceIte,Scheme.delta,delta,ht,outside]
      exact ⟨sub_eq_zero.mpr (h.tight B i hi t ht).symm,trivial,trivial⟩
    simp [rise,delta,hi,ht,outside]
  · intro i t
    rw [show D.m t i - (α i + η) = Scheme.delta D.m η α i t by unfold Scheme.delta; ring]
    by_cases hi : i ∈ members D η C w
    · simpa only [rise,hi,↓reduceIte] using And.intro
        (le_refl (Scheme.delta D.m η α i t)) (hl i t)
    simpa only [rise,hi,↓reduceIte] using And.intro (hl i t) (le_refl (delta C α v i t))
  intro i hi t
  have le : delta C α v i t ≤ delta C w E i t := by
    unfold delta
    split
    · exact le_rfl
    exact sub_le_sub (h.limit t i) (h.fixed i hi).ge
  have low : (rise D η C w E Q (α,y,v)).low i t ≤ delta C α v i t := by
    simp only [rise,ite_eq_left (show i ∈ members D η C w from hi)]
    exact hl i t
  exact ⟨le,low.trans le,le_rfl⟩

theorem free_row {i : I} (hi : i ∉ members D η C w) (hs₀ : s₀ ∈ C) (hs : s ∈ C) :
    (rise D η C w E (V s₀) (α,y,v)).row i =
      weights (V s) (y i) i (seedWeights (V s₀) w) :=
  weights_congr ((h.share i hi).agree s hs s₀ hs₀) i _

theorem frozen_row (B : Block D η c V H C b w u)
    {i : I} (hi : i ∈ members D η C w) (hs₀ : s₀ ∈ C) (hs : s ∈ C) :
    (rise D η C w E (V s₀) (α,y,v)).row i = seedWeights (V s) w := by
  simp only [rise,h.frozen i hi,weights_seed]
  exact same_seed B hs₀ hs

theorem support_rows (B : Block D η c V H C b w u) (hs₀ : s₀ ∈ C) :
    (rise D η C w E (V s₀) (α,y,v)).Supported := by
  intro i hi k
  have hz : seedWeights (V s₀) w i = 0 := by_contra (fun hn => hi (support B hs₀ i hn))
  by_cases hk : k ∈ members D η C w
  · rw [h.frozen_row B hk hs₀ hs₀,hz]
  rw [h.free_row hk hs₀ hs₀]
  by_cases he : i = k
  · subst k
    rw [weights_self,hz]
  exact (h.face k hk s₀ hs₀).weight_zero he
    ((h.strict i hi s₀ hs₀).trans_le (h.above k i)) _

theorem rates (B : Block D η c V H C b w u) (hs₀ : s₀ ∈ C) :
    (rise D η C w E (V s₀) (α,y,v)).Rates G D.m η α C g := by
  let L := rise D η C w E (V s₀) (α,y,v)
  have hc := h.correct B (V s₀)
  intro k s hs x hx d zero
  have he : L.changed k k = delta C α v k := Function.update_self _ _ _
  have hz (i : I) (hi : i ≠ k) (t : S) (ht : t ∈ C) : L.changed k i t = 0 := by
    rw [Scheme.changed,Function.update_of_ne hi]
    exact (hc.vanish i t ht).1
  have hf (i : I) (hi : i ≠ k) (t : S) (ht : t ∉ C) : L.changed k i t ≤ v t i - α i := by
    rw [Scheme.changed,Function.update_of_ne hi]
    exact (hc.floor i t).2.trans_eq (by simp [rise,delta,ht])
  change ∑ i, (rise D η C w E (V s₀) (α,y,v)).row k i *
    (G.response x k d).mean (L.changed k i) ≤ _
  by_cases hk : k ∈ members D η C w
  · rw [h.frozen_row B hk hs₀ hs]
    refine B.region.contact.seed_owner_bound (k := k) (d := d) (f := L.changed k)
      hs h.input h.le (h.lower s hs) (B.stat s (B.sub hs)) (h.fixed _ hk).symm he
      (fun i hi _ => hz i hi) (fun i hi _ => hf i hi) hx ?_ ?_
    · rw [he]
      exact zero
    rw [B.level s (B.sub hs)]
    exact h.gap
  rw [h.free_row hk hs₀ hs]
  refine le_trans ((h.share k hk).owner_raw (k := k) (d := d) (f := L.changed k)
    (seed := seedWeights (V s₀) w) hs h.input (h.above k) (h.lower s hs)
    (h.face k hk s hs) (h.owner k) he (fun i hi _ => hz i hi)
    (fun i hi _ => hf i hi) hx ?_) ?_
  · rw [he]
    exact zero
  refine le_trans ?_ ((h.gap α h.le s hs x hx).1 k d)
  apply Law.mono
  intro t
  split
  · exact le_rfl
  exact sub_le_sub le_rfl (h.height k hk s hs)

theorem ready (B : Block D η c V H C b w u) (hs₀ : s₀ ∈ C) (hg : 0 < g)
    (hE : D.Inputs η E) (gE : SeedGap G D η V C w E b g) :
    (rise D η C w E (V s₀) (α,y,v)).Ready G D.m η α C g :=
  ⟨h.correct B _,h.support_rows B hs₀,(valid B hs₀ hE hg gE).weaken h.le,
    h.rates B hs₀,hg⟩

end Moving
end

/-! First fix a positive cutoff shared by every admissible nearby
system. At this cutoff the allocated index is locally constant. -/
section
theorem Moving.bounded (h : Moving D η c V b C w E g α y v)
    (B : Block D η c V H C b w u) (hs₀ : s₀ ∈ C) :
    (rise D η C w E (V s₀) (α,y,v)).Bounded (2 * (G.B+1)) := by
  have ha : α ∈ D.box η s₀ := by
    rw [Data.box_eq]
    exact ⟨h.lower _ hs₀,h.le.trans (B.bounds hs₀).2⟩
  intro i t
  change delta C α v i t ≤ _
  unfold delta
  split
  · linarith only [G.nonneg]
  have hv := (h.input.box B.land.small.1.le t i).2
  have hl := (abs_le.mp (D.box_abs B.land.small.2.le ha i)).1
  linarith only [hv,hl]

variable [∀ s i, Nonempty (A s i)]
variable {U W Y : S → Set (I → ℝ)} {n : S → ℝ} {F : Phase D η c V b U n w H u W}

theorem rise_carries (h : F.Birth C) (hs₀ : s₀ ∈ C) (hg : 0 < g)
    (hE : D.Inputs η E) (gE : SeedGap G D η V C w E b g)
    (hle : u ≤ E) (gap : SeedGap G D η V C w u b g) :
    ∀ᶠ p in 𝓝 ((w,fun _ => w,u) : Args I S), Moving D η c V b C w E g p.1 p.2.1 p.2.2 →
      ∀ s ∈ C, (rise D η C w E (V s₀) p).Carries G C s (n s) := by
  let L := rise D η C w E (V s₀)
  let p₀ : Args I S := (w,fun _ => w,u)
  let Z := {p : Args I S | Moving D η c V b C w E g p.1 p.2.1 p.2.2}
  have base : p₀ ∈ Z := moving_base h.1 hle gap
  have ok (p : Args I S) (hp : p ∈ Z) : (L p).Ready G D.m η p.1 C g :=
    Moving.ready hp h.1 hs₀ hg hE gE
  have test : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ hr : 0 < r, ∀ p ∈ Z, ∀ s ∈ C,
      ((L p).game r hr).Tested G C s := by
    have hm : 0 ≤ 2 * (G.B+1) := by linarith only [G.nonneg]
    filter_upwards [Scheme.common_tests (valid h.1 hs₀ hE hg gE) hg hm] with r tests hr p hp
    exact tests hr (L p) rfl p.1 (Moving.le hp) (ok p hp).toCorrect
      ((ok p hp).rates.high (ok p hp).toCorrect (ok p hp).sup (Moving.bounded hp h.1 hs₀))
  have start (s : S) (hs : s ∈ C) : (L p₀).Carries G C s (n s) := by
    filter_upwards [carries_one h hs hs₀ hg gap] with r hr hpos
    dsimp only [L,p₀]
    rw [rise_game]
    exact hr hpos
  have near : ∀ᶠ p in 𝓝 p₀, ∀ s ∈ C, p ∈ Z → (L p).Carries G C s (n s) := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun hs => ?_
    have nh := Scheme.nearby (β := Prod.fst) (D := D) (η := η)
      (rise_family D η C w E (h.1.land.potential.smooth s₀)) hs Z base
      (fun p hp => (ok p hp).toCorrect) (test.mono (fun _ ht hr p hp => ht hr p hp s hs))
    exact nh.mono fun _ hv hp => (hv hp (n s)).mpr (start s hs)
  exact near.mono fun _ hp hm s hs => hp s hs hm

/-- Uniform neighborhoods for the three independently moving inputs. -/
theorem rise_near (h : F.Birth C) (hs₀ : s₀ ∈ C) :
    ∃ (E : S → I → ℝ) (g : ℝ) (Q : Set (I → ℝ)) (T : Set (I → I → ℝ))
      (R : Set (S → I → ℝ)), Q ∈ 𝓝 w ∧ T ∈ 𝓝 (fun _ => w) ∧ R ∈ 𝓝 u ∧
      (∀ v ∈ R, D.Inputs η v → v ≤ E ∧ SeedGap G D η V C w v b g) ∧
      ∀ α ∈ Q, ∀ y ∈ T, ∀ v ∈ R, Moving D η c V b C w E g α y v →
        (rise D η C w E (V s₀) (α,y,v)).Ready G D.m η α C g ∧
        ∀ s ∈ C, (rise D η C w E (V s₀) (α,y,v)).Carries G C s (n s) := by
  obtain ⟨g,hg,gap⟩ := h.1.seed_gap
  obtain ⟨E,hE,gE,le⟩ := envelope h.1.inputs gap
  have near := rise_carries h hs₀ hg hE gE (le.self_of_nhds h.1.inputs) gap.self_of_nhds
  rw [nhds_prod_eq,nhds_prod_eq] at near
  obtain ⟨Q,hQ,O,hO,ho⟩ := mem_prod_iff.mp near
  obtain ⟨T,hT,R,hR,hsub⟩ := mem_prod_iff.mp hO
  refine ⟨E,g,Q,T,R ∩ {v | D.Inputs η v → v ≤ E} ∩ {v | SeedGap G D η V C w v b g},
    hQ,hT,inter_mem (inter_mem hR le) gap,fun _ hv hi => ⟨hv.1.2 hi,hv.2⟩,?_⟩
  intro α hα y hy v hv hm
  exact ⟨hm.ready h.1 hs₀ hg hE gE,@ho (α,y,v) ⟨hα,hsub ⟨hy,hv.1.1⟩⟩ hm⟩
end

end MathEconLib.GameTheory.Stochastic.Game.Nested.Birth
end

/-! Every upper tuple has interior exterior witnesses close to the
reference input. The closures over the birth class all tend to the
singleton. This controls every choice of minimizing contacts. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Nested.Birth
open Filter Topology Finset Discounted Occupation Index Morse Game.Top SharedContact
open scoped ContDiff
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s s₀ : S} {C H : Finset S} {η c b g r z : ℝ} {D : G.Data}
    {w α : I → ℝ} {u v E : S → I → ℝ} {V : S → (I → ℝ) → ℝ}
    {y : I → I → ℝ}

variable [∀ s i, Nonempty (A s i)]
variable {U W Y : S → Set (I → ℝ)} {n : S → ℝ} {F : Phase D η c V b U n w H u W}

theorem close_exterior (F : Phase D η c V b U n w H u W)
    (tu : D.Tuple η V r Y) (sub : U ≤ Y) (C : Finset S)
    {R : Set (S → I → ℝ)} (hR : R ∈ 𝓝 u) :
    ∃ v ∈ R, D.Inputs η v ∧ Guardian.Exterior D η Y C v := by
  let T (s : S) := {z | z ∈ Y s ∧ (¬ G.Statewise s → z ∈ interior (D.box η s))}
  have app : u ∈ closure (Set.univ.pi T) := by
    rw [closure_pi_set]
    intro s _
    have hu := sub s (F.mem s)
    by_cases h : G.Statewise s
    · exact subset_closure ⟨hu,fun hn => (hn h).elim⟩
    refine mem_closure_iff_nhds.mpr fun M hM => ?_
    obtain ⟨z,hz,hz',hint⟩ := F.land.interior_label ((tu s).2 h)
      (subset_closure hu) hM
    exact ⟨z,hz',hz,fun _ => hint⟩
  obtain ⟨v,hv,hv'⟩ := mem_closure_iff_nhds.mp app R hR
  have inside (s : S) := hv' s (Set.mem_univ _)
  have inp := tu.inputs (fun s => (inside s).1)
  exact ⟨v,hv,inp,fun s _ => ⟨(inp s).1,fun hs => ⟨(inside s).1,(inside s).2 hs⟩⟩⟩

theorem upper_geometry (h : F.Birth C) (hs₀ : s₀ ∈ C)
    {Q : Set (I → ℝ)} {T : Set (I → I → ℝ)} (hQ : Q ∈ 𝓝 w) (hT : T ∈ 𝓝 (fun _ => w)) :
    ∀ᶠ r in 𝓝[>] b, ∀ Y, D.Tuple η V r Y → U ≤ Y →
      (∀ s ∈ C, ∀ t ∈ C, Y s = Y t) ∧ (∀ s ∈ C, w ∈ Y s) ∧
      ∃ α ∈ Q, (∀ s ∈ C, Minima (Y s) α) ∧
        (∀ i, i ∉ members D η C w → ∀ s ∈ C, D.lo η s i < α i) ∧
        (∀ y : I → I → ℝ, (∀ i, y i ∈ closure (Y s₀)) → y ∈ T) ∧
        ∀ x ∈ closure (Y s₀), SharedContact D η c V C x := by
  have B := h.1
  have ns (s : S) (hs : s ∈ C) := B.unsolved s (B.sub hs)
  have top (s : S) (hs : s ∈ C) :
      ({w} : Set (I → ℝ)) ∈ parts (through (V s) (D.lo η s) (G.high s) b) := by
    rw [← h.2.1 s hs]
    exact (F.event.upper s).2 (ns s hs)
  have minw : Minima ({w} : Set (I → ℝ)) w := by
    refine ⟨fun z hz => ?_,fun _ => ⟨w,subset_closure rfl,rfl⟩⟩
    rw [closure_singleton,Set.mem_singleton_iff] at hz
    exact hz.ge
  have same := B.region.upper_common top minw (fun _ hs => B.shared_floor hs)
  have mins := B.land.upper_near (top s₀ hs₀) minw hQ
  have floors : ∀ᶠ r in 𝓝[>] b, ∀ s ∈ C, ∀ X ∈ parts (below (V s) (D.lo η s) (G.high s) r),
      ({w} ∩ X : Set (I → ℝ)).Nonempty → ∀ β, Minima X β →
        ∀ i, β i = D.lo η s i ↔ w i = D.lo η s i :=
    eventually_all.mpr fun s => eventually_all.mpr fun hs =>
      B.land.upper_floors (top s hs) minw
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp hT
  let O := {x | ∀ s ∈ C, ∀ t ∈ C, V t x = V s x}
  have hw : O ∈ 𝓝 w := by
    change ∀ᶠ x in 𝓝 w, ∀ s ∈ C, ∀ t ∈ C, V t x = V s x
    exact eventually_all.mpr fun _ => eventually_all.mpr fun hs =>
      eventually_all.mpr fun _ => eventually_all.mpr fun ht => B.agree ht hs
  have clos := upper_part_subset (B.land.potential.smooth s₀).continuous (top s₀ hs₀)
    (B.land.generic.finite_through B.land.potential.smooth s₀ b)
    (Metric.isOpen_ball.inter (isOpen_interior (s := O)))
    (Set.singleton_subset_iff.mpr ⟨Metric.mem_ball_self hd,mem_interior_iff_mem_nhds.mpr hw⟩)
  filter_upwards [same,mins,floors,mem_nhdsWithin_of_mem_nhds clos] with r hsame hm hf hc
  intro Y tu sub
  have strict (s : S) (hs : s ∈ C) := (tu s).2 (ns s hs)
  have mem (s : S) (hs : s ∈ C) : w ∈ Y s :=
    sub s (by rw [h.2.1 s hs]; exact rfl)
  have hit (s : S) (hs : s ∈ C) : ({w} ∩ Y s : Set (I → ℝ)).Nonempty :=
    ⟨w,rfl,mem s hs⟩
  have eq (s : S) (hs : s ∈ C) (t : S) (ht : t ∈ C) : Y s = Y t :=
    hsame s hs t ht _ (strict s hs) _ (strict t ht) (hit s hs) (hit t ht)
  obtain ⟨α,hα⟩ := part_minima (strict s₀ hs₀)
  have hall (s : S) (hs : s ∈ C) : Minima (Y s) α := by rwa [eq s hs s₀ hs₀]
  have near := hc _ (strict s₀ hs₀) (hit s₀ hs₀)
  refine ⟨eq,mem,α,hm _ (strict s₀ hs₀) (hit s₀ hs₀) α hα,hall,?_,?_,?_⟩
  · intro i hi s hs
    have low := ((hall s hs).bounds ((part_subset (strict s hs)).trans Set.inter_subset_left)).1 i
    exact lt_of_le_of_ne low (fun he => hi ((mem_iff B hs i).mpr
      ((hf s hs _ (strict s hs) (hit s hs) α (hall s hs) i).mp he.symm)))
  · intro y hy
    refine hd' ?_
    rw [Metric.mem_ball,dist_eq_norm]
    exact (pi_norm_lt_iff hd).mpr fun i => by
      simpa only [Metric.mem_ball,dist_eq_norm,Pi.sub_apply] using (near (hy i)).1
  intro x hx
  refine ⟨B.land,ns,?_,?_⟩
  · intro s hs
    rw [Data.box_eq]
    exact closure_minimal ((part_subset (strict s hs)).trans Set.inter_subset_left)
      isClosed_Icc (by rwa [eq s hs s₀ hs₀])
  intro s hs t ht
  exact (show ∀ᶠ z in 𝓝 x, z ∈ O from mem_interior_iff_mem_nhds.mp (near hx).2).mono
    fun _ hz => hz s hs t ht

end MathEconLib.GameTheory.Stochastic.Game.Nested.Birth

namespace MathEconLib.GameTheory.Stochastic.Game.Phase.Birth
open Filter Topology Nested Nested.Birth SharedContact Morse

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)] [∀ s i, Nonempty (A s i)]
variable {G : Game A} {C H : Finset S} {η c b : ℝ} {D : G.Data}
    {w : I → ℝ} {u : S → I → ℝ} {V : S → (I → ℝ) → ℝ}
    {U W : S → Set (I → ℝ)} {n : S → ℝ} {F : Phase D η c V b U n w H u W}

/-- The initial file in every sufficiently close upper tuple. The
class may still need a neutral contraction at the lower threshold. -/
theorem upper (h : F.Birth C) :
    ∀ᶠ r in 𝓝[>] b, ∀ Y, D.Tuple η V r Y → U ≤ Y →
      ∃ (α : I → ℝ) (P : File I S) (g : ℝ), P.State D η Y α C n g ∧
        P.Contacts D η V r Y C ∧ P.plan.Covered D.m η α C ∧
        (∀ s ∈ C, Minima (Y s) α) ∧ (∀ s ∈ C, ∀ t ∈ C, Y s = Y t) ∧
        (∀ k, k ∉ P.plan.book.members → SharedContact D η c V C (P.pt k)) := by
  obtain ⟨s₀,hs₀⟩ := h.1.bottom.1
  obtain ⟨E,g,Q,T,R,hQ,hT,hR,ext,near⟩ := rise_near h hs₀
  filter_upwards [upper_geometry h hs₀ hQ hT,self_mem_nhdsWithin] with r hx hr
  intro Y tu sub
  obtain ⟨same,mem,α,hα,hm,strict,small,share⟩ := hx Y tu sub
  obtain ⟨v,hv,inp,hext⟩ := close_exterior F tu sub C hR
  obtain ⟨lim,gap⟩ := ext v hv inp
  have B := h.1
  have lo (s : S) (hs : s ∈ C) : D.lo η s ≤ α :=
    ((hm s hs).bounds ((part_subset ((tu s).2 (B.unsolved s (B.sub hs)))).trans
      Set.inter_subset_left)).1
  have le : α ≤ w := (hm s₀ hs₀).lower _ (subset_closure (mem s₀ hs₀))
  have fixed (k : I) (hk : k ∈ members D η C w) : w k = α k :=
    le_antisymm (((mem_iff B hs₀ k).mp hk).trans_le (lo s₀ hs₀ k)) (le k)
  have ex (k : I) : ∃ z ∈ closure (Y s₀), z k = α k ∧ (k ∈ members D η C w → z = w) := by
    by_cases hk : k ∈ members D η C w
    · exact ⟨w,subset_closure (mem s₀ hs₀),fixed k hk,fun _ => rfl⟩
    obtain ⟨z,hz,hkz⟩ := (hm s₀ hs₀).attain k
    exact ⟨z,hz,hkz,fun h => (hk h).elim⟩
  choose y hy own fr using ex
  have point (k : I) (s : S) (hs : s ∈ C) : y k ∈ closure (Y s) := by
    rw [same s hs s₀ hs₀]
    exact hy k
  have facts (k : I) (hk : k ∉ members D η C w) (s : S) (hs : s ∈ C) :
      Facing (V s) (D.lo η s) (G.high s) k (y k) ∧ V s (y k) = r := by
    have hc := (tu s).2 (B.unsolved s (B.sub hs))
    have sm := B.land.potential.smooth s
    have low (z : I → ℝ) (hz : z ∈ Y s) : y k k < z k :=
      (own k).trans_lt ((hm s hs).strict sm.continuous hc (strict k hk s hs) z hz)
    exact ⟨facing sm hc (point k s hs) low,contact_height sm.continuous hc (point k s hs) low⟩
  have move : Moving D η c V b C w E g α y v :=
    ⟨inp,lim,gap,le,lo,strict,fr,fun k => (hm s₀ hs₀).lower _ (hy k),own,
      fun k _ => share _ (hy k),fun k hk s hs => (facts k hk s hs).1,
      fun k hk s hs => le_of_lt (lt_of_lt_of_eq hr (facts k hk s hs).2.symm)⟩
  obtain ⟨ok,carry⟩ := near α hα y (small y hy) v hv move
  let P : File I S := ⟨rise D η C w E (V s₀) (α,y,v),fun _ => C,fun _ => v,y⟩
  have st : P.State D η Y α C n g := by
    refine ⟨B.bottom.1,Finset.Subset.refl _,ok,carry,fun _ => Finset.Subset.refl _,
      fun _ s hs => B.unsolved s (B.sub hs),fun _ => inp,fun _ => hext,
      fun _ _ => rfl,?_,own,move.above,fun _ => rfl,fun _ _ => rfl,?_,?_⟩
    · intro i hi t ht
      change y i ∈ Y t
      rw [fr i hi]
      exact mem _ ht
    · intro i hi
      exact ite_eq_left (show i ∈ members D η C w from hi)
    intro i hi
    exact ite_eq_right (show i ∉ members D η C w from hi)
  have contacts : P.Contacts D η V r Y C :=
    ⟨fun k _ => point k,move.face,fun k hk s hs => (facts k hk s hs).2,
      fun _ hk _ hs => move.free_row hk hs₀ hs⟩
  refine ⟨α,P,g,st,contacts,?_,hm,same,move.share⟩
  intro k hk s hs
  have hlt := strict k hk s hs
  unfold Data.lo at hlt
  linarith only [hlt]

end MathEconLib.GameTheory.Stochastic.Game.Phase.Birth
end
