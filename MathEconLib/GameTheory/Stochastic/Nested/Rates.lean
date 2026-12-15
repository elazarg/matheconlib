/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Allocation.Switch
public import MathEconLib.GameTheory.Stochastic.Branch.Direction
public import MathEconLib.GameTheory.Stochastic.Nested.Family

/-!
# Nested Rates

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Nested
open Finset Filter Topology Discounted Occupation Index Game.Top

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}
variable {m : S → I → ℝ} {M r g z n : ℝ} {k : I}

/-! A quantitative loss per unit of contact hazard supplies the
large-hazard test, including under changes to a free recipient. -/
section
namespace Scheme
variable {L R : Scheme I S}

/-- Rate estimate for responses by one player. -/
def Rate (L : Scheme I S) (G : Game A) (m : S → I → ℝ) (η : ℝ) (α : I → ℝ)
    (C : Finset S) (k : I) (g : ℝ) : Prop :=
  ∀ s ∈ C, ∀ x : Mix A s, G.Admits m α η C x → ∀ d,
    (G.response x k d).mean (L.high k) = 0 →
    ∑ i, L.row k i * L.pay k (G.response x k d) i ≤ -g * (G.response x k d).mean (L.ray k)

/-- Rate estimates simultaneously for every player. -/
def Rates (L : Scheme I S) (G : Game A) (m : S → I → ℝ) (η : ℝ) (α : I → ℝ)
    (C : Finset S) (g : ℝ) : Prop := ∀ k, L.Rate G m η α C k g

/-- All row coefficients outside the recorded players vanish. -/
def Supported (L : Scheme I S) : Prop :=
  ∀ i, i ∉ L.book.members → ∀ k, L.row k i = 0

/-- Common upper bound for the upper continuation scores. -/
def Bounded (L : Scheme I S) (M : ℝ) : Prop := ∀ i t, L.high i t ≤ M

omit [DecidableEq I] in
theorem bounded (L : Scheme I S) : ∃ M, 0 ≤ M ∧ L.Bounded M := by
  have large : ∀ᶠ M : ℝ in atTop, ∀ i t, L.high i t ≤ M :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  exact ((eventually_ge_atTop 0).and large).exists

omit [DecidableEq I] [Fintype I] [Fintype S] in
theorem Supported.inactive (h : L.Supported) (hi : k ∉ L.book.members) :
    L.book.seed k = 0 := (L.diagonal k).symm.trans (h _ hi k)

omit [Fintype S] in
omit [DecidableEq I] in
theorem Supported.sum (h : L.Supported) (k : I) (f : I → ℝ) :
    ∑ i ∈ L.book.members, L.row k i * f i = ∑ i, L.row k i * f i :=
  sum_subset (subset_univ _) fun i _ hi => by rw [h i hi k,zero_mul]

omit [Fintype I] in
theorem Correct.bound (h : L.Correct m η α C) (hm : L.Bounded M)
    (k : I) (p : Law S) (i : I) : L.pay k p i ≤ M := by
  apply le_trans _ (p.const M).le
  apply Law.mono
  intro t
  by_cases hi : i = k
  · subst i
    simpa only [changed,Function.update_self] using hm k t
  rw [changed,Function.update_of_ne hi]
  exact (h.floor i t).2.trans (hm i t)

theorem Rates.high (h : L.Rates G m η α C g)
    (ok : L.Correct m η α C) (sup : L.Supported) (hm : L.Bounded M) :
    L.High G m η α C g M := by
  intro s hs x hx k d hp he
  refine standard hp ?_ (fun i _ => ok.bound hm k _ i)
  rw [sup.sum]
  exact h k s hs x hx d he

theorem Rate.mono (h : L.Rate G m η α C k g) (sub : B ⊆ C)
    (ha : w ≤ α) : L.Rate G m η w B k g :=
  fun _ hs x hx => h _ (sub hs) x ⟨hx.1.mono sub,
    fun j d => (hx.2 j d).trans (add_le_add_left (ha j) _)⟩

theorem Rate.transfer (h : L.Rate G m η α C k g)
    (row : R.row k = L.row k) (ray : R.ray k = L.ray k) (hi : R.high k = L.high k)
    (lo : ∀ i, i ≠ k → L.row k i ≠ 0 → R.low i ≤ L.low i) :
    R.Rate G m η α C k g := by
  intro s hs x hx d he
  rw [hi] at he
  rw [row,ray]
  refine le_trans ?_ (h _ hs x hx d he)
  refine sum_le_sum fun i _ => ?_
  by_cases hn : L.row k i = 0
  · simp [hn]
  refine mul_le_mul_of_nonneg_left (Law.mono _ ?_) (L.row_nonneg k i)
  intro t
  by_cases hk : i = k
  · subst i
    simp [changed,hi]
  simp only [changed,Function.update_of_ne hk]
  exact lo i hk hn t

/-- Conditions needed to add a binding constraint. -/
structure Ready (L : Scheme I S) (G : Game A) (m : S → I → ℝ)
    (η : ℝ) (α : I → ℝ) (C : Finset S) (g : ℝ) : Prop extends L.Correct m η α C where
  sup : L.Supported
  valid : L.book.Valid G m η α C
  rates : L.Rates G m η α C g
  gap : 0 < g

theorem Ready.passes (h : L.Ready G m η α C g) (hs : s ∈ C) : L.Passes G C s := by
  obtain ⟨M,hM,bd⟩ := L.bounded
  exact (tested h.toCorrect h.valid (h.rates.high h.toCorrect h.sup bd) h.gap hM).mono
    fun _ h' hr => h' hr s hs

end Scheme
end

/-! Changing the small-hazard score of an inactive coordinate. Every
old recipient keeps its coefficients throughout the interpolation. -/
section
namespace Scheme
variable {L R : Scheme I S}

variable {l : S → ℝ} {Y : Type} [MetricSpace Y] {F : Y → Scheme I S}

theorem Ready.move [∀ s i, Nonempty (A s i)] [PreconnectedSpace Y]
    (h : Family F) (hs : s ∈ C)
    (same : ∀ p q, (F p).book = (F q).book)
    (ok : ∀ p, (F p).Ready G D.m η α C g)
    (high : ∀ p q, (F p).high = (F q).high)
    (p q : Y) (hp : (F p).Carries G C s n) : (F q).Carries G C s n := by
  obtain ⟨M,hM,bd⟩ := (F p).bounded
  have bound (y : Y) : (F y).Bounded M := by
    intro i t
    rw [high y p]
    exact bd i t
  refine Scheme.move (β := fun _ => α) h (fun v => (ok v).toCorrect) hs ?_ p q hp
  filter_upwards [common_tests (ok p).valid (ok p).gap hM] with r hr
  exact fun hp y => hr hp (F y) (same y p) α le_rfl (ok y).toCorrect
    ((ok y).rates.high (ok y).toCorrect (ok y).sup (bound y)) s hs

/-- Update the designated part of the scheme. -/
def replace (L : Scheme I S) (k : I) (l : S → ℝ) : Scheme I S :=
  { L with low := Function.update L.low k l }

omit [Fintype I] [Fintype S] in
theorem Correct.replace (h : L.Correct m η α C) (hk : k ∉ L.book.members)
    (hz : ∀ t ∈ C, l t = 0)
    (hb : ∀ t, m t k - (α k + η) ≤ l t ∧ l t ≤ L.high k t) :
    (L.replace k l).Correct m η α C := by
  refine ⟨h.tight,?_,h.ray,?_,?_⟩
  · intro i t ht
    refine ⟨?_,(h.vanish i t ht).2⟩
    by_cases he : i = k
    · subst i
      simpa only [Scheme.replace,Function.update_self] using hz t ht
    simpa only [Scheme.replace,Function.update_of_ne he] using (h.vanish i t ht).1
  · intro i t
    by_cases he : i = k
    · subst i
      simpa only [Scheme.replace,Function.update_self] using hb t
    simpa only [Scheme.replace,Function.update_of_ne he] using h.floor i t
  intro i hi t
  have he : i ≠ k := fun he => hk (he ▸ hi)
  simpa only [Scheme.replace,Function.update_of_ne he] using h.limits i hi t

theorem Rates.replace (h : L.Rates G m η α C g) (sup : L.Supported)
    (hk : k ∉ L.book.members) (l : S → ℝ) :
    (L.replace k l).Rates G m η α C g := by
  intro i
  refine (h i).transfer rfl rfl rfl ?_
  intro j _ hj
  have ne : j ≠ k := by rintro rfl; exact hj (sup _ hk i)
  simp [Scheme.replace,ne]

theorem Ready.replace (h : L.Ready G m η α C g) (hk : k ∉ L.book.members)
    (hz : ∀ t ∈ C, l t = 0)
    (hb : ∀ t, m t k - (α k + η) ≤ l t ∧ l t ≤ L.high k t) :
    (L.replace k l).Ready G m η α C g :=
  ⟨h.toCorrect.replace hk hz hb,h.sup,h.valid,h.rates.replace h.sup hk l,h.gap⟩

/-- Closed unit interval used to parametrize paths. -/
abbrev Segment := Set.Icc (0 : ℝ) 1
/-- Affine interpolation between two state functions. -/
def segment (f l : S → ℝ) (z : Segment) (t : S) := interp z (f t) (l t)

omit [Fintype S] in
theorem segment_zero (f l : S → ℝ) : segment f l ⟨0,le_rfl,zero_le_one⟩ = f :=
  funext fun _ => interp_zero _ _
omit [Fintype S] in
theorem segment_one (f l : S → ℝ) : segment f l ⟨1,zero_le_one,le_rfl⟩ = l :=
  funext fun _ => interp_one _ _

omit [Fintype I] [Fintype S] in
theorem replace_family (L : Scheme I S) (k : I) (l : S → ℝ) :
    Family (fun z : Segment => L.replace k (segment (L.low k) l z)) := by
  refine ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun i => continuous_const (y := L.book.seed i),?_,
    fun i t => continuous_const (y := L.high i t),fun i t => continuous_const (y := L.ray i t),
    fun i j => continuous_const (y := L.row i j)⟩
  intro i t
  by_cases he : i = k
  · subst i
    simp only [replace,Function.update_self,segment]
    exact cont_interp continuous_subtype_val continuous_const continuous_const
  simp only [replace,Function.update_of_ne he]
  exact continuous_const

theorem Ready.prepare [∀ s i, Nonempty (A s i)] (h : L.Ready G D.m η α C g)
    (hk : k ∉ L.book.members) (hz : ∀ t ∈ C, l t = 0)
    (hb : ∀ t, D.m t k - (α k + η) ≤ l t ∧ l t ≤ L.high k t)
    (hs : s ∈ C) (carry : L.Carries G C s n) :
    (L.replace k l).Carries G C s n := by
  let _ : PreconnectedSpace Segment := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have ok (z : Segment) :
      (L.replace k (segment (L.low k) l z)).Ready G D.m η α C g := by
    refine h.replace hk ?_ ?_
    · intro t ht
      rw [segment,(h.vanish k t ht).1,hz t ht,interp_self]
    intro t
    exact ⟨le_interp z.property (h.floor k t).1 (hb t).1,
      interp_le z.property (h.floor k t).2 (hb t).2⟩
  have he : L.replace k (L.low k) = L := by simp [Scheme.replace]
  have step := Ready.move (replace_family L k l) hs (fun _ _ => rfl) ok (fun _ _ => rfl)
    ⟨0,le_rfl,zero_le_one⟩ ⟨1,zero_le_one,le_rfl⟩ (n := n)
  rw [segment_zero,he,segment_one] at step
  exact step carry

end Scheme
end

end MathEconLib.GameTheory.Stochastic.Game.Nested
end

/-! Initial contact data at a simultaneous birth. The ordinary scores
use one common increment for each player. On the active floors their
lower bounds can then be moved to the punishment increments. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Nested.Birth
open Filter Topology Finset Discounted Occupation Index Morse Game.Top SharedContact
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s s₀ : S} {C H : Finset S} {η c b g r z : ℝ} {D : G.Data}
    {w : I → ℝ} {u v : S → I → ℝ} {V : S → (I → ℝ) → ℝ}

/-- The initially tight players. -/
def members (D : G.Data) (η : ℝ) (C : Finset S) (w : I → ℝ) : Finset I :=
  univ.filter (fun i => ∃ t ∈ C, w i = D.lo η t i)

/-- Continuation score difference on exit from the set. -/
def delta (C : Finset S) (w : I → ℝ) (v : S → I → ℝ) (i : I) (t : S) : ℝ :=
  if t ∈ C then 0 else v t i - w i

/-- Starting scheme associated with the selected payoff data. -/
def scheme (D : G.Data) (η : ℝ) (C : Finset S) (w : I → ℝ) (v : S → I → ℝ)
    (F : (I → ℝ) → ℝ) (z : ℝ) : Scheme I S where
  book := Account.initial C (members D η C w) (seedWeights F w) (delta C w v)
  low i t := if i ∈ members D η C w then
    interp z (delta C w v i t) (D.lo η t i - w i) else delta C w v i t
  high := delta C w v
  ray _ := outside C
  row _ := seedWeights F w
  seed_nonneg := seedWeights_nonneg _ _
  row_nonneg _ := seedWeights_nonneg _ _
  diagonal _ := rfl

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem delta_zero (w : I → ℝ) (v : S → I → ℝ) (i : I) (t : S) (ht : t ∈ C) :
    delta C w v i t = 0 := by simp [delta,ht]

variable (B : Block D η c V H C b w u)
include B

theorem mem_iff (hs : s ∈ C) (i : I) :
    i ∈ members D η C w ↔ w i = D.lo η s i := by
  constructor
  · intro hi
    obtain ⟨t,ht,he⟩ := (mem_filter.mp hi).2
    exact B.shared_floor ht i he s hs
  exact fun h => mem_filter.mpr ⟨mem_univ _,s,hs,h⟩

theorem same_seed (hs₀ : s₀ ∈ C) (hs : s ∈ C) :
    seedWeights (V s₀) w = seedWeights (V s) w :=
  seedWeights_congr (B.agree hs₀ hs)

theorem support (hs : s ∈ C) (i : I) (h : seedWeights (V s) w i ≠ 0) :
    i ∈ members D η C w := by
  apply (mem_iff B hs i).mpr
  exact ((B.bounds hs).1 i).eq_or_lt.resolve_right
    (fun h' => h ((B.stat s (B.sub hs)).seed_zero h')) |>.symm

theorem supported (hs₀ : s₀ ∈ C) :
    (scheme D η C w v (V s₀) z).Supported := by
  intro i hi _
  exact by_contra (fun hn => hi (support B hs₀ i hn))

theorem delta_floor (hv : D.Inputs η v) (i : I) (t : S) :
    D.lo η t i - w i ≤ delta C w v i t := by
  unfold delta
  split
  · exact sub_nonpos.mpr ((B.bounds ‹_›).1 i)
  exact sub_le_sub ((hv.box B.land.small.1.le t i).1) le_rfl

theorem correct (hv : D.Inputs η v) (hz : z ∈ Set.Icc (0 : ℝ) 1) (F : (I → ℝ) → ℝ) :
    (scheme D η C w v F z).Correct D.m η w C := by
  have tight (i : I) (hi : i ∈ members D η C w) (t : S) (ht : t ∈ C) :
      D.m t i = w i + η := by
    have he := (mem_iff B ht i).mp hi
    unfold Data.lo at he
    linarith only [he]
  have low (i : I) (t : S) :
      D.m t i - (w i + η) ≤ (scheme D η C w v F z).low i t ∧
        (scheme D η C w v F z).low i t ≤ delta C w v i t := by
    rw [show D.m t i - (w i + η) = D.lo η t i - w i by unfold Data.lo; ring]
    have hl := delta_floor B hv i t
    by_cases hi : i ∈ members D η C w
    · simp only [scheme,hi,↓reduceIte]
      exact ⟨le_interp hz hl le_rfl,interp_le hz le_rfl hl⟩
    simp only [scheme,hi,↓reduceIte]
    exact ⟨hl,le_rfl⟩
  refine ⟨tight,?_,fun _ _ => ⟨le_rfl,le_rfl⟩,low,
    fun i _ t => ⟨le_rfl,(low i t).2,le_rfl⟩⟩
  intro i t ht
  by_cases hi : i ∈ members D η C w
  · simp [scheme,delta,hi,ht,outside,← (mem_iff B ht i).mp hi,interp_self]
  simp [scheme,delta,hi,ht,outside]

theorem rates (hs₀ : s₀ ∈ C) (hv : D.Inputs η v)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (gap : SeedGap G D η V C w v b g) :
    (scheme D η C w v (V s₀) z).Rates G D.m η w C g := by
  let L := scheme D η C w v (V s₀) z
  have hc := correct B hv hz (V s₀)
  intro k s hs x hx d zero
  have eq : L.row k = seedWeights (V s) w := same_seed B hs₀ hs
  have he : L.changed k k = delta C w v k := Function.update_self _ _ _
  change ∑ i, L.row k i * (G.response x k d).mean (L.changed k i) ≤ _
  rw [eq]
  refine B.region.contact.seed_owner_bound (k := k) (d := d) (f := L.changed k)
    hs hv le_rfl (B.bounds hs).1 (B.stat s (B.sub hs)) rfl he ?_ ?_ hx ?_ ?_
  · intro i hi _ t ht
    rw [Scheme.changed,Function.update_of_ne hi]
    exact (hc.vanish i t ht).1
  · intro i hi _ t ht
    rw [Scheme.changed,Function.update_of_ne hi]
    exact (hc.floor i t).2.trans_eq (by simp [scheme,delta,ht])
  · rw [he]
    exact zero
  · rw [B.level s (B.sub hs)]
    exact gap

theorem valid (hs₀ : s₀ ∈ C) (hv : D.Inputs η v) (hg : 0 < g)
    (gap : SeedGap G D η V C w v b g) :
    (Account.initial C (members D η C w) (seedWeights (V s₀) w) (delta C w v)).Valid
      G D.m η w C := by
  obtain ⟨M,hM,hb⟩ := (scheme D η C w v (V s₀) 0).bounded
  refine Account.start (seedWeights_nonneg _ _) (fun i _ => delta_zero _ _ _)
    hM (fun i _ t => hb i t) ?_
  intro s hs x hx
  rw [same_seed B hs₀ hs]
  apply B.region.contact.joint_loss hs hv le_rfl (B.bounds hs).1 (B.stat s (B.sub hs))
    (support B hs) (fun i _ t ht => by simp [delta,ht]) hx _ hg
  rw [B.level s (B.sub hs)]
  exact gap

theorem ready (hs₀ : s₀ ∈ C) (hv : D.Inputs η v)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (hg : 0 < g) (gap : SeedGap G D η V C w v b g) :
    (scheme D η C w v (V s₀) z).Ready G D.m η w C g :=
  ⟨correct B hv hz _,supported B hs₀,valid B hs₀ hv hg gap,rates B hs₀ hv hz gap,hg⟩

end MathEconLib.GameTheory.Stochastic.Game.Nested.Birth
end

/-! Continuation when the member set contracts. At the left endpoint
one uses the old weighted sum. All positive parameters use the new sum.
Continuity of the best-response scores suffices across the change. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Nested
open Finset Filter Topology Discounted Occupation Index Game.Top

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}

namespace Device
variable [∀ s i, Nonempty (A s i)] {P : Type} [MetricSpace P]
variable {E T : P → Device I S} {k : I}

omit [∀ s i, Nonempty (A s i)] in
theorem score_eq {R U : Device I S} (G : Game A)
    (hr : R.r = U.r) (lo : R.low = U.low) (hi : R.high = U.high)
    (ray : R.ray = U.ray) (rat : R.ratio = U.ratio) : R.score G s = U.score G s := by
  have he (x : Mix A s) (i : I) : R.tilt G x i = U.tilt G x i := by
    funext j
    apply mass_injective
    funext d
    have f : R.factor G x i j = U.factor G x i j := by
      funext a
      simp only [factor,risk,hr,ray,rat]
    simp only [tilt,density,f]
  funext x i d
  have e : R.inc G x i d = U.inc G x i d := by
    funext t
    simp only [inc,risk,hr,ray,lo,hi]
  rw [score,score,he,e]

theorem number_eq {R U : Device I S} (C : Finset S) (he : R.score G s = U.score G s) :
    R.number G C s = U.number G C s := by simp only [number,Z,he]

theorem legacy {R U : Device I S} (h : R.Sound D.m η α C) (hs : s ∈ C)
    (hk : R.w k = 0)
    (same : ∀ i, i ≠ k → ∀ x : Mix A s, U.score G s x i = R.score G s x i)
    (hx : x ∈ eqSet (U.score G s)) : 0 ≤ (joint x).mean (R.F G s x) := by
  rw [identity]
  refine sum_nonneg fun i _ => ?_
  by_cases hw : R.w i = 0
  · rw [hw,zero_mul]
  have hi : i ≠ k := fun he => hw (he.symm ▸ hk)
  obtain ⟨d,hd⟩ := (row_of_tendsto G i ((D.floors.converges D.caps) i) s).2 (R.tilt G x i)
  rw [h.tight i hw s hs] at hd
  have le := (eqSet_iff _ _).mp hx i d
  rw [same i hi] at le
  exact mul_nonneg (h.nonneg i) ((sub_nonneg.mpr hd).trans
    ((h.dominates G x i d).trans le))

theorem contract [PreconnectedSpace P] {p : P}
    (ct : Varies T) (ce : Varies E) (sub : B ⊆ C) (hs : s ∈ B)
    (eq : ∀ q, (E q).score G s = (T q).score G s)
    (old : (E p).Sound D.m η α C)
    (new : ∀ q, (T q).Sound D.m η α B)
    (ht : (E p).Tested G C s)
    (hn : ∀ q, q ≠ p → (T q).Tested G B s)
    (hz : (E p).w k = 0)
    (same : ∀ q i, i ≠ k → ∀ x : Mix A s, (E q).score G s x i = (E p).score G s x i)
    (cut : ∀ q, q ≠ p → ∀ x ∈ eqSet ((T q).score G s), G.Stays C x → G.Stays B x)
    (q : P) (hq : q ≠ p) :
    (E p).number G C s = (T q).number G B s := by
  classical
  let K (v : P) := if v = p then C else B
  have ho : K p = C := ite_eq_left rfl
  have ne (v : P) (hv : v ≠ p) : K v = B := ite_eq_right hv
  suffices tr : Tracks T G K s by
    rw [number_eq C (eq p),← ho,← ne q hq]
    exact tr.constant p q
  refine ⟨ct,?_,?_⟩
  · intro v
    by_cases hv : v = p
    · subst v
      refine Eventually.of_forall fun u x hx => ?_
      rw [ho]
      by_cases hu : u = p
      · rw [hu,ho]
      rw [ne u hu]
      exact ⟨fun h => hazard_zero (C := C) (Stays.mono (hazard_closed h.le) sub),
        fun h => hazard_zero (cut u hu x hx (hazard_closed h.le))⟩
    filter_upwards [isOpen_ne.mem_nhds hv] with u hu
    intro x _
    rw [ne u hu,ne v hv]
  intro v x hx
  by_cases hv : v = p
  · subst v
    rw [ho] at hx ⊢
    have hx' : x ∈ (E p).Z G C s := by simpa only [Z,eq] using hx
    let F (_ : P) := (E p).F G s
    have cf : ∀ a, Continuous (fun v : P × Mix A s => F v.1 v.2 a) :=
      fun a => (varies_const (E p)).corner G continuous_snd a
    have off : ∀ u x a, Esc G C s a = 0 → F u x a = 0 := fun _ => old.off G
    filter_upwards [isolate ce cf off hx' ht rfl] with y hy
    intro he
    rw [← eq y.1] at he
    exact hy he (legacy old (sub hs) hz (same y.1) he)
  rw [ne v hv] at hx ⊢
  have cf : ∀ a, Continuous (fun v : P × Mix A s => (T v.1).F G s v.2 a) :=
    fun a => (ct.comp continuous_fst).corner G continuous_snd a
  have off : ∀ u x a, Esc G B s a = 0 → (T u).F G s x a = 0 := fun u => (new u).off G
  filter_upwards [isolate ct cf off hx (hn v hv) rfl] with y hy
  exact fun he => hy he ((new y.1).positive hs he)

end Device
end MathEconLib.GameTheory.Stochastic.Game.Nested
end

/-! Initial index at a birth. At the start every tilt is one, and
the scores agree with the ordinary game up to a playerwise constant. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Nested.Birth
open Filter Topology Finset Discounted Occupation Index Morse Game.Top SharedContact

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s s₀ : S} {C H : Finset S} {η c b g r z : ℝ} {D : G.Data}
    {w : I → ℝ} {u v : S → I → ℝ} {V : S → (I → ℝ) → ℝ}

section
omit [Fintype S]

omit [DecidableEq I] [Fintype I] in
theorem same_equilibria {L F : Score A s}
    (h : ∀ x i d, L x i d = F x i d - w i) : eqSet L = eqSet F := by
  ext x
  simp only [mem_eqSet,h,sub_le_sub_iff_right]

omit [DecidableEq I] in
theorem shift_index [∀ s i, Nonempty (A s i)] {L F : Score A s}
    {Z : Set (Mix A s)} (hL : Continuous L) (hi : Isolated L Z)
    (h : ∀ x i d, L x i d = F x i d - w i) : ind L Z = ind F Z := by
  let T (p : ℝ) : Score A s := fun x i d => L x i d + p * w i
  have ht : Continuous (fun q : ℝ × Mix A s => T q.1 q.2) := by
    refine continuous_pi fun i => continuous_pi fun d => ?_
    exact ((continuous_apply d).comp ((continuous_apply i).comp
      (hL.comp continuous_snd))).add (continuous_fst.mul continuous_const)
  have he (p : ℝ) : eqSet (T p) = eqSet L := by
    ext x
    simp only [mem_eqSet,T,add_le_add_iff_right]
  have sub (p : ℝ) : Z ⊆ eqSet (T p) := by rw [he]; exact hi.1
  have hd : IsClosed {q : ℝ × Mix A s | q.2 ∈ eqSet (T q.1) \ Z} := by
    simp only [he]
    exact hi.2.2.preimage continuous_snd
  have hi' := ind_constant (G := T) (B := fun _ => Z) ht sub (hi.2.1.preimage continuous_snd)
    hd 0 1
  have zero : T 0 = L := by funext x i d; simp [T]
  have one : T 1 = F := by funext x i d; simp [T,h]
  rwa [zero,one] at hi'
end

theorem score_zero (D : G.Data) (η : ℝ) (C : Finset S) (w : I → ℝ) (v : S → I → ℝ)
    (F : (I → ℝ) → ℝ) (hr : 0 < r) (h : ∀ t ∈ C, v t = w)
    (x : Mix A s) (i : I) (d : A s i) :
    ((scheme D η C w v F 0).game r hr).score G s x i d = G.ordinary s v x i d - w i := by
  classical
  let L := scheme D η C w v F 0
  let T := L.game r hr
  have ratio (j k : I) : T.ratio j k = 1 := by
    change L.price r k j / L.book.weight r j = 1
    have eq : L.price r k j = L.book.weight r j := rfl
    rw [eq,div_self (L.weight_pos hr j).ne']
  have he (k : I) (d : A s k) : T.factor G x i k d = 1 := by
    rw [Device.factor,ratio,interp_self]
  have ht : T.tilt G x i = x := by
    funext j
    apply mass_injective
    funext a
    have hh := T.tilt_eq G x i j a
    simpa only [funext (he j),Law.const,mul_one] using hh
  have hi : T.inc G x i d = fun t => v t i - w i := by
    funext t
    have low : T.low i t = delta C w v i t := by
      simp only [T,L,Scheme.game,scheme,interp_zero,ite_self]
    have high : T.high i t = delta C w v i t := rfl
    rw [Device.inc,low,high,interp_self,delta]
    split
    · simp [h t ‹_›]
    rfl
  change T.score G s x i d = _
  rw [Device.score,ht,hi,Law.sub,Law.const,response_mean]
  rfl

variable [∀ s i, Nonempty (A s i)]
variable {U W : S → Set (I → ℝ)} {n : S → ℝ} {F : Phase D η c V b U n w H u W}

theorem selected (h : F.Birth C) (hs : s ∈ C) (_hs₀ : s₀ ∈ C) (hr : 0 < r) :
    ((scheme D η C w u (V s₀) 0).game r hr).Z G C s = G.selected s u (U s) := by
  have B := h.1
  have fix : ∀ t ∈ C, u t = w := fun t ht => B.fixed t (B.sub ht)
  rw [Device.Z,same_equilibria (score_zero D η C w u (V s₀) hr fix),h.2.1 s hs]
  ext x
  refine and_congr_right (fun hx => ?_)
  constructor
  · intro hzero
    have stay : G.Stays C x := hazard_closed (le_of_eq hzero)
    exact Set.mem_singleton_iff.mpr (by
      funext i
      exact ((transition G x).congr_support (f := fun t => u t i) (g := fun _ => w i)
        (fun t ht => by rw [fix t (stay t ht)])).trans ((transition G x).const _))
  intro hout
  have he : G.output u x = w := Set.mem_singleton_iff.mp hout
  have htop : V s (G.output u x) = b := by rw [he,B.level s (B.sub hs)]
  have hstay := (B.toPending.top_iff (B.sub hs) hx).mp htop
  exact hazard_zero (B.safe hs hx hstay).1

theorem carries_zero (h : F.Birth C) (hs : s ∈ C) (hs₀ : s₀ ∈ C) (hg : 0 < g)
    (gap : SeedGap G D η V C w u b g) :
    (scheme D η C w u (V s₀) 0).Carries G C s (n s) := by
  have B := h.1
  have ok := ready B hs₀ B.inputs (Set.left_mem_Icc.mpr zero_le_one) hg gap
  filter_upwards [ok.passes hs] with r tests hr
  have iso := (ok.toCorrect.sound hr).isolated hs (tests hr)
  have heq := shift_index (Device.continuous_score _ _ _) iso
    (score_zero D η C w u (V s₀) hr (fun t ht => B.fixed t (B.sub ht)))
  rw [Device.number,heq,selected h hs hs₀ hr,F.worth s (B.unsolved s (B.sub hs))]
  exact le_rfl

omit [∀ s i, Nonempty (A s i)] in
theorem family_interpolate (D : G.Data) (η : ℝ) (C : Finset S) (w : I → ℝ)
    (u : S → I → ℝ) (F : (I → ℝ) → ℝ) :
    Scheme.Family (fun z : Set.Icc (0 : ℝ) 1 => scheme D η C w u F z.val) := by
  refine ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ => continuous_const,?_,
    fun _ _ => continuous_const,fun _ _ => continuous_const,fun _ _ => continuous_const⟩
  intro i t
  by_cases hi : i ∈ members D η C w
  · simp only [scheme,hi,↓reduceIte,interp]
    fun_prop
  simp only [scheme,hi,↓reduceIte]
  exact continuous_const

theorem carries_one (h : F.Birth C) (hs : s ∈ C) (hs₀ : s₀ ∈ C) (hg : 0 < g)
    (gap : SeedGap G D η V C w u b g) :
    (scheme D η C w u (V s₀) 1).Carries G C s (n s) := by
  let L := fun z : Set.Icc (0 : ℝ) 1 => scheme D η C w u (V s₀) z.val
  let z₀ : Set.Icc (0 : ℝ) 1 := ⟨0,le_rfl,zero_le_one⟩
  let z₁ : Set.Icc (0 : ℝ) 1 := ⟨1,zero_le_one,le_rfl⟩
  let _ : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have B := h.1
  have ok (z : Set.Icc (0 : ℝ) 1) : (L z).Ready G D.m η w C g :=
    ready B hs₀ B.inputs z.property hg gap
  obtain ⟨M,hM,bd⟩ := (L z₀).bounded
  refine Scheme.move (F := L) (β := fun _ => w)
    (family_interpolate D η C w u (V s₀)) (fun z => (ok z).toCorrect) hs ?_
    z₀ z₁ (carries_zero h hs hs₀ hg gap)
  filter_upwards [Scheme.common_tests (ok z₀).valid hg hM] with r tests hr z
  exact tests hr (L z) rfl w le_rfl (ok z).toCorrect
    ((ok z).rates.high (ok z).toCorrect (ok z).sup bd) s hs

end MathEconLib.GameTheory.Stochastic.Game.Nested.Birth
end

/-! Activation of a coordinate. The scope of the contact is the class
immediately before the cut. This includes activation without a cut. -/
noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Nested
open Finset Filter Topology Discounted Occupation Index Game.Top
open scoped Classical
variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}
variable {m : S → I → ℝ} {M r g z n : ℝ} {k : I}
namespace Scheme
variable {L R : Scheme I S}

/-- Difference between the punishment floor and the upper threshold. -/
def delta (m : S → I → ℝ) (η : ℝ) (α : I → ℝ) (k : I) (t : S) :=
  m t k - η - α k

/-- Initial continuation score before inserting a constraint. -/
def initialScore (m : S → I → ℝ) (η : ℝ) (α : I → ℝ) (C : Finset S) (k : I) (t : S) :=
  if t ∈ C then 0 else delta m η α k t

/-- Extend a scheme by recording the indicated player. -/
def add (L : Scheme I S) (C : Finset S) (k : I) (l : S → ℝ) : Scheme I S :=
  { L.replace k l with book := L.book.extend k C (L.high k) l }

/-- Constraints preserved on passing to a smaller state set. -/
structure Cut (L : Scheme I S) (G : Game A) (m : S → I → ℝ)
    (η : ℝ) (α : I → ℝ) (C B : Finset S) (g : ℝ) (k : I) : Prop
    extends Ready L G m η α C g where
  free : k ∉ L.book.members
  scope : L.ray k ≤ outside C
  sub : B ⊆ C
  keep : ∀ t ∈ C, t ∈ B ↔ m t k = α k + η

/-- Intermediate scheme used while adding the constraint. -/
def stage (m : S → I → ℝ) (η : ℝ) (α : I → ℝ) (C : Finset S) (k : I)
    (z : Segment) := segment (initialScore m η α C k) (delta m η α k) z

variable {v : Segment}
namespace Cut
variable (h : L.Cut G m η α C B g k)
include h

theorem floor_le (t : S) (ht : t ∈ C) : m t k ≤ α k + η :=
  sub_nonpos.mp ((h.floor k t).1.trans_eq (h.vanish k t ht).1)

theorem negative (t : S) (ht : t ∈ C) (hn : t ∉ B) : delta m η α k t < 0 := by
  have he := (h.floor_le t ht).lt_of_ne (fun e => hn ((h.keep t ht).mpr e))
  unfold delta
  linarith

theorem endpoint (t : S) :
    m t k - (α k + η) ≤ initialScore m η α C k t ∧ initialScore m η α C k t ≤ L.high k t := by
  by_cases ht : t ∈ C
  · rw [initialScore,ite_eq_left ht,(h.vanish k t ht).2.1]
    exact ⟨sub_nonpos.mpr (h.floor_le t ht),le_rfl⟩
  rw [initialScore,ite_eq_right ht,delta]
  constructor <;> linarith only [(h.floor k t).1,(h.floor k t).2]

theorem bound (z : Segment) (t : S) :
    m t k - (α k + η) ≤ stage m η α C k z t ∧ stage m η α C k z t ≤ L.high k t := by
  have he : delta m η α k t = m t k - (α k + η) := by unfold delta; ring
  exact ⟨le_interp z.property (h.endpoint t).1 he.ge,
    interp_le z.property (h.endpoint t).2 (he.le.trans ((h.floor k t).1.trans (h.floor k t).2))⟩

theorem correct (z : Segment) : (L.add C k (stage m η α C k z)).Correct m η α B := by
  let l := stage m η α C k z
  have inside (t : S) (ht : t ∈ B) : l t = 0 := by
    have e : delta m η α k t = 0 := by
      unfold delta
      linarith only [(h.keep t (h.sub ht)).mp ht]
    simp only [l,stage,segment,initialScore,h.sub ht,↓reduceIte,e,interp_self]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi t ht
    rcases mem_insert.mp hi with rfl | hi
    · exact (h.keep t (h.sub ht)).mp ht
    exact h.tight i hi t (h.sub ht)
  · intro i t ht
    refine ⟨?_,(h.vanish i t (h.sub ht)).2⟩
    change Function.update L.low k l i t = _
    by_cases he : i = k
    · subst i
      rw [Function.update_self,inside t ht]
    rw [Function.update_of_ne he,(h.vanish i t (h.sub ht)).1]
  · intro i t
    refine ⟨(h.ray i t).1, (h.ray i t).2.trans ?_⟩
    by_cases ht : t ∈ B
    · simp [outside,ht,h.sub ht]
    simp only [outside,ht,↓reduceIte]
    split <;> norm_num
  · intro i t
    by_cases he : i = k
    · subst i
      simpa only [add,replace,Function.update_self] using h.bound z t
    simpa only [add,replace,Function.update_of_ne he] using h.floor i t
  intro i hi t
  by_cases he : i = k
  · subst i
    simp only [add,replace,Account.extend,Function.update_self,le_refl,true_and]
    exact h.scope t
  simpa only [add,replace,Account.extend,Function.update_of_ne he] using
    h.limits i ((mem_insert.mp hi).resolve_left he) t

theorem new_rates (l : S → ℝ) : (L.add C k l).Rates G m η α B g :=
  fun i => (h.rates.replace h.sup h.free l i).mono h.sub le_rfl

theorem support (l : S → ℝ) : (L.add C k l).Supported :=
  fun i hi => h.sup i (fun hv => hi (mem_insert_of_mem hv))

theorem prepare : (L.replace k (initialScore m η α C k)).Ready G m η α C g :=
  h.toReady.replace h.free (fun _ ht => ite_eq_left ht) h.endpoint

omit h in
theorem prepared [∀ s i, Nonempty (A s i)] (h : L.Cut G D.m η α C B g k)
    (hs : s ∈ B) (carry : L.Carries G C s n) :
    (L.replace k (initialScore D.m η α C k)).Carries G C s n :=
  h.toReady.prepare h.free (fun _ ht => ite_eq_left ht) h.endpoint (h.sub hs) carry

theorem ratio (hr : 0 < r) (l : S → ℝ) :
    ((L.replace k l).game r hr).ratio = ((L.add C k l).game r hr).ratio := by
  funext i j
  by_cases hi : i = k
  · subst i
    have hm := h.sup.inactive h.free
    simp only [game,price,replace,add,Account.extend,Account.weight,h.sup k h.free j,hm,zero_add]
    have hn := L.book.extra_pos hr k
    have hn' := (L.book.extend k C (L.high k) l).extra_pos hr k
    exact (div_self hn.ne').trans (div_self hn'.ne').symm
  simp only [game,price,replace,add,Account.extend,Account.weight,Account.extra,
    Function.update_of_ne hi]

end Cut
end Scheme
end MathEconLib.GameTheory.Stochastic.Game.Nested
end
