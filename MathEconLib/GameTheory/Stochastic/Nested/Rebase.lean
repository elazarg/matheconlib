/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Allocation.Offers
public import MathEconLib.GameTheory.Stochastic.Index.Saddle
public import MathEconLib.GameTheory.Stochastic.Nested.Charge
public import MathEconLib.GameTheory.Stochastic.Top.Perturbation

/-!
# Nested Rebase

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Nested
open Finset Filter Topology Discounted Occupation Index Game.Top

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]

/-! Moving the tests of the still free players to the smaller class.
Their recipient weights vanish, so their own increments are absent
from every weighted sum. -/
section
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}
variable {m : S → I → ℝ} {M r g n : ℝ} {k : I}
namespace Scheme
variable {L R : Scheme I S}
variable {H : Finset S} {d : I → S → ℝ} {e : S → ℝ}

/-- Replace the continuation data for unrecorded players. -/
def rebase (L : Scheme I S) (d : I → S → ℝ) (e : S → ℝ) : Scheme I S :=
  { L with
    low := fun i => if i ∈ L.book.members then L.low i else d i
    high := fun i => if i ∈ L.book.members then L.high i else d i
    ray := fun i => if i ∈ L.book.members then L.ray i else e }

/-- Value before modifying the unrecorded entries. -/
def rawValue (L : Scheme I S) (k : I) (p : Law S) :=
  ∑ i ∈ L.book.members, L.row k i * p.mean (L.low i)

/-- Admissible changes of continuation data. -/
structure Motion (L : Scheme I S) (G : Game A) (m : S → I → ℝ)
    (η : ℝ) (α : I → ℝ) (H C : Finset S) (g : ℝ)
    (d : I → S → ℝ) (e : S → ℝ) : Prop where
  range : outside H ≤ e ∧ e ≤ outside C
  price : ∀ i, i ∉ L.book.members → ∀ t, m t i - (α i + η) ≤ d i t
  inner : ∀ i, i ∉ L.book.members → ∀ t ∈ C, d i t = 0
  loss : ∀ i, i ∉ L.book.members → ∀ s ∈ C, ∀ x : Mix A s, G.Admits m α η C x →
    ∀ a, (G.response x i a).mean (d i) = 0 →
      L.rawValue i (G.response x i a) ≤ -g * chance G H x i a

omit [Fintype I] in
theorem value (L : Scheme I S) (k : I) (p : Law S) (hk : k ∉ L.book.members) :
    ∑ i ∈ L.book.members, L.row k i * L.pay k p i = L.rawValue k p := by
  refine sum_congr rfl fun i hi => ?_
  simp only [pay,changed,Function.update_of_ne (show i ≠ k from fun he => hk (he ▸ hi))]

omit [Fintype I] in
theorem rebase_value (L : Scheme I S) (k : I) (p : Law S) :
    (L.rebase d e).rawValue k p = L.rawValue k p := by
  refine sum_congr rfl fun i hi => ?_
  simp only [rebase,hi,↓reduceIte]

omit [Fintype I] [Fintype S] in
theorem rebase_sup (h : L.Supported) : (L.rebase d e).Supported := h

omit [Fintype I] [Fintype S] in
theorem rebase_correct (ok : L.Correct m η α C)
    (ray : outside L.book.root ≤ e ∧ e ≤ outside C)
    (price : ∀ i, i ∉ L.book.members → ∀ t, m t i - (α i + η) ≤ d i t)
    (inner : ∀ i, i ∉ L.book.members → ∀ t ∈ C, d i t = 0) :
    (L.rebase d e).Correct m η α C := by
  refine ⟨ok.tight,?_,?_,?_,?_⟩
  · intro i t ht
    by_cases hi : i ∈ L.book.members
    · simpa only [rebase,hi,↓reduceIte] using ok.vanish i t ht
    have low : 0 ≤ outside L.book.root t := by unfold outside; split <;> norm_num
    have hz : e t = 0 := le_antisymm ((ray.2 t).trans_eq (ite_eq_left ht)) (low.trans (ray.1 t))
    simp [rebase,hi,inner i hi t ht,hz]
  · intro i t
    by_cases hi : i ∈ L.book.members
    · simpa only [rebase,hi,↓reduceIte] using ok.ray i t
    simpa only [rebase,hi,↓reduceIte] using And.intro (ray.1 t) (ray.2 t)
  · intro i t
    by_cases hi : i ∈ L.book.members
    · simpa only [rebase,hi,↓reduceIte] using ok.floor i t
    simp [rebase,hi,price i hi t]
  intro i hi t
  change i ∈ L.book.members at hi
  simpa only [rebase,hi,↓reduceIte] using ok.limits i hi t

theorem rebase_rate (h : L.Rate G m η α C k g) (sup : L.Supported)
    (hk : k ∈ L.book.members) : (L.rebase d e).Rate G m η α C k g := by
  refine h.transfer rfl (ite_eq_left hk) (ite_eq_left hk) ?_
  intro i _ hn
  have hi : i ∈ L.book.members := by_contra fun no => hn (sup i no k)
  simp [rebase,hi]

namespace Link
variable (h : L.Link G m η α H C g) (hr : H ⊆ L.book.root)
    (z : L.Motion G m η α H C g d e)

include h hr z in
theorem correct : (L.rebase d e).Correct m η α C :=
  rebase_correct h.toCorrect ⟨(outside_antitone hr).trans z.range.1,z.range.2⟩ z.price z.inner

include h in
theorem test_low (hm : L.Bounded M) (i : I) (hi : i ∈ L.book.members) (p : Law S) :
    p.mean (L.low i) ≤ M * p.mean (outside H) := by
  rw [← Law.smul]
  apply Law.mono
  intro t
  by_cases ht : t ∈ H
  · simpa [outside,ht] using h.sign i hi t ht
  simpa [outside,ht] using (h.floor i t).2.trans (hm i t)

include h z in
theorem high (hM : 0 ≤ M) (hm : L.Bounded M) :
    (L.rebase d e).High G m η α C g M := by
  intro s hs x hx k a pos zero
  let p := G.response x k a
  by_cases hk : k ∈ L.book.members
  · refine standard pos ?_ ?_
    · rw [(rebase_sup h.sup).sum]
      exact rebase_rate (h.rates k) h.sup hk _ hs x hx a zero
    intro i hi
    change i ∈ L.book.members at hi
    refine le_trans ?_ (p.const M).le
    apply Law.mono
    intro t
    by_cases he : i = k
    · subst i
      simpa only [changed,rebase,Function.update_self,hk,↓reduceIte] using hm k t
    simpa only [changed,rebase,Function.update_of_ne he,hi,↓reduceIte] using
      (h.floor i t).2.trans (hm i t)
  change 0 < p.mean ((L.rebase d e).ray k) at pos
  simp only [rebase,hk,↓reduceIte] at pos zero
  have le := p.mono z.range.2
  have hi := le.trans (outside_le C p)
  have nonneg : 0 ≤ chance G H x k a := hazard_nonneg _
  refine ⟨chance G H x k a,nonneg,?_,?_,?_⟩
  · rw [value (L.rebase d e) k _ hk,rebase_value]
    exact z.loss k hk s hs x hx a zero
  · intro i hi'
    change i ∈ L.book.members at hi'
    have ne : i ≠ k := fun he => hk (he ▸ hi')
    simp only [pay,changed,Function.update_of_ne ne,rebase,hi',hk,↓reduceIte]
    exact (mul_le_mul_of_nonneg_left (h.test_low hm i hi' p) pos.le).trans
      (mul_le_of_le_one_left (mul_nonneg hM nonneg) hi)
  rcases nonneg.eq_or_lt with he | hp
  · obtain ⟨j,hj,hneg⟩ := h.strict s hs x hx k a (pos.trans_le le) he.symm
    refine Or.inr ⟨j,hj,?_⟩
    have ne : j ≠ k := fun eq => hk (eq ▸ hj)
    simpa only [pay,changed,rebase,Function.update_of_ne ne,hj,↓reduceIte] using hneg
  exact Or.inl hp

end Link
end Scheme
end

/-! Contact and witness data carried by an incoming zero-exit obstruction. -/
section
variable {G : Game A} {s : S} {D : G.Data} {C : Finset S}
variable {α : I → ℝ} {η : ℝ} {L : Scheme I S}
variable {scope : I → Finset S} {label : I → S → I → ℝ} {y : I → I → ℝ}
variable {U : S → Set (I → ℝ)} {x : Mix A s}

open Classical in
/-- Witness arriving from the levels immediately below a critical value. -/
structure Incoming (D : G.Data) (η : ℝ) (U : S → Set (I → ℝ)) (α : I → ℝ)
    (C : Finset S) (L : Scheme I S) (scope : I → Finset S)
    (label : I → S → I → ℝ) (y : I → I → ℝ) : Prop where
  ok : L.Correct D.m η α C
  sub : ∀ i, C ⊆ scope i
  ext : ∀ i, Guardian.Exterior D η U (scope i) (label i)
  active : ∀ i, i ∉ L.book.members → scope i = C
  point : ∀ i t, t ∈ scope i → t ∉ C → y i ∈ U t
  owner : ∀ i, y i i = α i
  above : ∀ i, α ≤ y i
  ray : ∀ i, L.ray i = outside (scope i)
  high : ∀ i t, L.high i t = if t ∈ scope i then 0 else label i t i - α i
  low : ∀ i ∈ L.book.members, ∀ t, L.low i t = D.lo η t i - α i
  free : ∀ i, i ∉ L.book.members → L.low i = L.high i
  unresolved : ∀ i t, t ∈ scope i → t ∉ C → ¬ G.Statewise t
end

/-! Continuation of the free-owner scores after a block of contractions.
First move the hazards. Then move all exterior labels. -/
section
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}
variable {m : S → I → ℝ} {M r g n : ℝ} {k : I}
namespace Scheme
variable {L R : Scheme I S}
variable {H : Finset S} {d : I → S → ℝ} {e : S → ℝ}

variable {Y : Type} [MetricSpace Y] {v : Y → I → S → ℝ} {a' : Y → S → ℝ}

omit [Fintype I] [Fintype S] in
theorem rebase_family (L : Scheme I S)
    (cv : ∀ i t, Continuous fun y => v y i t) (ca : ∀ t, Continuous fun y => a' y t) :
    Family (fun y => L.rebase (v y) (a' y)) := by
  refine ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun i => continuous_const (y := L.book.seed i),
    ?_,?_,?_,fun i j => continuous_const (y := L.row i j)⟩
  · intro i t
    by_cases hi : i ∈ L.book.members
    · simp only [rebase,hi,↓reduceIte]
      exact continuous_const
    simpa only [rebase,hi,↓reduceIte] using cv i t
  · intro i t
    by_cases hi : i ∈ L.book.members
    · simp only [rebase,hi,↓reduceIte]
      exact continuous_const
    simpa only [rebase,hi,↓reduceIte] using cv i t
  intro i t
  by_cases hi : i ∈ L.book.members
  · simp only [rebase,hi,↓reduceIte]
    exact continuous_const
  simpa only [rebase,hi,↓reduceIte] using ca t

theorem Link.move [PreconnectedSpace Y] [∀ s i, Nonempty (A s i)]
    (h : L.Link G D.m η α H C g) (sub : H ⊆ L.book.root)
    (cv : ∀ i t, Continuous fun y => v y i t) (ca : ∀ t, Continuous fun y => a' y t)
    (ok : ∀ y, L.Motion G D.m η α H C g (v y) (a' y)) (hs : s ∈ C)
    (p q : Y) (hp : (L.rebase (v p) (a' p)).Carries G C s n) :
    (L.rebase (v q) (a' q)).Carries G C s n := by
  obtain ⟨M,hM,bd⟩ := L.bounded
  refine Scheme.move (β := fun _ => α) (rebase_family L cv ca)
    (fun y => h.correct sub (ok y)) hs ?_ p q hp
  filter_upwards [common_tests h.valid h.gap hM] with r hr
  intro hp y
  exact hr hp (L.rebase (v y) (a' y)) rfl α le_rfl (h.correct sub (ok y)) (h.high (ok y) hM bd) _ hs

theorem Link.origin (h : L.Link G m η α H C g)
    (ray : ∀ i, i ∉ L.book.members → L.ray i = outside H)
    (he : outside H ≤ e ∧ e ≤ outside C) :
    L.Motion G m η α H C g L.high e := by
  refine ⟨he,fun i _ t => (h.floor i t).1.trans (h.floor i t).2,
    fun i _ t ht => (h.vanish i t ht).2.1,?_⟩
  intro i hi s hs x hx a hz
  have loss := h.rates i _ hs _ hx a hz
  rw [← h.sup.sum, value L i _ hi,ray i hi] at loss
  exact loss

omit [Fintype I] [Fintype S] in
theorem same_rebase (low : ∀ i, i ∉ L.book.members → L.low i = L.high i)
    (ray : ∀ i, i ∉ L.book.members → L.ray i = e) : L.rebase L.high e = L := by
  have a : (fun i => if i ∈ L.book.members then L.low i else L.high i) = L.low := by
    funext i
    by_cases hi : i ∈ L.book.members
    · exact ite_eq_left hi
    rw [ite_eq_right hi,low i hi]
  have b : (fun i => if i ∈ L.book.members then L.ray i else e) = L.ray := by
    funext i
    by_cases hi : i ∈ L.book.members
    · exact ite_eq_left hi
    rw [ite_eq_right hi,ray i hi]
  simp only [rebase,a,b,ite_self]

theorem Link.change_hazard [∀ s i, Nonempty (A s i)]
    (h : L.Link G D.m η α H C g) (sub : H ⊆ L.book.root)
    (low : ∀ i, i ∉ L.book.members → L.low i = L.high i)
    (ray : ∀ i, i ∉ L.book.members → L.ray i = outside H)
    (hs : s ∈ C) (carry : L.Carries G C s n) :
    (L.rebase L.high (outside C)).Carries G C s n := by
  let _ : PreconnectedSpace Segment := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let f := segment (outside H) (outside C)
  have hc (t : S) : Continuous (fun z => f z t) :=
    cont_interp continuous_subtype_val continuous_const continuous_const
  have ok (z : Segment) : L.Motion G D.m η α H C g L.high (f z) :=
    h.origin ray ⟨fun t => le_interp z.property le_rfl (outside_antitone h.subset t),
      fun t => interp_le z.property (outside_antitone h.subset t) le_rfl⟩
  have step := h.move (v := fun _ => L.high) sub (fun _ _ => continuous_const) hc ok hs
    startPoint endPoint (n := n)
  have h0 : f startPoint = outside H := segment_zero _ _
  have h1 : f endPoint = outside C := segment_one _ _
  rw [h0,h1,same_rebase low ray] at step
  exact step carry

end Scheme
end

/-! Interface for the nested family. The contact data are needed only
for obstructions that have reached the pending set of a completed tuple. -/
section
variable {G : Game A} {s : S} {D : G.Data} {C : Finset S}
variable {α : I → ℝ} {η : ℝ} {L : Scheme I S}
variable {scope : I → Finset S} {label : I → S → I → ℝ} {y : I → I → ℝ}
variable {U : S → Set (I → ℝ)} {x : Mix A s}

open Morse
variable [∀ s i, Nonempty (A s i)]

/-- Existence of an incoming witness. -/
def HasIncoming (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) (a : ℝ)
    (Y : S → Set (I → ℝ)) (C : Finset S) : Prop :=
  ∃ h : D.Tuple η V a Y, ∃ α L scope label y,
    Incoming D η Y α C L scope label y ∧
    (∀ s ∈ C, Minima (Y s) α) ∧ G.WeakComm D.m α η C ∧
    ∀ s ∈ C, L.Passes G C s ∧ L.Carries G C s (h.N s)

/-- Initial, continuation and critical-level conditions for descent. -/
structure Sources (D : G.Data) (η c : ℝ) (V : S → (I → ℝ) → ℝ)
    (Reg Arr : Obstacle I S) : Prop where
  land : G.Landscape D η c V
  top : ∀ {b W}, 0 < b → b ∉ heights V (D.lo η) G.high →
    ∀ hw : D.Tuple η V b W, (∀ s, ¬ G.Statewise s → W s = D.box η s) →
      (∀ s, ¬ G.Statewise s → hw.N s = 1) → ∀ K, ¬ Reg b W K
  asc : ∀ {a b U W}, Regular D η c V a b U W → ∀ K, Reg a U K →
    ∃ B, D.Boundary η V Reg Arr b W B
  birth : ∀ {a U n} (E : Event D η c V a U n), a ∈ heights V (D.lo η) G.high →
    E.Approach Reg → ∀ {w H u W R} (F : Phase D η c V a U n w H u W),
      F.Birth R → E.Protected (Arr a) H W → False
  start : ∀ {a U n} (E : Event D η c V a U n), a ∈ heights V (D.lo η) G.high →
    E.Approach Reg → ∀ {w H u W} (_F : Phase D η c V a U n w H u W),
      (∀ s ∉ H, U s = closure (W s)) → E.Protected (Arr a) H W
  nonempty : ∀ {a Y C}, Arr a Y C → C.Nonempty
  common : ∀ {a Y C}, Arr a Y C → ∀ s ∈ C, ∀ t ∈ C, Y s = Y t
  arrival : ∀ {a U n w H u W} (_F : Phase D η c V a U n w H u W)
    {Y C} (h : Completion D η V a U H W Y), (∀ s, ¬ G.Statewise s → 0 < h.tuple.N s) →
      C ⊆ H → Arr a Y C → HasIncoming D η V a Y C
end

/-! Compactness at vanishing cutoffs. The cutoff comparison passes to
the limit even when the limiting action never leaves the contact scope. -/
section
variable {G : Game A} {s : S} {D : G.Data} {C : Finset S}
variable {α : I → ℝ} {η : ℝ} {L : Scheme I S}
variable {scope : I → Finset S} {label : I → S → I → ℝ} {y : I → I → ℝ}
variable {U : S → Set (I → ℝ)} {x : Mix A s}

variable {r : ℝ} {M : ∀ i, Finset (A s i)}

/-- Limit of equilibria for a sequence of vanishing perturbations. -/
def Scheme.Accumulates (L : Scheme I S) (G : Game A) (C : Finset S) (s : S) (x : Mix A s) :=
  ∃ᶠ q : ℝ × Mix A s in 𝓝 (0,x), ∃ hr, q.2 ∈ (L.game q.1 hr).Z G C s

namespace Incoming
variable (h : Incoming D η U α C L scope label y)
include h

theorem upper (hx : G.Stays C x) (hr : 0 < r) {i : I} {d : A s i}
    (hd : r ≤ chance G (scope i) x i d) :
    (L.game r hr).score G s x i d = (G.response x i d).mean (L.high i) := by
  rw [Device.score,(h.ok.sound hr).untilted hx]
  have hi : (L.game r hr).risk G x i d = chance G (scope i) x i d := by
    change (G.response x i d).mean (L.ray i) = _
    rw [h.ray]
    rfl
  have he : ramp ((L.game r hr).r / 2) ((L.game r hr).risk G x i d) = 1 := by
    rw [hi]
    exact ramp_one (half_pos hr)
      (by change 2 * (r/2) ≤ _; rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)])
  apply Law.congr_support
  intro t _
  rw [Device.inc,he,interp_one]
  rfl

theorem lower (hx : G.Stays C x) (hr : 0 < r) {i : I} {d : A s i}
    (hd : chance G (scope i) x i d ≤ 0) :
    (L.game r hr).score G s x i d = (G.response x i d).mean (L.low i) := by
  rw [Device.score,(h.ok.sound hr).untilted hx]
  have hi : (L.game r hr).risk G x i d = chance G (scope i) x i d := by
    change (G.response x i d).mean (L.ray i) = _
    rw [h.ray]
    rfl
  have he : ramp ((L.game r hr).r / 2) ((L.game r hr).risk G x i d) = 0 := by
    rw [hi]
    exact ramp_zero (half_pos hr) (hd.trans (half_pos hr).le)
  apply Law.congr_support
  intro t _
  rw [Device.inc,he,interp_zero]
  rfl

theorem safe (hx : L.Accumulates G C s x) : G.Admits D.m α η C x := by
  refine (compact_admits (G := G)
    (w := α) (η := η) (C := C) D.m s).isClosed.mem_of_frequently_of_tendsto
    (f := Prod.snd) (hx.mono ?_) (continuous_snd.tendsto _)
  rintro q ⟨hr,hz⟩
  exact (h.ok.sound hr).safe hz

theorem weak (hx : L.Accumulates G C s x) (i : I) (d : A s i) :
    (G.response x i d).mean (L.high i) ≤ 0 := by
  rcases le_or_gt (chance G (scope i) x i d) 0 with hz | hp
  · exact (zero_off (f := L.high i)
      (fun t ht => by rw [h.high,ite_eq_left ht]) (hazard_closed hz)).le
  have hc : Continuous (fun z : Mix A s => (G.response z i d).mean (L.high i)) :=
    cont_mean (cont_response G continuous_id i d) (fun _ => continuous_const)
  have he : ∀ᶠ q : ℝ × Mix A s in 𝓝 (0,x), q.1 < chance G (scope i) q.2 i d :=
    (isOpen_lt continuous_fst ((chance_cont i d).comp continuous_snd)).mem_nhds hp
  refine le_of_tendsto_of_tendsto_of_frequently
    ((hc.comp continuous_snd).tendsto (0,x)) tendsto_const_nhds ((hx.and_eventually he).mono ?_)
  rintro q ⟨⟨hr,hz⟩,hq⟩
  exact (h.upper ((h.ok.sound hr).safe hz).1 hr hq.le).symm.le.trans ((h.ok.sound hr).nonpos hz i d)

end Incoming

variable {J : Finset (∀ i, Finset (A s i))}

theorem Scheme.cover (hw : ∀ M ∈ J, Saddle.Wall G C s M)
    (hl : ∀ x, L.Accumulates G C s x → ∃ M ∈ J, x ∈ rectangle M) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ hr, ∀ z ∈ (L.game r hr).Z G C s, ∃ M ∈ J, z ∈ rectangle M := by
  have hf : ∀ᶠ r : ℝ in 𝓝 0, ∀ z ∈ (Set.univ : Set (Mix A s)), ∀ hr,
      z ∈ (L.game r hr).Z G C s → ∃ M ∈ J, z ∈ rectangle M := by
    refine isCompact_univ.eventually_forall_of_forall_eventually ?_
    intro x _
    by_cases hx : L.Accumulates G C s x
    · obtain ⟨M,hm,hM⟩ := hl x hx
      filter_upwards [(continuous_snd.tendsto ((0 : ℝ),x)).eventually ((hw M hm).confined hM)]
        with q hq hr hz
      exact ⟨M,hm,hq hz.2⟩
    filter_upwards [not_frequently.mp hx] with q hq hr hz
    exact (hq ⟨hr,hz⟩).elim
  filter_upwards [hf.filter_mono nhdsWithin_le_nhds] with r hr h z hz
  exact hr z (Set.mem_univ _) h hz
end

/-!
Only the current data need be kept. The account summarizes the older
cuts. A frozen coordinate retains its scope, labels and point, including
the point on every state that has since been deleted from its scope.
-/
section
variable {G : Game A} {s : S} {C B : Finset S} {η c b : ℝ} {D : G.Data}
    {w α : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}
open Morse
variable [∀ s i, Nonempty (A s i)]
variable {H : Finset S} {g : ℝ} {k : I}
    {U W Y : S → Set (I → ℝ)} {v : S → ℝ} {y : I → I → ℝ} {L R : Scheme I S}

/-- Scheme together with the labels and points that witness its constraints. -/
structure File (I S : Type) where
  /-- Scheme currently being transported. -/
  plan : Scheme I S
  /-- States to which each player's entry applies. -/
  scope : I → Finset S
  /-- Payoff labels outside each player's scope. -/
  label : I → S → I → ℝ
  /-- Payoff point recorded for each player. -/
  pt : I → I → ℝ

namespace File
variable (P : File I S)

open Classical in
/-- Current state set, payoff minima and communication conditions. -/
structure State (D : G.Data) (η : ℝ) (U : S → Set (I → ℝ)) (α : I → ℝ)
    (C : Finset S) (v : S → ℝ) (g : ℝ) : Prop where
  ne : C.Nonempty
  root : C ⊆ P.plan.book.root
  ready : P.plan.Ready G D.m η α C g
  carry : ∀ s ∈ C, P.plan.Carries G C s (v s)
  sub : ∀ i, C ⊆ P.scope i
  unsolved : ∀ i t, t ∈ P.scope i → ¬ G.Statewise t
  inputs : ∀ i, D.Inputs η (P.label i)
  ext : ∀ i, Guardian.Exterior D η U (P.scope i) (P.label i)
  current : ∀ i, i ∉ P.plan.book.members → P.scope i = C
  frozen : ∀ i ∈ P.plan.book.members, ∀ t ∈ P.scope i, P.pt i ∈ U t
  owner : ∀ i, P.pt i i = α i
  above : ∀ i, α ≤ P.pt i
  ray : ∀ i, P.plan.ray i = outside (P.scope i)
  high : ∀ i t, P.plan.high i t = if t ∈ P.scope i then 0 else P.label i t i - α i
  low : ∀ i ∈ P.plan.book.members, P.plan.low i = Scheme.delta D.m η α i
  free : ∀ i, i ∉ P.plan.book.members → P.plan.low i = P.plan.high i

/-- Contact conditions for the recorded players. -/
structure Contacts (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) (b : ℝ)
    (U : S → Set (I → ℝ)) (C : Finset S) : Prop where
  point : ∀ i, i ∉ P.plan.book.members → ∀ t ∈ C, P.pt i ∈ closure (U t)
  facing : ∀ i, i ∉ P.plan.book.members → ∀ t ∈ C,
    Facing (V t) (D.lo η t) (G.high t) i (P.pt i)
  height : ∀ i, i ∉ P.plan.book.members → ∀ t ∈ C, V t (P.pt i) = b
  row : ∀ i, i ∉ P.plan.book.members → ∀ t ∈ C,
    P.plan.row i = weights (V t) (P.pt i) i P.plan.book.seed

/-- A file with the required state and contact data. -/
structure Present (D : G.Data) (η : ℝ) (V : S → (I → ℝ) → ℝ) (b : ℝ)
    (U : S → Set (I → ℝ)) (α : I → ℝ) (C : Finset S) (v : S → ℝ) (g : ℝ) :
    Prop extends P.State D η U α C v g, P.Contacts D η V b U C where
  live : ∀ t ∈ C, ¬ G.Statewise t
  minima : ∀ t ∈ C, Minima (U t) α
  common : ∀ s ∈ C, ∀ t ∈ C, U s = U t
  comm : G.WeakComm D.m α η C

variable {P}

theorem State.incoming (h : P.State D η U α C v g) :
    Incoming D η U α C P.plan P.scope P.label P.pt := by
  refine ⟨h.ready.toCorrect,h.sub,h.ext,h.current,?_,h.owner,h.above,h.ray,h.high,
    fun i hi t => congrFun (h.low i hi) t,h.free,fun i t ht _ => h.unsolved i t ht⟩
  intro i t ht hn
  by_cases hi : i ∈ P.plan.book.members
  · exact h.frozen _ hi _ ht
  rw [h.current i hi] at ht
  exact (hn ht).elim

theorem State.upper (h : P.State D η U α C v g) (sub : U ≤ W) : P.State D η W α C v g :=
  { h with
    frozen := fun i hi t ht => sub t (h.frozen i hi t ht)
    ext := fun i t ht => ⟨(h.ext i t ht).1,fun hs =>
      ⟨sub t ((h.ext i t ht).2 hs).1,((h.ext i t ht).2 hs).2⟩⟩ }

theorem State.bound (h : P.State D η U α C v g) (t : S) (ht : t ∈ C) (i : I) :
    D.m t i ≤ α i + η :=
  sub_nonpos.mp ((h.ready.floor i t).1.trans_eq (h.ready.vanish i t ht).1)

theorem State.tight (h : P.State D η U α C v g) (i : I) (hi : i ∈ P.plan.book.members)
    (t : S) (ht : t ∈ C) : α i = D.lo η t i := by
  change _ = D.m t i - η
  linarith only [h.ready.tight i hi t ht]

theorem State.strong (h : P.State D η U α C v g) (i : I)
    (hi : i ∉ P.plan.book.members) : P.plan.ray i = outside C := by
  rw [h.ray,h.current i hi]

theorem State.hasIncoming (h : P.State D η U α C v g)
    (tu : D.Tuple η V b U) (hv : ∀ s ∈ C, v s = tu.N s)
    (hm : ∀ s ∈ C, Minima (U s) α) (hc : G.WeakComm D.m α η C) :
    HasIncoming D η V b U C :=
  ⟨tu,α,P.plan,P.scope,P.label,P.pt,h.incoming,hm,hc,fun s hs =>
    ⟨h.ready.passes hs,(hv s hs) ▸ h.carry s hs⟩⟩

theorem Present.region (h : P.Present D η V b U α C v g)
    (land : G.Landscape D η c V) (tu : D.Tuple η V b U) : Region D η c V C α := by
  refine h.comm.region land h.live (fun t ht => ?_)
  rw [Data.box_eq]
  exact (h.minima t ht).bounds
    ((part_subset ((tu t).2 (h.live t ht))).trans Set.inter_subset_left)

theorem Present.contact (h : P.Present D η V b U α C v g)
    (land : G.Landscape D η c V) (tu : D.Tuple η V b U)
    (i : I) (hi : i ∉ P.plan.book.members) : SharedContact D η c V C (P.pt i) := by
  obtain ⟨s,hs⟩ := h.ne
  exact ((h.region land tu).at_label (h.above i) (h.facing i hi _ hs).box.2).contact

omit [∀ s i, Nonempty (A s i)] in
/-- There are only finitely many bottom classes. Choose one that occurs for
arbitrarily small positive slack. Its routes may depend on the slack. -/
private theorem bottom_routes (G : Game A) (m : S → I → ℝ) (α : I → ℝ)
    (η : ℝ) (ne : C.Nonempty) :
    ∃ B, (∀ ρ, 0 < ρ → G.Communicates m (fun i => α i + η) ρ B) ∧
      ∃ κ, η < κ ∧ FiniteGraph.BottomIn (G.Edge m α κ C) C B := by
  have ev : ∀ᶠ κ : ℝ in 𝓝[>] η, ∃ B, FiniteGraph.BottomIn (G.Edge m α κ C) C B :=
    Eventually.of_forall fun κ => FiniteGraph.exists_bottomIn (G.Edge m α κ C)
      (fun s t he => by obtain ⟨_,x,hx,hp⟩ := he; exact hx.1 t hp) ne
  obtain ⟨B,hB⟩ := frequently_exists.mp ev.frequently
  obtain ⟨κ,bot,hκ⟩ := (hB.and_eventually self_mem_nhdsWithin).exists
  refine ⟨B,?_,κ,hκ,bot⟩
  intro ρ hp
  have small : ∀ᶠ r in 𝓝[>] η, r < η + ρ :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith))
  obtain ⟨r,hr,lt⟩ := (hB.and_eventually small).exists
  exact (communicates_bottom hr).raise fun i => by
    rw [add_assoc]
    exact add_le_add_right lt.le _

theorem Present.top (h : P.Present D η V b U α C v g)
    (full : P.plan.Covered D.m η α C)
    (box : ∀ s ∈ C, U s = D.box η s) (one : ∀ s ∈ C, v s = 1) : False := by
  have tight (i : I) : i ∈ P.plan.book.members := by
    by_contra hn
    obtain ⟨s,hs⟩ := h.ne
    have low : D.lo η s ∈ D.box η s := by
      rw [Data.box_eq]
      exact ⟨le_rfl,fun j => ((h.minima s hs).bounds (by
        rw [box s hs,Data.box_eq])).1 j |>.trans
          (((h.minima s hs).bounds (by rw [box s hs,Data.box_eq])).2 j)⟩
    rw [← box s hs] at low
    have le : α i ≤ D.m s i - η := (h.minima s hs).lower _ (subset_closure low) i
    linarith only [le,full i hn s hs]
  -- Restrict before choosing the cutoff. The usual restriction lemma then
  -- supplies the exit tests on B, with the same selected equilibrium sets.
  obtain ⟨B,routes,κ,lt,bot⟩ := bottom_routes G D.m α η h.ne
  have ready := h.ready.neutral bot lt
  have ev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s ∈ B, ∀ hr : 0 < r,
      (P.plan.game r hr).Tested G B s ∧ v s ≤ (P.plan.game r hr).number G B s := by
    refine B.eventually_all.mpr fun s hs => ?_
    have carry := Scheme.neutral_carries h.ready.toCorrect bot lt hs (h.carry s (bot.2.1 hs))
    exact ((ready.passes hs).and carry).mono fun _ h' hr => ⟨h'.1 hr,h'.2 hr⟩
  obtain ⟨r,hp,hr⟩ := (ev.and (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin)).exists
  obtain ⟨s,hs⟩ := bot.1
  apply h.live s (bot.2.1 hs)
  exact (ready.toCorrect.sound hr).top
    (fun i => by simpa only [Scheme.game,Scheme.costs,tight i,↓reduceIte]
      using P.plan.weight_pos hr i)
    (fun s hs => (hp s hs hr).1)
    (fun s hs => ne_of_gt (zero_lt_one.trans_eq (one s (bot.2.1 hs)).symm |>.trans_le
      (hp s hs hr).2)) routes s hs

end File
end

end MathEconLib.GameTheory.Stochastic.Game.Nested
end
