/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Nested.Rates

/-!
# Nested Charge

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

/-! A common cutoff works even as the last activating coefficient
tends to zero. The actual strict loss can tend to zero with it. -/
section
variable {m : S → I → ℝ} {M r g z n : ℝ} {k : I}
namespace Scheme
variable {L R : Scheme I S}

/-- Left endpoint of the interpolation interval. -/
def startPoint : Segment := ⟨0,le_rfl,zero_le_one⟩
/-- Right endpoint of the interpolation interval. -/
def endPoint : Segment := ⟨1,zero_le_one,le_rfl⟩

theorem segment_positive {v : Segment} (h : v ≠ startPoint) : 0 < (v:ℝ) :=
  v.property.1.lt_of_ne (fun he => h (Subtype.ext he.symm))

theorem end_ne : endPoint ≠ startPoint :=
  fun h => one_ne_zero (congrArg Subtype.val h : (1:ℝ) = 0)

namespace Cut
variable (h : L.Cut G m η α C B g k)
include h

theorem gap_at : ∃ d : ℝ, 0 < d ∧ ∀ t ∈ C, t ∉ B → delta m η α k t ≤ -d := by
  have ha : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ t ∈ C, t ∉ B → delta m η α k t ≤ -d := by
    refine eventually_all.mpr fun t => ?_
    by_cases hm : t ∈ C ∧ t ∉ B
    · have hp := neg_pos.mpr (h.negative t hm.1 hm.2)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hp)] with d hd
      change d ≤ -delta m η α k t at hd
      exact fun _ _ => by linarith
    exact Eventually.of_forall fun _ h1 h2 => (hm ⟨h1,h2⟩).elim
  exact ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and ha).exists

theorem pricing :
    ∃ M d : ℝ, 0 ≤ M ∧ 0 < d ∧ ∀ z : Segment,
      Pricing C B (L.high k) (stage m η α C k z) M (z.val*d) := by
  obtain ⟨d,hd,hd'⟩ := h.gap_at
  obtain ⟨M,hM,bd⟩ := L.bounded
  refine ⟨M+d,d,by positivity,hd,fun z => ⟨?_,?_⟩⟩
  · intro t
    by_cases ht : t ∈ C
    · simp [outside,ht,(h.vanish k t ht).2.1]
    simp only [outside,ht,↓reduceIte,mul_one]
    exact (bd k t).trans (le_add_of_nonneg_right hd.le)
  intro t
  by_cases ht : t ∈ C
  · by_cases hb : t ∈ B
    · have hz := ((h.correct z).vanish k t hb).1
      simp only [add,replace,Function.update_self] at hz
      simp [hz,outside,ht,hb]
    simp only [stage,segment,initialScore,ht,↓reduceIte,interp,mul_zero,zero_add,outside,hb,
      mul_one,zero_sub,← mul_neg]
    exact mul_le_mul_of_nonneg_left (hd' t ht hb) z.property.1
  have hn : t ∉ B := fun ht' => ht (h.sub ht')
  simp only [outside,ht,hn,↓reduceIte,mul_one]
  have zle : z.val*d ≤ d := mul_le_of_le_one_left hd.le z.property.2
  exact ((h.bound z t).2.trans (bd k t)).trans (by linarith)

theorem ready : (L.add C k (delta m η α k)).Ready G m η α B g := by
  obtain ⟨M,d,hM,hd,hp⟩ := h.pricing
  have p := hp endPoint
  change Pricing C B _ (segment _ _ ⟨1,zero_le_one,le_rfl⟩) M (1*d) at p
  rw [segment_one,one_mul] at p
  have ok := h.correct endPoint
  unfold stage endPoint at ok
  rw [segment_one] at ok
  exact ⟨ok,h.support _,h.valid.add h.free (h.sup.inactive h.free) h.sub
    (Subset.refl _) hM hd p,h.new_rates _,h.gap⟩

theorem uniform (hs : s ∈ B) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ hr : 0 < r, ∀ z : Segment, z ≠ startPoint →
      ((L.add C k (stage m η α C k z)).game r hr).Tested G B s := by
  obtain ⟨M,d,hM,hd,hp⟩ := h.pricing
  obtain ⟨N,hN,bn⟩ := L.bounded
  have low := h.valid.priced (g := d) (d := L.high k) h.free (h.sup.inactive h.free) h.sub
    (Subset.refl _) hM
  filter_upwards [low,(L.add C k (delta m η α k)).large h.gap N] with r lr sr
  intro hr z hz
  have hpos := mul_pos (segment_positive hz) hd
  have lo := lr _ _ hpos.le (mul_le_of_le_one_left hd.le z.property.2) (hp z)
  exact test (h.correct z) hr hpos lo hs
    ((h.new_rates _).high (h.correct z) (h.support _) bn) hN sr

end Cut
end Scheme
end

/-! At an equilibrium staying in the parent class, the new player's
maximum score is nonnegative. Every positive charge therefore eliminates
all transitions to a deleted state. -/
section
variable {m : S → I → ℝ} {M r g z n : ℝ} {k : I}
namespace Scheme
variable {L R : Scheme I S}

variable [∀ s i, Nonempty (A s i)]

namespace Cut
variable (h : L.Cut G D.m η α C B g k) (hs : s ∈ B) (hr : 0 < r)
include h hr

omit [∀ s i, Nonempty (A s i)] in
theorem scores (s : S) (l : S → ℝ) :
    ((L.replace k l).game r hr).score G s = ((L.add C k l).game r hr).score G s :=
  Device.score_eq G rfl rfl rfl rfl (h.ratio hr l)

include hs

theorem shrink {v : Segment} (hv : v ≠ startPoint)
    (hx : x ∈ eqSet (((L.add C k (stage D.m η α C k v)).game r hr).score G s))
    (st : G.Stays C x) : G.Stays B x := by
  let l := stage D.m η α C k v
  let R := (L.add C k l).game r hr
  let E := (L.replace k l).game r hr
  have he : E.score G s = R.score G s := h.scores hr s l
  obtain ⟨d,hd⟩ := (row_of_tendsto G k ((D.floors.converges D.caps) k) s).2 (R.tilt G x k)
  rw [(h.keep s (h.sub hs)).mp hs] at hd
  have hn : 0 ≤ (x k).mean (E.score G s x k) := by
    rw [he]
    exact (sub_nonneg.mpr hd).trans
      (((h.correct v).sound hr).dominates G x k d |>.trans ((eqSet_iff _ _).mp hx k d))
  have eq : E.tilt G x k = x := (h.toCorrect.sound hr).untilted st k
  rw [← E.score_expect G x k,eq] at hn
  have le : 0 ≤ (transition G x).mean l := by
    rw [transition_mean]
    refine hn.trans_eq (Law.congr_support _ ?_)
    intro a ha
    have low : E.risk G x k (a k) ≤ 0 :=
      (h.toCorrect.sound hr).on_support st k _ (action_of_pos ha k)
    have el : E.inc G x k (a k) = l := by
      funext t
      rw [Device.inc,ramp_zero (half_pos E.pos) (low.trans (half_pos E.pos).le),interp_zero]
      exact congrFun (Function.update_self k l L.low) t
    rw [el]
  have neg (t : S) (ht : t ∈ C) (hb : t ∉ B) : l t < 0 := by
    simp only [l,stage,segment,initialScore,ht,↓reduceIte,interp,mul_zero,zero_add]
    exact mul_neg_of_pos_of_neg (segment_positive hv) (h.negative t ht hb)
  have nonpos (t : S) (ht : 0 < (transition G x).mass t) : l t ≤ 0 := by
    by_cases hm : t ∈ B
    · have hz := ((h.correct v).vanish k t hm).1
      simp only [add,replace,Function.update_self] at hz
      exact hz.le
    exact (neg t (st t ht) hm).le
  intro t ht
  by_contra hb
  exact (neg t (st t ht) hb).ne ((transition G x).at_ceiling le nonpos t ht)

omit h hs hr [∀ s i, Nonempty (A s i)] [Fintype I] [Fintype S] in
theorem families (L : Scheme I S) (k : I) (C : Finset S) (m : S → I → ℝ) (η : ℝ) (α : I → ℝ) :
    Family (fun z => L.replace k (stage m η α C k z)) ∧
    Family (fun z => L.add C k (stage m η α C k z)) := by
  have lo (i : I) (t : S) :
      Continuous (fun z => Function.update L.low k (stage m η α C k z) i t) := by
    by_cases he : i = k
    · subst i
      simp only [Function.update_self,stage,segment]
      exact cont_interp continuous_subtype_val continuous_const continuous_const
    simp only [Function.update_of_ne he]
    exact continuous_const
  have ce : Family (fun z => L.replace k (stage m η α C k z)) :=
    ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun i => continuous_const (y := L.book.seed i),lo,
      fun i t => continuous_const (y := L.high i t),fun i t => continuous_const (y := L.ray i t),
      fun i j => continuous_const (y := L.row i j)⟩
  refine ⟨ce,fun _ _ => rfl,?_,ce.seed,lo,ce.high,ce.ray,ce.row⟩
  intro v z i
  by_cases hi : i = k
  · subst i
    simp only [add,Account.extend,Function.update_self]
  simp only [add,Account.extend,Function.update_of_ne hi]

omit hr in
theorem transfer (carry : L.Carries G C s n) :
    (L.add C k (delta D.m η α k)).Carries G B s n := by
  apply (h.prepared hs carry).transfer
  let E (v : Segment) := L.replace k (stage D.m η α C k v)
  let R (v : Segment) := L.add C k (stage D.m η α C k v)
  have old : E startPoint = L.replace k (initialScore D.m η α C k) := by
    unfold E stage startPoint
    rw [segment_zero]
  have new : R endPoint = L.add C k (delta D.m η α k) := by
    unfold R stage endPoint
    rw [segment_one]
  rw [← old,← new]
  have ready : (E startPoint).Ready G D.m η α C g := old.symm ▸ h.prepare
  filter_upwards [ready.passes (h.sub hs),h.uniform hs] with r ho hn
  intro hr
  let _ : PreconnectedSpace Segment := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨ce,ct⟩ := families L k C D.m η α
  apply Device.contract (k := k) (ct.fixed hr) (ce.fixed hr) h.sub hs
    (fun v => h.scores hr s _) (ready.toCorrect.sound hr) (fun v => (h.correct v).sound hr)
    (ho hr) (hn hr) _ _ (fun v hv _ hx => h.shrink hs hr hv hx) endPoint end_ne
  · exact ite_eq_right h.free
  intro v i hi x
  funext d
  have eq : ((E v).game r hr).inc G x i d = ((E startPoint).game r hr).inc G x i d := by
    funext t
    simp only [Device.inc,Device.risk,game,E,replace,Function.update_of_ne hi]
  change ((E v).game r hr).score G s x i d = ((E startPoint).game r hr).score G s x i d
  rw [Device.score,Device.score,eq]
  rfl

end Cut
end Scheme
end

/-!
Several contractions at a single height can be treated together.
If a unilateral change reaches only the deleted states, some old
recipient records a strict loss. This assertion survives a further cut.
-/
section
variable {m : S → I → ℝ} {M r g z n : ℝ} {k : I}
namespace Scheme
variable {L R : Scheme I S}

variable {H : Finset S} {κ : ℝ}

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem outside_antitone (h : B ⊆ C) : outside C ≤ outside B := by
  intro t
  by_cases ht : t ∈ B
  · simp [outside,ht,h ht]
  simp only [outside,ht,↓reduceIte]
  split <;> norm_num

theorem adm_parent (h : B ⊆ C) (hx : G.Admits m α η B x) : G.Admits m α η C x :=
  ⟨hx.1.mono h,hx.2⟩

theorem neutral_stay (bot : FiniteGraph.BottomIn (G.Edge m α κ C) C B)
    (lt : η < κ) (hs : s ∈ B) (hx : G.Admits m α η C x) : G.Stays B x :=
  fun t ht => bot.2.2.1 s hs t
    ⟨bot.2.1 hs,x,⟨hx.1,fun i d => (hx.2 i d).trans (add_le_add_right lt.le _)⟩,ht⟩

theorem Ready.neutral (h : L.Ready G m η α C g)
    (bot : FiniteGraph.BottomIn (G.Edge m α κ C) C B) (lt : η < κ) : L.Ready G m η α B g := by
  refine ⟨⟨?_,?_,?_,h.floor,h.limits⟩,h.sup,h.valid.neutral bot lt,
    fun k => (h.rates k).mono bot.2.1 le_rfl,h.gap⟩
  · exact fun i hi t ht => h.tight _ hi _ (bot.2.1 ht)
  · exact fun i t ht => h.vanish i _ (bot.2.1 ht)
  exact fun i t => ⟨(h.ray i t).1,(h.ray i t).2.trans (outside_antitone bot.2.1 t)⟩

theorem neutral_carries [∀ s i, Nonempty (A s i)] (h : L.Correct m η α C)
    (bot : FiniteGraph.BottomIn (G.Edge m α κ C) C B) (lt : η < κ)
    (hs : s ∈ B) (carry : L.Carries G C s n) : L.Carries G B s n := by
  apply carry.transfer
  refine Eventually.of_forall fun r hr => ?_
  have eq : (L.game r hr).Z G C s = (L.game r hr).Z G B s := by
    ext x
    exact ⟨fun hx => ⟨hx.1,hazard_zero (neutral_stay bot lt hs ((h.sound hr).safe hx))⟩,
      fun hx => ⟨hx.1,hazard_zero (Stays.mono (hazard_closed hx.2.le) bot.2.1)⟩⟩
  rw [Device.number,Device.number,eq]

theorem neutral_chance (bot : FiniteGraph.BottomIn (G.Edge m α κ C) C B) (lt : η < κ)
    (hs : s ∈ B) (hx : G.Admits m α η B x) (k : I) (d : A s k)
    (hp : 0 < chance G B x k d) : 0 < chance G C x k d := by
  obtain ⟨z,_⟩ := (joint x).some_mass
  let a := Function.update z k d
  have he : a k = d := Function.update_self _ _ _
  have stay (K : Finset I) (hK : K ⊂ ({k} : Finset I)) : G.Stays B (force x a K) := by
    have hc := card_lt_card hK
    rw [card_singleton] at hc
    have eq := card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hc))
    rw [eq,show force x a ∅ = x by funext j; simp [force]]
    exact hx.1
  obtain ⟨M,hM,bd⟩ := bottom_ratio bot lt
  have h := bd _ hs x (adm_parent bot.2.1 hx) a {k} stay
  rw [← chance_forced,← chance_forced,he] at h
  exact pos_of_mul_pos_right (hp.trans_le h) hM.le

/-- Conditions for introducing another constraint continuously. -/
structure Link (L : Scheme I S) (G : Game A) (m : S → I → ℝ)
    (η : ℝ) (α : I → ℝ) (H C : Finset S) (g : ℝ) : Prop
    extends Ready L G m η α C g where
  subset : C ⊆ H
  sign : ∀ i ∈ L.book.members, ∀ t ∈ H, L.low i t ≤ 0
  strict : ∀ s ∈ C, ∀ x : Mix A s, G.Admits m α η C x → ∀ i d,
    0 < chance G C x i d → chance G H x i d = 0 →
    ∃ j ∈ L.book.members, (G.response x i d).mean (L.low j) < 0

theorem Ready.refl (h : L.Ready G m η α C g) : L.Link G m η α C C g :=
  ⟨h,Subset.refl _,fun i _ t ht => (h.vanish i t ht).1.le,
    fun _ _ _ _ _ _ hp hz => (hp.ne' hz).elim⟩

theorem Link.neutral (h : L.Link G m η α H C g)
    (bot : FiniteGraph.BottomIn (G.Edge m α κ C) C B) (lt : η < κ) : L.Link G m η α H B g :=
  ⟨h.toReady.neutral bot lt,bot.2.1.trans h.subset,h.sign,fun s hs x hx i d hp =>
    h.strict s (bot.2.1 hs) x (adm_parent bot.2.1 hx) i d (neutral_chance bot lt hs hx i d hp)⟩

theorem Link.add (h : L.Link G m η α H C g)
    (cut : L.Cut G m η α C B g k) (hc : ∀ t ∈ H, m t k ≤ α k + η) :
    (L.add C k (delta m η α k)).Link G m η α H B g := by
  have hn (t : S) (ht : t ∈ H) : delta m η α k t ≤ 0 := by
    unfold delta
    linarith only [hc t ht]
  refine ⟨cut.ready,cut.sub.trans h.subset,?_,?_⟩
  · intro j hj t ht
    by_cases he : j = k
    · subst j
      simpa only [Scheme.add,replace,Function.update_self] using hn t ht
    simpa only [Scheme.add,replace,Function.update_of_ne he] using
      h.sign j ((mem_insert.mp hj).resolve_left he) t ht
  intro s hs x hx i d hp hz
  by_cases small : 0 < chance G C x i d
  · obtain ⟨j,hj,hneg⟩ := h.strict _ (cut.sub hs) x (adm_parent cut.sub hx) i d small hz
    refine ⟨j,mem_insert_of_mem hj,?_⟩
    have he : j ≠ k := fun he => cut.free (he ▸ hj)
    simpa only [Scheme.add,replace,Function.update_of_ne he] using hneg
  refine ⟨k,mem_insert_self _ _,?_⟩
  simp only [Scheme.add,replace,Function.update_self]
  have st : G.Stays C (Function.update x i (pointMass d)) := hazard_closed (le_of_not_gt small)
  by_contra! hle
  have zero := (G.response x i d).at_ceiling hle (fun t ht => hn t (h.subset (st t ht)))
  apply hp.ne'
  apply hazard_zero
  intro t ht
  by_contra hb
  exact (cut.negative t (st t ht) hb).ne (zero t ht)

end Scheme
end

/-! Resolve all first contacts at one level and take a bottom class.
Old contact labels and all owner rows are left in place until the last
contraction. The number of inactive coordinates strictly decreases at
each activation, even if the state set stays unchanged. -/
section
variable {m : S → I → ℝ} {M r g n : ℝ} {k : I}
namespace Scheme
variable {L R : Scheme I S}
variable {H : Finset S} {d : I → S → ℝ} {e : S → ℝ}

variable [∀ s i, Nonempty (A s i)] {v : S → ℝ}

/-- Every player whose floor binds is already recorded. -/
def Covered (L : Scheme I S) (m : S → I → ℝ) (η : ℝ) (α : I → ℝ) (C : Finset S) :=
  ∀ i, i ∉ L.book.members → ∀ t ∈ C, m t i < α i + η

/-- Restriction to a smaller collection of states. -/
structure Reduced (L R : Scheme I S) (G : Game A) (m : S → I → ℝ) (η : ℝ)
    (α : I → ℝ) (H C : Finset S) (g : ℝ) (v : S → ℝ) : Prop
    extends R.Link G m η α H C g where
  ne : C.Nonempty
  root : R.book.root = L.book.root
  seed : R.book.seed = L.book.seed
  row : R.row = L.row
  sameHigh : R.high = L.high
  sameRay : R.ray = L.ray
  extend : L.book.members ⊆ R.book.members
  active : ∀ i ∈ R.book.members, R.low i = delta m η α i
  idle : ∀ i, i ∉ R.book.members → R.low i = R.high i
  carries : ∀ s ∈ C, R.Carries G C s (v s)

theorem Ready.reduction (h : L.Ready G D.m η α H g) (hne : H.Nonempty)
    (on' : ∀ i ∈ L.book.members, L.low i = delta D.m η α i)
    (off : ∀ i, i ∉ L.book.members → L.low i = L.high i)
    (car : ∀ s ∈ H, L.Carries G H s (v s)) :
    Reduced L L G D.m η α H H g v :=
  ⟨h.refl,hne,rfl,rfl,rfl,rfl,rfl,Subset.refl _,on',off,car⟩

namespace Reduced
variable (h : Reduced L R G D.m η α H C g v)
include h

theorem neutral {κ : ℝ} (bot : FiniteGraph.BottomIn (G.Edge D.m α κ C) C B)
    (lt : η < κ) : Reduced L R G D.m η α H B g v :=
  ⟨h.toLink.neutral bot lt,bot.1,h.root,h.seed,h.row,h.sameHigh,h.sameRay,h.extend,h.active,h.idle,
    fun s hs => neutral_carries h.toCorrect bot lt hs (h.carries s (bot.2.1 hs))⟩

theorem step (hB : B.Nonempty) (cut : R.Cut G D.m η α C B g k)
    (bound : ∀ t ∈ H, D.m t k ≤ α k + η) :
    Reduced L (R.add C k (delta D.m η α k)) G D.m η α H B g v := by
  refine ⟨h.toLink.add cut bound,hB,h.root,h.seed,h.row,h.sameHigh,h.sameRay,
    h.extend.trans (subset_insert _ _),?_,?_,fun s hs =>
      cut.transfer hs (h.carries s (cut.sub hs))⟩
  · intro i hi
    by_cases he : i = k
    · subst i
      exact Function.update_self _ _ _
    exact (Function.update_of_ne he _ _).trans (h.active i ((mem_insert.mp hi).resolve_left he))
  intro i hi
  have hne : i ≠ k := fun he => hi (mem_insert.mpr (.inl he))
  have hni : i ∉ R.book.members := fun h' => hi (mem_insert_of_mem h')
  exact (Function.update_of_ne hne _ _).trans (h.idle i hni)

omit h in
theorem complete {R : Scheme I S} {C : Finset S} (h : Reduced L R G D.m η α H C g v)
    (bound : ∀ t ∈ H, ∀ i, D.m t i ≤ α i + η) :
    ∃ B R', Reduced L R' G D.m η α H B g v ∧ R'.Covered D.m η α B := by
  by_cases hc : R.Covered D.m η α C
  · exact ⟨C,R,h,hc⟩
  unfold Covered at hc
  push Not at hc
  obtain ⟨i,hi,t,ht,hmax⟩ := hc
  let B := C.filter fun s => D.m s i = α i + η
  have ne : B.Nonempty := ⟨t,mem_filter.mpr ⟨ht,(bound _ (h.subset ht) i).antisymm hmax⟩⟩
  have cut : R.Cut G D.m η α C B g i := {
    toReady := h.toReady
    free := hi
    scope := fun t => (h.toCorrect.ray i t).2
    sub := filter_subset _ _
    keep := fun t ht => ⟨fun hm => (mem_filter.mp hm).2,fun he => mem_filter.mpr ⟨ht,he⟩⟩
  }
  exact complete (h.step ne cut (fun t ht => bound t ht i)) bound
termination_by Fintype.card I - R.book.members.card
decreasing_by
  change Fintype.card I - (insert i R.book.members).card < _
  have lt := card_lt_card (ssubset_insert hi)
  have size := card_le_univ (insert i R.book.members)
  omega

theorem bottom (he : 0 < η) (hc : R.Covered D.m η α C) :
    ∃ B ⊆ C, Reduced L R G D.m η α H B g v ∧
      R.Covered D.m η α B ∧ G.StrongComm D.m α η B := by
  rcases strongComm_or_cut (G := G) (m := D.m) (α := α) he h.ne with
    ok | ⟨κ,hκ,_,B,sub,bot,ok⟩
  · exact ⟨C,Subset.refl _,h,hc,ok⟩
  exact ⟨B,sub.1,h.neutral bot hκ,fun i hi t ht => hc _ hi _ (sub.1 ht),ok⟩

end Reduced
end Scheme
end

end MathEconLib.GameTheory.Stochastic.Game.Nested
end
