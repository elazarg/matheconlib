/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.BlockExit
public import MathEconLib.ForMathlib.Analysis.Interpolation
public import MathEconLib.GameTheory.Stochastic.Top.Tests

/-!
# Accounts, conditional distributions and score perturbations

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

/-! The estimates below are stated for unconditioned transitions.
This permits comparisons with a larger class even when it is never left. -/
section
/-- Probability of leaving the set after a specified pure response. -/
def chance (G : Game A) (C : Finset S) (x : Mix A s) (i : I) (d : A s i) : ℝ :=
  (G.response x i d).mean (outside C)

theorem chance_eq (i : I) (d : A s i) :
    chance G C x i d = (play i x d).mean (Esc G C s) :=
  response_mean G x i d (outside C)

theorem chance_cont (i : I) (d : A s i) :
    Continuous (fun x : Mix A s => chance G C x i d) := by
  simp only [chance_eq]
  exact continuous_play_mean _ _ _

theorem chance_zero (hx : G.Stays C x) (i : I) (d : A s i) (hd : 0 < (x i).mass d) :
    chance G C x i d = 0 := by
  apply hazard_zero
  intro t ht
  by_contra hn
  have he := hx.zero_entry i d hd t
  simp only [kernel, hn, ↓reduceIte] at he
  exact ht.ne' he

theorem compact_admits (m : S → I → ℝ) (s : S) :
    IsCompact {x : Mix A s | G.Admits m w η C x} := by
  apply IsClosed.isCompact
  have hc : Continuous (fun x : Mix A s => hazard G C x) := by
    simp only [hazard, transition_mean]
    exact continuous_joint_mean _
  have eq : {x : Mix A s | G.Admits m w η C x} =
      {x | hazard G C x = 0} ∩ ⋂ i, ⋂ d, {x | G.ordinary s m x i d ≤ w i + η} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred, Admits]
    exact and_congr ⟨hazard_zero, fun h => hazard_closed h.le⟩ Iff.rfl
  rw [eq]
  exact (isClosed_eq hc continuous_const).inter (isClosed_iInter fun i =>
    isClosed_iInter fun d => isClosed_le (continuous_play_mean _ _ _) continuous_const)

theorem zero_off {f : S → ℝ} (hf : ∀ t ∈ C, f t = 0) (hx : G.Stays C x) :
    (transition G x).mean f = 0 :=
  (Law.congr_support _ (g := fun _ => 0) (fun t ht => hf t (hx t ht))).trans (Law.const _ 0)

theorem force_scale (h : ∀ K, K ⊂ J → G.Stays C (force x a K)) (n : ℕ)
    (f : S → ℝ) (hf : ∀ t ∈ C, f t = 0) :
    (transition G (tremble x a J n)).mean f =
      (1 / (n+1 : ℝ)) ^ J.card * (transition G (force x a J)).mean f := by
  rw [transition_mean, transition_mean]
  refine tremble_factor _ _ _ _ _ fun K hk => ?_
  rw [← transition_mean]
  exact zero_off hf (h K hk)

theorem hazard_scale (h : ∀ K, K ⊂ J → G.Stays C (force x a K)) (n : ℕ) :
    hazard G C (tremble x a J n) =
      (1 / (n+1 : ℝ)) ^ J.card * hazard G C (force x a J) :=
  force_scale h n (outside C) (fun _ ht => ite_eq_left ht)

theorem larger (h : ∀ K, K ⊂ J → G.Stays C (force x a K)) (hj : J.Nonempty)
    (hp : 0 < hazard G C (force x a J)) :
    ∃ π, G.MinimalExit C x a J (hazard G C (force x a J)) π := by
  obtain ⟨π,hπ⟩ := conditioned _ hp
  exact ⟨π,hj,hp,hπ,h⟩

theorem hazard_eq (h : G.Exit C x q ρ) : hazard G C x = q := by
  have e := h.mean (fun _ => 1)
  rw [Law.const, mul_one] at e
  exact (transition_mean x (outside C)).trans e

open Classical in
theorem expect (h : G.Exit C x q ρ) (f : S → ℝ) :
    (transition G x).mean (fun t => if t ∈ C then 0 else f t) = q * ρ.mean f :=
  (transition_mean _ _).trans (h.mean f)

theorem expect_zero (h : G.Exit C x q ρ) {f : S → ℝ} (hf : ∀ t ∈ C, f t = 0) :
    (transition G x).mean f = q * ρ.mean f := by
  classical
  rw [← expect h f]
  exact Law.congr_support _ (fun t _ => by split <;> [exact hf _ ‹_›; rfl])

theorem extend_stay (h : G.MinimalExit C x a J q ρ) (hc : C ⊆ B) :
    ∀ K, K ⊂ J → G.Stays B (force x a K) := fun K hk => (h.stay K hk).mono hc

theorem chance_forced (i : I) :
    chance G C x i (a i) = hazard G C (force x a {i}) := by rw [force_one]; rfl

theorem chance_le (h : G.MinimalExit C x a J q ρ) (hc : C ⊆ B) (i : I)
    (hi : i ∈ J) : chance G B x i (a i) ≤ hazard G B (force x a J) := by
  rw [chance_forced]
  by_cases he : J = {i}
  · rw [he]
  have sub := singleton_subset_iff.mpr hi
  rw [hazard_zero (extend_stay h hc {i} ⟨sub, fun hv => he (Subset.antisymm hv sub)⟩)]
  exact hazard_nonneg _
end

/-! A contraction to a bottom class preserves a definite fraction
of the escape probability under every minimal change of actions. -/
section
variable {m : S → I → ℝ} {κ : ℝ}

theorem stay_rectangle (hB : FiniteGraph.BottomIn (G.Edge m w κ C) C B) (hη : η < κ)
    (hs : s ∈ B) (hx : G.Admits m w η C x) :
    ExitRatio.Rectangle (Esc G B s) (Esc G C s) (raw x) := by
  intro z hz
  obtain ⟨t,ht,hn⟩ := (esc_pos _ _).mp hz
  by_contra! h
  have stay (n : ℕ) : G.Stays C (tremble x z univ n) := by
    apply hazard_closed
    rw [hazard,transition_mean]
    refine (Law.mono_support _ (g := fun _ => 0) ?_).trans (Law.const _ 0).le
    intro d hd
    by_contra! hp
    obtain ⟨i,hi,hl⟩ := h d hp
    exact (tremble_support _ _ _ _ i _ (action_of_pos hd i)).elim
      (fun p => p.not_ge hl) (fun u => hi u.2)
  have lim : ∀ᶠ n in atTop, ∀ i d, G.ordinary s m (tremble x z univ n) i d ≤ w i + κ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun d => ?_
    have hlim := ((continuous_play_mean i
      (fun a : Joint A s => (G.move s a).mean (fun v => m v i)) d).tendsto x).comp
      (tremble_limit x z univ)
    exact hlim.eventually (ge_mem_nhds ((hx.2 i d).trans_lt (by linarith)))
  obtain ⟨n,hbound⟩ := lim.exists
  have hp : 0 < (joint (tremble x z univ n)).mass z := by
    rw [joint_mass]
    refine prod_pos fun i _ => ?_
    simpa only [tremble,mem_univ,↓reduceIte] using blend_pos (x i) (z i) n
  exact hn (hB.2.2.1 s hs t ⟨hB.2.1 hs,_,⟨stay n,hbound⟩,reachable hp ht⟩)

/-- The class in the admissibility condition is the parent. Thus the
bound also applies at a simultaneous birth, including unprocessed states. -/
theorem bottom_ratio (hB : FiniteGraph.BottomIn (G.Edge m w κ C) C B) (hη : η < κ) :
    ∃ k : ℝ, 0 < k ∧ ∀ s ∈ B, ∀ x : Mix A s, G.Admits m w η C x →
      ∀ a J, (∀ K, K ⊂ J → G.Stays B (force x a K)) →
      hazard G B (force x a J) ≤ k * hazard G C (force x a J) := by
  have per (s : S) : ∃ k : ℝ, 0 ≤ k ∧
      (s ∈ B → ∀ x : Mix A s, G.Admits m w η C x →
        ∀ᶠ y in 𝓝 x, hazard G B y ≤ k * hazard G C y) := by
    by_cases hs : s ∈ B
    · have h := (compact_admits (G := G) (w := w) (η := η) (C := C) m s).image raw_cont
      obtain ⟨k,hk,h'⟩ := ExitRatio.uniform_ratio (f := Esc G B s) (g := Esc G C s)
        h (esc_nonneg s) (by
          rintro _ ⟨x,hx,rfl⟩
          exact stay_rectangle hB hη hs hx)
      refine ⟨k,hk,?_⟩
      intro _ x hx
      filter_upwards [(raw_cont.tendsto x).eventually (h' (raw x) ⟨x,hx,rfl⟩)] with y hy
      rw [hazard_prob,hazard_prob]
      exact hy (raw_box y)
    exact ⟨0,le_rfl,fun h => (hs h).elim⟩
  choose k hk ok using per
  have sk := sum_nonneg (s := univ) (fun s _ => hk s)
  refine ⟨(∑ s, k s) + 1,by positivity,?_⟩
  intro s hs x hx a J stay
  obtain ⟨n,hn⟩ := ((tremble_limit x a J).eventually (ok s hs x hx)).exists
  have st : ∀ K, K ⊂ J → G.Stays C (force x a K) :=
    fun K hK => (stay K hK).mono hB.2.1
  rw [hazard_scale stay n, hazard_scale st n] at hn
  exact (ExitRatio.cancel_rare (by positivity) hn).trans
    (mul_le_mul_of_nonneg_right
    ((single_le_sum (f := k) (fun t _ => hk t) (mem_univ s)).trans
      (le_add_of_nonneg_right zero_le_one)) (hazard_nonneg _))
end

/-!
A rare unilateral departure can be tested by mixing its distinguished
action into the original product. At a limit of zero conditional hazard
the only minimal groups passing this test have at least two members.
-/
section
open RareGroups

omit [Fintype I] [DecidableEq I] [∀ s i, Fintype (A s i)] in
theorem inactive (f : S → ℝ) (hf : ∀ t ∈ C, f t = 0)
    (a : Joint A s) (h : Esc G C s a = 0) : (G.move s a).mean f = 0 := by
  refine (Law.congr_support _ (g := fun _ => 0) ?_).trans (Law.const _ 0)
  intro t ht
  exact hf t (by_contra fun hn => h.not_gt ((esc_pos _ _).mpr ⟨t,ht,hn⟩))

/-- Product distribution model for isolating departures. -/
def detector (G : Game A) (C : Finset S) (s : S) (f : S → ℝ) (hf : ∀ t ∈ C, f t = 0) :
    Isolation.Model (A s) (Mix A s) where
  x := raw
  g := Esc G C s
  F _ a := (G.move s a).mean f
  gap x v := chance G C x v.1 v.2
  box := raw_box
  pos := esc_nonneg _
  inactive _ := inactive f hf
  cx i d := (continuous_mass d).comp (continuous_apply i)
  cf _ := continuous_const
  cg _ := chance_cont _ _

/-- Loss constraint on a joint departure. -/
def JointLoss (G : Game A) (C : Finset S) (s : S) (f : S → ℝ) (x : Mix A s) :=
  ∀ a J q π, G.MinimalExit C x a J q π → (∀ i, J ≠ {i}) → π.mean f < 0

theorem detect (hx : G.Stays C x) (f : S → ℝ) (hf : ∀ t ∈ C, f t = 0)
    (h : JointLoss G C s f x) : (detector G C s f hf).Tested x := by
  classical
  intro L hL hm hg
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hL
  obtain ⟨r,π,ex⟩ := minimal_coalition (hazard_zero hx) (mem_filter.mp hz).2 hm
  have large (i : I) (he : team x z = {i}) : False := by
    have hi : i ∈ team x z := he.symm ▸ mem_singleton_self i
    have low : chance G C x i (z i) ≤ 0 :=
      hg ⟨i,z i⟩ ((mem_changed _ _ i _).mpr ⟨hi,rfl⟩)
    rw [chance_forced, ← he, hazard_eq ex.exit] at low
    exact ex.positive.not_ge low
  change coeff (raw x) (Esc G C s) (raw x) (fun a => (G.move s a).mean f)
    (changes (raw x) z) < 0
  rw [minimal_coeff hm _ (inactive f hf), ← transition_mean, expect_zero ex.exit hf]
  exact mul_neg_of_pos_of_neg ex.positive (h _ _ _ _ ex large)

theorem low_probe (f : S → ℝ) (hf : ∀ t ∈ C, f t = 0)
    (h : (detector G C s f hf).Local x b) (hb : 0 < b)
    (hx : G.Stays C x) (stay : ∀ K, K ⊂ J → G.Stays C (force x a K))
    (small : ∀ i ∈ J, chance G C x i (a i) < b) :
    (transition G (force x a J)).mean f ≤ -b * hazard G C (force x a J) := by
  have tl := tremble_limit x a J
  have near : ∀ᶠ n in atTop, (detector G C s f hf).Near (tremble x a J n) b := by
    refine eventually_all.mpr ?_
    rintro ⟨i,d⟩
    by_cases ha : 0 < (x i).mass d ∨ (i ∈ J ∧ d = a i)
    · have hlt : chance G C x i d < b := by
        rcases ha with hp | ⟨hi,rfl⟩
        · rwa [chance_zero hx _ _ hp]
        exact small i hi
      have lim := ((chance_cont (G := G) (C := C) i d).tendsto x).comp tl
      exact (lim.eventually (ge_mem_nhds hlt)).mono fun _ hn _ => hn
    exact Eventually.of_forall fun n hn =>
      (ha (tremble_support x a J n i d
        (((tremble x a J n i).pos d).lt_of_ne (Ne.symm hn)))).elim
  obtain ⟨n,ln,nn⟩ := ((tl.eventually h).and near).exists
  have le : (transition G (tremble x a J n)).mean f ≤
      -b * hazard G C (tremble x a J n) := by
    rw [transition_mean, hazard_prob]
    exact ln nn
  rw [force_scale stay n f hf, hazard_scale stay n, mul_left_comm (-b)] at le
  exact le_of_mul_le_mul_left le (by positivity)

theorem uniform_probe (m : S → I → ℝ) (w : I → ℝ) (η : ℝ)
    (f : S → ℝ) (hf : ∀ t ∈ C, f t = 0)
    (test : ∀ s ∈ C, ∀ x : Mix A s, G.Admits m w η C x → JointLoss G C s f x) :
    ∃ b : ℝ, 0 < b ∧ ∀ s ∈ C, ∀ x : Mix A s, G.Admits m w η C x →
      ∀ a J, (∀ K, K ⊂ J → G.Stays C (force x a K)) →
      (∀ i ∈ J, chance G C x i (a i) < b) →
      (transition G (force x a J)).mean f ≤ -b * hazard G C (force x a J) := by
  have per (s : S) : ∃ b : ℝ, 0 < b ∧
      (s ∈ C → ∀ x : Mix A s, G.Admits m w η C x → (detector G C s f hf).Local x b) := by
    by_cases hs : s ∈ C
    · obtain ⟨b,hb,h⟩ := (detector G C s f hf).neighborhood (compact_admits m s)
        (fun x hx => detect hx.1 f hf (test _ hs x hx))
      exact ⟨b,hb,fun _ => h⟩
    exact ⟨1,one_pos,fun h => (hs h).elim⟩
  choose d pd locald using per
  have h : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b ∧ ∀ s, b ≤ d s :=
    (show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from self_mem_nhdsWithin).and (eventually_all.mpr fun s =>
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (pd s)))
  obtain ⟨b,hb,lb⟩ := h.exists
  exact ⟨b,hb,fun s hs x hx a J =>
    low_probe f hf ((detector G C s f hf).shrink (lb s) (locald s hs x hx)) hb hx.1⟩
end

/-!
Bookkeeping for successively smaller classes. Each new face receives
a factor of r² relative to the preceding estimate. No rate of convergence
for the probabilities of individual exits is required.
-/
section
variable {m : S → I → ℝ} {κ r : ℝ}

/-- The two upper bounds on a recipient's contribution. On the first
class the two functions coincide. -/
structure Entry (S : Type) where
  /-- States covered by this entry. -/
  scope : Finset S
  /-- Upper continuation scores. -/
  high : S → ℝ
  /-- Lower continuation scores. -/
  low : S → ℝ
  /-- Order of the entry in the nested construction. -/
  rank : ℕ

/-- The scores permitted by an entry for a given response law. -/
def Entry.Allows (E : Entry S) (p : Law S) (r v : ℝ) :=
  v ≤ p.mean E.high ∧ (p.mean (outside E.scope) ≤ r/2 → v ≤ p.mean E.low)

/-- Nested records of binding constraints for the players. -/
structure Account (I S : Type) where
  /-- Original set of states. -/
  root : Finset S
  /-- Players with recorded constraints. -/
  members : Finset I
  /-- Initial weight of each player. -/
  seed : I → ℝ
  /-- Constraint entry for each player. -/
  record : I → Entry S
  /-- Current depth of the nested records. -/
  depth : ℕ

namespace Account
variable (T : Account I S)

/-- Positive correction of order determined by the rank. -/
def extra (r : ℝ) (i : I) := (r^2) ^ (T.record i).rank.succ

/-- Seed plus the rank-dependent correction. -/
def weight (r : ℝ) (i : I) := T.seed i + T.extra r i

/-- Sum of contributions using the corrected weights. -/
def total (r : ℝ) (f : I → ℝ) := ∑ i ∈ T.members, T.weight r i * f i

/-- Compatibility of the proposed scores with all recorded entries. -/
def Allows (p : Law S) (r : ℝ) (f : I → ℝ) :=
  ∀ i ∈ T.members, (T.record i).Allows p r (f i)

/-- Lower score tests at the specified scale. -/
def Low (G : Game A) (m : S → I → ℝ) (η : ℝ) (α : I → ℝ) (C : Finset S)
    (r b : ℝ) : Prop :=
  ∀ s ∈ C, ∀ x : Mix A s, G.Admits m α η C x →
    ∀ a J, (∀ K, K ⊂ J → G.Stays C (force x a K)) →
    (∀ i ∈ J, chance G T.root x i (a i) ≤ 2 * r) →
    ∀ f, T.Allows (transition G (force x a J)) r f →
    T.total r f ≤ -(b * (r^2)^T.depth) * hazard G C (force x a J)

/-- Consistency of the account with the current constraints. -/
def Valid (G : Game A) (m : S → I → ℝ) (η : ℝ) (α : I → ℝ) (C : Finset S) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), T.Low G m η α C r b

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem extra_pos (hr : 0 < r) (i : I) : 0 < T.extra r i := by
  unfold extra
  positivity

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem extra_bound (hr : 0 < r) (hr' : r ≤ 1) (i : I) : T.extra r i ≤ r^2 := by
  rw [extra,pow_succ]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (sq_nonneg _)
    (pow_le_one₀ hr.le hr'))

variable {T}
theorem Valid.weaken (h : T.Valid G m η w C) (le : α ≤ w) :
    T.Valid G m η α C := by
  obtain ⟨b,hb,low⟩ := h
  refine ⟨b,hb,low.mono fun r hr s hs x hx => hr s hs x ⟨hx.1,fun i d => ?_⟩⟩
  exact (hx.2 i d).trans (add_le_add_left (le i) _)

theorem Valid.neutral (h : T.Valid G m η w C)
    (hB : FiniteGraph.BottomIn (G.Edge m w κ C) C B) (hη : η < κ) :
    T.Valid G m η w B := by
  obtain ⟨k,hk,hk'⟩ := bottom_ratio hB hη
  obtain ⟨b,hb,low⟩ := h
  refine ⟨b/k, div_pos hb hk, ?_⟩
  filter_upwards [low] with r hr
  intro s hs x hx z J stay small f hf
  have ha : G.Admits m w η C x := ⟨hx.1.mono hB.2.1,hx.2⟩
  refine (hr s (hB.2.1 hs) x ha z J (fun K hK => (stay K hK).mono hB.2.1)
    small f hf).trans ?_
  have step := mul_le_mul_of_nonneg_left (hk' s hs x ha z J stay)
    (show 0 ≤ b/k * (r^2)^T.depth by positivity)
  rw [← mul_assoc, mul_right_comm (b/k) _ k, div_mul_cancel₀ _ hk.ne'] at step
  simpa only [neg_mul, neg_le_neg_iff] using step

/-- Account at the beginning of the construction. -/
def initial (C : Finset S) (L : Finset I) (μ : I → ℝ) (d : I → S → ℝ) :
    Account I S where
  root := C
  members := L
  seed := μ
  record i := ⟨C,d i,d i,0⟩
  depth := 0

/-- Add a player and the corresponding constraint to the account. -/
def extend (T : Account I S) (k : I) (U : Finset S) (d l : S → ℝ) : Account I S :=
  { T with
    members := insert k T.members
    record := Function.update T.record k ⟨U,d,l,T.depth⟩
    depth := T.depth.succ }

variable (T) {k : I} {U : Finset S} {d l : S → ℝ}

omit [Fintype I] [Fintype S] in
theorem extend_total (hk : k ∉ T.members) (hμ : T.seed k = 0)
    (r : ℝ) (f : I → ℝ) :
    (T.extend k U d l).total r f =
    (r^2)^T.depth.succ * f k + T.total r f := by
  simp only [total,extend,weight,extra,sum_insert hk,Function.update_self,hμ,zero_add]
  refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
  rw [Function.update_of_ne (show i ≠ k from fun e => hk (e ▸ hi))]

omit [Fintype I] in
theorem extend_allows (hk : k ∉ T.members) {p : Law S} {f : I → ℝ}
    (h : (T.extend k U d l).Allows p r f) :
    T.Allows p r f ∧ (Entry.mk U d l T.depth).Allows p r (f k) := by
  constructor
  · intro i hi
    have e := h i (mem_insert_of_mem hi)
    simpa only [extend, Function.update_of_ne (show i ≠ k from fun e => hk (e ▸ hi))] using e
  simpa only [extend,Function.update_self] using h k (mem_insert_self _ _)

end Account
end

/-! Initializing the successive estimates. The directional inequality
is needed here only for genuine joint departures. -/
section
variable {m : S → I → ℝ} {M r : ℝ} {T : Account I S}
    {L : Finset I} {d : I → S → ℝ} {μ f : I → ℝ}

namespace Account
omit [DecidableEq I] [Fintype I] [Fintype S] in
theorem extra_total (T : Account I S) (hr : 0 < r) (hr' : r ≤ 1) (hM : 0 ≤ M)
    (hf : ∀ i ∈ T.members, f i ≤ M) :
    ∑ i ∈ T.members, T.extra r i * f i ≤ T.members.card * r^2 * M := by
  rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i hi => (mul_le_mul_of_nonneg_left (hf i hi) (T.extra_pos hr i).le).trans
    (mul_le_mul_of_nonneg_right (T.extra_bound hr hr' i) hM)

theorem start (hμ : ∀ i, 0 ≤ μ i) (hd : ∀ i ∈ L, ∀ t ∈ C, d i t = 0)
    (hM : 0 ≤ M) (ub : ∀ i ∈ L, ∀ t, d i t ≤ M)
    (test : ∀ s ∈ C, ∀ x : Mix A s, G.Admits m w η C x →
      JointLoss G C s (fun t => ∑ i ∈ L, μ i * d i t) x) :
    (initial C L μ d).Valid G m η w C := by
  let T := initial C L μ d
  have hz (t : S) (ht : t ∈ C) : ∑ i ∈ L, μ i * d i t = 0 :=
    sum_eq_zero fun i hi => by rw [hd i hi t ht,mul_zero]
  obtain ⟨b,hb,h⟩ := uniform_probe m w η _ hz test
  have hc : Continuous (fun r : ℝ => (L.card:ℝ)*r^2*M) := by fun_prop
  have lim : Tendsto (fun r : ℝ => (L.card:ℝ)*r^2*M) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine ⟨b/2, half_pos hb, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hb)),
      lim.eventually (ge_mem_nhds (half_pos hb))]
    with r hr hr' hsmall hlim
  change r < b/2 at hsmall
  change (L.card:ℝ)*r^2*M ≤ b/2 at hlim
  intro s hs x hx a J stay small f hf
  let p := transition G (force x a J)
  let q := hazard G C (force x a J)
  have hq : 0 ≤ q := hazard_nonneg _
  have bound (i : I) (hi : i ∈ L) : f i ≤ M*q := by
    have hu : f i ≤ p.mean (d i) := (hf i hi).1
    have e (t : S) : d i t ≤ M * outside C t := by
      by_cases ht : t ∈ C
      · simp [hd i hi _ ht,outside,ht]
      simpa only [outside,ht,↓reduceIte,mul_one] using ub i hi t
    exact hu.trans ((p.mono e).trans_eq (p.smul _ _))
  have small' (i : I) (hi : i ∈ J) : chance G C x i (a i) < b :=
    lt_of_le_of_lt (small i hi) (by linarith only [hsmall])
  have step := h s hs x hx a J stay small'
  rw [mean_linear] at step
  have first : ∑ i ∈ L, μ i * f i ≤ -b*q :=
    (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (show f i ≤ p.mean (d i) from (hf i hi).1) (hμ i)).trans step
  have add := T.extra_total hr hr' (mul_nonneg hM hq) bound
  change ∑ i ∈ L, T.extra r i * f i ≤ L.card * r^2 * (M*q) at add
  change ∑ i ∈ L, (μ i + T.extra r i) * f i ≤ -(b/2 * (r^2)^0) * q
  simp only [add_mul,sum_add_distrib,pow_zero,mul_one]
  linarith only [first,add,mul_le_mul_of_nonneg_right hlim hq]

end Account
end

/-! Tilted product opponents. A test uses one continuous cutoff for
switching the score and a second one for changing the marginals. -/
section
/-- Parameters for the perturbed auxiliary game. -/
structure Device (I S : Type) where
  /-- Size of the perturbation. -/
  r : ℝ
  pos : 0 < r
  /-- Lower continuation scores for each player. -/
  low : I → S → ℝ
  /-- Upper continuation scores for each player. -/
  high : I → S → ℝ
  /-- State weights measuring the risk of departure. -/
  ray : I → S → ℝ
  /-- Relative weights in pairwise adjustments. -/
  ratio : I → I → ℝ
  positive : ∀ i j, 0 < ratio i j
  diag : ∀ i, ratio i i = 1
  /-- Weights for aggregating scores. -/
  w : I → ℝ

namespace Device
variable (T : Device I S) (G : Game A)

/-- Expected departure weight under a pure response. -/
def risk (x : Mix A s) (k : I) (d : A s k) := (G.response x k d).mean (T.ray k)

/-- Change in the continuation score for a given successor. -/
def inc (x : Mix A s) (i : I) (d : A s i) (t : S) :=
  interp (ramp (T.r/2) (T.risk G x i d)) (T.low i t) (T.high i t)

/-- Evaluator i perceives each action d of player k with this multiplier. -/
def factor (x : Mix A s) (i k : I) (d : A s k) :=
  interp (ramp T.r (T.risk G x k d)) 1 (T.ratio i k)

theorem factor_pos (x : Mix A s) (i k : I) (d : A s k) : 0 < T.factor G x i k d :=
  lt_of_lt_of_le (lt_min zero_lt_one (T.positive i k))
    (le_interp (ramp_mem _ _) (min_le_left _ _) (min_le_right _ _))

theorem self_factor (x : Mix A s) (i : I) (d : A s i) : T.factor G x i i d = 1 := by
  rw [factor,T.diag,interp_self]

theorem normal_pos (x : Mix A s) (i k : I) : 0 < (x k).mean (T.factor G x i k) := by
  obtain ⟨d,hd⟩ := (x k).some_mass
  exact (mul_pos hd (T.factor_pos G x i k d)).trans_le
    (single_le_sum (f := fun z => (x k).mass z * T.factor G x i k z)
      (fun z _ => mul_nonneg ((x k).pos z) (T.factor_pos G x i k z).le) (mem_univ d))

/-- Density used to modify opponents' choices. -/
def density (x : Mix A s) (i k : I) (d : A s k) :=
  T.factor G x i k d / (x k).mean (T.factor G x i k)

/-- Modified mixed actions for evaluating a response. -/
def tilt (x : Mix A s) (i : I) : Mix A s := fun k => {
  val d := (x k).mass d * T.density G x i k d
  property := ⟨fun d => mul_nonneg ((x k).pos d)
    (div_pos (T.factor_pos G x i k d) (T.normal_pos G x i k)).le, by
    simp only [density, ← mul_div_assoc, ← sum_div]
    exact div_self (T.normal_pos G x i k).ne'⟩ }

theorem tilt_eq (x : Mix A s) (i k : I) (d : A s k) :
    (T.tilt G x i k).mass d * (x k).mean (T.factor G x i k) =
      (x k).mass d * T.factor G x i k d := by
  simp only [tilt,Law.mass,density,mul_assoc,div_mul_cancel₀ _ (T.normal_pos G x i k).ne']

theorem own (x : Mix A s) (i : I) : T.tilt G x i i = x i := by
  apply mass_injective
  funext d
  have h := T.tilt_eq G x i i d
  simp only [funext (T.self_factor G x i), Law.const, mul_one] at h
  exact h

/-- Pure response scores of the perturbed game. -/
def score (s : S) : Score A s := fun x i d =>
  (G.response (T.tilt G x i) i d).mean (T.inc G x i d)

/-- Joint action contribution to the aggregate score. -/
def F (s : S) (x : Mix A s) (a : Joint A s) :=
  ∑ i, T.w i * ((∏ k, T.density G x i k (a k)) * (G.move s a).mean (T.inc G x i (a i)))

theorem tilted_expect (x : Mix A s) (i : I) (f : Joint A s → ℝ) :
    (joint x).mean (fun a => (∏ k, T.density G x i k (a k)) * f a) =
      (joint (T.tilt G x i)).mean f := by
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_assoc]
  rw [joint_mass, joint_mass]
  simp only [tilt, Law.mass, prod_mul_distrib]

theorem score_expect (x : Mix A s) (i : I) :
    (joint (T.tilt G x i)).mean (fun a => (G.move s a).mean (T.inc G x i (a i))) =
      (x i).mean (T.score G s x i) := by
  rw [disintegrate i,T.own]
  apply Law.congr_support
  intro d _
  rw [score,response_mean]
  refine Law.congr_support _ fun a ha => ?_
  rw [(supported_play ha).1]

theorem identity (s : S) (x : Mix A s) :
    (joint x).mean (T.F G s x) = ∑ i, T.w i * (x i).mean (T.score G s x i) := by
  let f (i : I) (a : Joint A s) :=
    (∏ k, T.density G x i k (a k)) * (G.move s a).mean (T.inc G x i (a i))
  have eq : (joint x).mean (T.F G s x) = ∑ i, T.w i * (joint x).mean (f i) :=
    mean_linear (joint x) univ T.w f
  rw [eq]
  refine sum_congr rfl fun i _ => congrArg (T.w i * ·) ?_
  exact (T.tilted_expect G x i _).trans (T.score_expect G x i)

end Device
end

/-! Continuity in the labels, weights, exit indicators and positive
cutoff, including at the endpoints of both interpolation intervals. -/
section
variable {P : Type} [TopologicalSpace P]

theorem cont_response (G : Game A) {X : P → Mix A s}
    (hx : Continuous X) (i : I) (d : A s i) :
    Continuous (fun v => G.response (X v) i d) := by
  refine continuous_induced_rng.mpr (continuous_pi fun t => ?_)
  exact (continuous_play_mean i (fun a => (G.move s a).mass t) d).comp hx

namespace Device

/-- Continuous variation of the device parameters. -/
structure Varies (T : P → Device I S) : Prop where
  cut : Continuous fun v => (T v).r
  low : ∀ i t, Continuous fun v => (T v).low i t
  high : ∀ i t, Continuous fun v => (T v).high i t
  ray : ∀ i t, Continuous fun v => (T v).ray i t
  ratio : ∀ i k, Continuous fun v => (T v).ratio i k
  w : ∀ i, Continuous fun v => (T v).w i

variable {T : P → Device I S} (h : Varies T)
    {Y : Type} [TopologicalSpace Y] {X : P → Mix A s}

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem varies_const (T : Device I S) : Varies (fun _ : P => T) :=
  ⟨continuous_const,fun _ _ => continuous_const,fun _ _ => continuous_const,
    fun _ _ => continuous_const,fun _ _ => continuous_const,fun _ => continuous_const⟩

namespace Varies
include h

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem comp {f : Y → P} (hf : Continuous f) : Varies (fun v => T (f v)) :=
  ⟨h.cut.comp hf,fun i t => (h.low i t).comp hf,fun i t => (h.high i t).comp hf,
    fun i t => (h.ray i t).comp hf,fun i k => (h.ratio i k).comp hf,fun i => (h.w i).comp hf⟩

variable (G : Game A) (hx : Continuous X)
include hx

theorem risk (i : I) (d : A s i) :
    Continuous (fun v => (T v).risk G (X v) i d) :=
  cont_mean (cont_response G hx i d) (h.ray i)

theorem inc (i : I) (d : A s i) (t : S) :
    Continuous (fun v => (T v).inc G (X v) i d t) :=
  cont_interp (cont_ramp (h.cut.div_const 2) (h.risk G hx i d) (fun v => half_pos (T v).pos))
    (h.low i t) (h.high i t)

theorem factor (i k : I) (d : A s k) :
    Continuous (fun v => (T v).factor G (X v) i k d) :=
  cont_interp (cont_ramp h.cut (h.risk G hx k d) (fun v => (T v).pos))
    continuous_const (h.ratio i k)

theorem density (i k : I) (d : A s k) :
    Continuous (fun v => (T v).density G (X v) i k d) :=
  (h.factor G hx i k d).div (cont_mean ((continuous_apply k).comp hx) (h.factor G hx i k))
    (fun v => ((T v).normal_pos G (X v) i k).ne')

theorem tilt (i : I) : Continuous (fun v => (T v).tilt G (X v) i) := by
  refine continuous_pi fun k => continuous_induced_rng.mpr (continuous_pi fun d => ?_)
  exact ((continuous_mass d).comp ((continuous_apply k).comp hx)).mul (h.density G hx i k d)

theorem score : Continuous (fun v => (T v).score G s (X v)) :=
  continuous_pi fun i => continuous_pi fun d =>
    cont_mean (cont_response G (h.tilt G hx i) i d) (h.inc G hx i d)

theorem corner (a : Joint A s) : Continuous (fun v => (T v).F G s (X v) a) := by
  refine continuous_finsetSum _ fun i _ => (h.w i).mul (Continuous.mul ?_ ?_)
  · exact continuous_finsetProd _ fun k _ => h.density G hx i k (a k)
  exact cont_mean continuous_const (h.inc G hx i (a i))

end Varies

theorem continuous_score (T : Device I S) (G : Game A) (s : S) :
    Continuous (T.score G s) := (varies_const T).score G continuous_id

end Device
end

/-! At zero hazard only actions outside the support can carry a
nontrivial multiplier. Incentive comparisons reduce to the original
product even for actions that are never played. -/
section
namespace Device
variable {m : S → I → ℝ} {T : Device I S}

/-- Equilibria of the device that stay in the specified set. -/
def Z (T : Device I S) (G : Game A) (C : Finset S) (s : S) :=
  eqSet (T.score G s) ∩ {x | hazard G C x = 0}

/-- Loss condition for departures from the specified set. -/
def Loss (T : Device I S) (G : Game A) (C : Finset S) (s : S) : Prop :=
  ∃ b ξ : ℝ, 0 < b ∧ 0 < ξ ∧ ∀ x ∈ T.Z G C s, ∀ᶠ y in 𝓝 x,
    (∀ i d, 0 < (y i).mass d → ∀ e, T.score G s y i e ≤ T.score G s y i d + ξ) →
      (∑ i, T.w i * (y i).mean (T.score G s y i)) ≤ -b * hazard G C y

/-- Safety and loss estimates required of the auxiliary game. -/
structure Sound (T : Device I S) (m : S → I → ℝ) (η : ℝ) (α : I → ℝ)
    (C : Finset S) : Prop where
  nonneg : ∀ i, 0 ≤ T.w i
  tight : ∀ i, T.w i ≠ 0 → ∀ t ∈ C, m t i = α i + η
  vanish : ∀ i, ∀ t ∈ C, T.low i t = 0 ∧ T.high i t = 0 ∧ T.ray i t = 0
  ray : ∀ i t, T.ray i t ≤ outside C t
  floor : ∀ i t, m t i - (α i + η) ≤ T.low i t ∧ m t i - (α i + η) ≤ T.high i t

namespace Sound
variable (h : T.Sound m η α C)
include h

theorem on_support (hx : G.Stays C x) (k : I) (d : A s k) (hd : 0 < (x k).mass d) :
    T.risk G x k d ≤ 0 :=
  ((G.response x k d).mono (h.ray k)).trans_eq (chance_zero hx _ _ hd)

theorem normal (hx : G.Stays C x) (i k : I) : (x k).mean (T.factor G x i k) = 1 := by
  refine (Law.congr_support _ (g := fun _ => 1) ?_).trans (Law.const _ 1)
  intro d hd
  rw [factor,ramp_zero T.pos ((h.on_support hx k d hd).trans T.pos.le),interp_zero]

theorem untilted (hx : G.Stays C x) (i : I) : T.tilt G x i = x := by
  funext k
  apply mass_injective
  funext d
  have he := T.tilt_eq G x i k d
  rw [h.normal hx,mul_one] at he
  rw [he]
  rcases ((x k).pos d).eq_or_lt with hz | hp
  · rw [← hz,zero_mul]
  rw [factor,ramp_zero T.pos ((h.on_support hx k d hp).trans T.pos.le),interp_zero,mul_one]

theorem dominates (G : Game A) (x : Mix A s) (i : I) (d : A s i) :
    G.ordinary s m (T.tilt G x i) i d - (α i + η) ≤ T.score G s x i d := by
  rw [ordinary, ← response_mean,score]
  have low (t : S) : m t i - (α i + η) ≤ T.inc G x i d t :=
    le_interp (ramp_mem _ _) (h.floor i t).1 (h.floor i t).2
  simpa only [Law.sub,Law.const] using (G.response (T.tilt G x i) i d).mono low

theorem inc_zero (G : Game A) (x : Mix A s) (i : I) (d : A s i) (t : S) (ht : t ∈ C) :
    T.inc G x i d t = 0 := by
  rw [inc,(h.vanish i t ht).1,(h.vanish i t ht).2.1,interp_self]

theorem zero {i : I} {d : A s i} (hx : G.Stays C x)
    (hi : G.Stays C (Function.update x i (pointMass d))) : T.score G s x i d = 0 := by
  rw [score,h.untilted hx]
  exact zero_off (h.inc_zero G x i d) hi

theorem supported_zero (hx : G.Stays C x) (i : I) (d : A s i) (hd : 0 < (x i).mass d) :
    T.score G s x i d = 0 :=
  h.zero hx (hazard_closed (chance_zero hx _ _ hd).le)

theorem nonpos (hx : x ∈ T.Z G C s) (i : I) (d : A s i) : T.score G s x i d ≤ 0 := by
  obtain ⟨e,he⟩ := (x i).some_mass
  exact (hx.1 i e he d).trans_eq (h.supported_zero (hazard_closed hx.2.le) i e he)

theorem safe (hx : x ∈ T.Z G C s) : G.Admits m α η C x := by
  have st : G.Stays C x := hazard_closed hx.2.le
  refine ⟨st,fun i d => ?_⟩
  have hb := (h.dominates G x i d).trans (h.nonpos hx i d)
  rw [h.untilted st] at hb
  exact sub_nonpos.mp hb

theorem indifferent (hx : x ∈ T.Z G C s) {i : I} {d : A s i}
    (best : ∀ e, T.score G s x i e ≤ T.score G s x i d) :
    (G.response x i d).mean (T.inc G x i d) = 0 := by
  have st := (h.safe hx).1
  obtain ⟨e,he⟩ := (x i).some_mass
  have hz := le_antisymm (h.nonpos hx i d) ((h.supported_zero st i e he).symm.le.trans (best e))
  rwa [score,h.untilted st] at hz

theorem off (G : Game A) (x : Mix A s) (a : Joint A s) (ha : Esc G C s a = 0) :
    T.F G s x a = 0 := by
  apply sum_eq_zero
  intro i _
  rw [inactive _ (h.inc_zero G x i (a i)) _ ha,mul_zero,mul_zero]

end Sound
end Device
end

end MathEconLib.GameTheory.Stochastic.Game.Nested
end
