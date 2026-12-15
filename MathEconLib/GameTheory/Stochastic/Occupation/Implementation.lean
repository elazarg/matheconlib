/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Potential

/-!
# Occupation Schedule

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game.Occupation

/-! A deterministic block construction. At the end of each scheduled
block use the vector of expected cumulative errors as the next scalar
objective. This uses only the initial state, so no additional random
draws or observations are required. -/
section
open Finset Filter Discounted Topology

variable {I S D : Type} [Fintype I] [DecidableEq I] [Fintype S] [Fintype D]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {b : I → ℝ} {ρ : ℝ}

theorem compact_admits {w : I → ℝ} {η : ℝ} {C : Finset S} (m : S → I → ℝ) (s : S) :
    IsCompact {x : Mix A s | G.Admits m w η C x} := by
  apply IsClosed.isCompact
  have eq : {x : Mix A s | G.Admits m w η C x} =
      (⋂ t, ⋂ _ : t ∉ C, {x | (transition G x).mass t ≤ 0}) ∩
      ⋂ i, ⋂ d, {x | G.ordinary s m x i d ≤ w i + η} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Admits, Stays]
    exact and_congr ⟨fun h t ht => le_of_not_gt fun hp => ht (h t hp),
      fun h t ht => by_contra fun hn => ht.not_ge (h t hn)⟩ Iff.rfl
  rw [eq]
  exact (isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_le (continuous_joint_mean _) continuous_const).inter (isClosed_iInter fun i =>
      isClosed_iInter fun d => isClosed_le (continuous_play_mean _ _ _) continuous_const)

/-- An occupation samples a list of safe state-profile pairs. The schedules
may use *any* admissible profile, even if the occupation gives it no weight. -/
structure Menu (G : Game A) (m : S → I → ℝ) (b : I → ℝ) (ρ : ℝ)
    (D : Type) [Fintype D] where
  /-- The communicating set of states. -/
  C : Finset S
  /-- State attached to each term of the occupation measure. -/
  site : D → S
  /-- Independent actions prescribed by each term. -/
  x : ∀ d, Mix A (site d)
  /-- Frequencies of the terms. -/
  μ : Law D
  floor : ∀ s ∈ C, ∀ i, m s i ≤ b i
  safe : ∀ d, site d ∈ C ∧ G.Admits m b ρ C (x d)
  connect : G.Communicates m b ρ C
  invariant : ∀ f : S → ℝ,
    μ.mean (fun d => (transition G (x d)).mean f) = μ.mean (fun d => f (site d))
  reward : ∀ i, μ.mean (fun d => (joint (x d)).mean
    (fun a => G.reward (site d) a i)) = b i

namespace Menu
variable (M : Menu G m b ρ D)

/-- A legal menu entry at the current state. -/
abbrev Row (s : S) := {x : Mix A s // s ∈ M.C → G.Admits m b ρ M.C x}

/-- A table chooses a legal profile for each state. -/
abbrev Table := ∀ s, M.Row s

/-- Successor distribution of a legal profile. -/
def P (s : S) (d : M.Row s) : Law S := transition G d.val

/-- Expected per-stage reward minus the target. -/
def r (s : S) (d : M.Row s) (i : I) := (joint d.val).mean (fun a => G.reward s a i) - b i

/-- Every term in the occupation measure is available to the optimizer. -/
def entry (d : D) : M.Row (M.site d) := ⟨M.x d,fun _ => (M.safe d).2⟩

include M in
theorem bound (i : I) : |b i| ≤ G.B := by
  rw [← M.reward i]
  exact Law.bound _ fun p => Law.bound _ fun a => G.bounded _ a i

theorem r_bound (s : S) (d : M.Row s) (i : I) : |M.r s d i| ≤ 2*G.B := by
  rw [r,two_mul]
  exact (abs_sub _ _).trans (add_le_add (Law.bound _ fun a => G.bounded _ a i) (M.bound i))

theorem dot_zero (u : I → ℝ) : M.μ.mean (fun p => tilt u (M.r (M.site p) (M.entry p))) = 0 := by
  rw [← tilt_mean M.μ u (fun p => M.r (M.site p) (M.entry p))]
  simp only [tilt, r, entry, Law.sub, M.reward, Law.const,sub_self,mul_zero,sum_const_zero]

/-- At each date a deterministic table chooses a menu entry at each state. -/
def val : List M.Table → S → I → ℝ
  | [], _, _ => 0
  | f :: l, s, i => M.r s (f s) i + (M.P s (f s)).mean (fun t => val l t i)

theorem val_bound (l : List M.Table) (s : S) (i : I) :
    |M.val l s i| ≤ l.length * (2*G.B) := by
  induction l generalizing s with
  | nil => simp [val]
  | cons f l ih =>
    rw [val,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm (_ * (2*G.B))]
    exact (abs_add_le _ _).trans (add_le_add (M.r_bound _ _ _) (Law.bound _ fun t => ih t))

/-- Scalarized expected payoff of a finite schedule. -/
def score (u : I → ℝ) (l : List M.Table) (s : S) := tilt u (M.val l s)

theorem score_cons (u : I → ℝ) (l : List M.Table) (f : M.Table) (s : S) :
    M.score u (f :: l) s = tilt u (M.r s (f s)) +
      (M.P s (f s)).mean (M.score u l) := by
  unfold score tilt
  simp only [val,mul_add,sum_add_distrib,← Law.smul,Law.sum]

theorem path {s t : S} (h : Relation.ReflTransGen (G.Edge m b ρ M.C) s t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (v : S → ℝ) (R : ℝ), 0 ≤ R →
      (∀ u ∈ M.C, v u ≤ v s) →
      (∀ u ∈ M.C, ∀ d, v u ≤ (M.P u d).mean v + R) →
      v s - v t ≤ K * R := by
  induction h with
  | refl => exact ⟨0,le_rfl,fun _ _ _ _ _ => by simp⟩
  | @tail x y h e ih =>
    obtain ⟨K,hK,hh⟩ := ih
    obtain ⟨hx,a,safe,hd⟩ := e
    let d : M.Row x := ⟨a,fun _ => safe⟩
    let p := M.P x d
    change 0 < p.mass y at hd
    refine ⟨(K+1) / p.mass y, by positivity, ?_⟩
    intro v R hR hm hb
    have hu := hh v R hR hm hb
    have hn (z : S) (_ : z ∈ univ) : 0 ≤ p.mass z * (v s - v z) := by
      rcases (p.pos z).eq_or_lt with hz | hp
      · rw [← hz,zero_mul]
      exact mul_nonneg hp.le (sub_nonneg.mpr (hm z (safe.1 z hp)))
    have hh' : p.mass y * (v s - v y) ≤ p.mean (fun z => v s - v z) :=
      single_le_sum hn (mem_univ y)
    rw [Law.sub,Law.const] at hh'
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    have hb' : v x ≤ p.mean v + R := hb x hx d
    linarith only [hu,hh',hb']

theorem span : ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : S), s ∈ M.C →
    ∀ (v : S → ℝ) (R : ℝ), 0 ≤ R →
    (∀ u ∈ M.C, ∀ d, v u ≤ (M.P u d).mean v + R) →
    v s ≤ M.μ.mean (fun p => v (M.site p)) + K * R := by
  choose k hk hp using fun s t : ↥M.C =>
    M.path (M.connect s s.property t t.property)
  let K := ∑ s, ∑ t, k s t
  refine ⟨K, sum_nonneg fun _ _ => sum_nonneg fun _ _ => hk _ _, ?_⟩
  intro s hs v R hR hb
  obtain ⟨u,hu,hm⟩ := exists_max_image M.C v ⟨s,hs⟩
  have cmp (p : D) : v s - K*R ≤ v (M.site p) := by
    let a : ↥M.C := ⟨u,hu⟩
    let c : ↥M.C := ⟨M.site p,(M.safe p).1⟩
    have hk' : k a c ≤ K :=
      (single_le_sum (f := k a) (fun _ _ => hk _ _) (mem_univ c)).trans
        (single_le_sum (f := fun s => ∑ t, k s t)
          (fun _ _ => sum_nonneg fun _ _ => hk _ _) (mem_univ a))
    have step : v u - v (M.site p) ≤ K * R :=
      (hp a c v R hR hm hb).trans (mul_le_mul_of_nonneg_right hk' hR)
    linarith only [step,hm s hs]
  have h := M.μ.mono (f := fun _ => v s - K * R) (g := fun p => v (M.site p)) cmp
  rw [Law.const] at h
  exact sub_le_iff_le_add.mp h

variable [∀ s i, Nonempty (A s i)]

/-- Optimize directly over all legal profiles, including every possible routing move. -/
theorem pick (s : S) (f : Mix A s → ℝ) (hf : Continuous f) :
    ∃ d : M.Row s, ∀ a : M.Row s, f d.val ≤ f a.val := by
  let K := {x : Mix A s | s ∈ M.C → G.Admits m b ρ M.C x}
  have hc : IsCompact K := by
    by_cases h : s ∈ M.C
    · simpa only [K,h,true_implies] using (compact_admits (G := G) (C := M.C) (w := b) (η := ρ) m s)
    simpa [K,h] using (isCompact_univ : IsCompact (Set.univ : Set (Mix A s)))
  have ne : K.Nonempty := by
    by_cases h : s ∈ M.C
    · obtain ⟨d,_⟩ := M.μ.some_mass
      rcases (M.connect s h _ (M.safe d).1).cases_head with rfl | ⟨_,⟨_,x,hx,_⟩,_⟩
      · exact ⟨M.x d,fun _ => (M.safe d).2⟩
      exact ⟨x,fun _ => hx⟩
    exact ⟨Classical.arbitrary _,fun he => (h he).elim⟩
  obtain ⟨x,hx,h⟩ := hc.exists_isMinOn ne hf.continuousOn
  exact ⟨⟨x,hx⟩, fun a => h a.property⟩

theorem next (u : I → ℝ) (l : List M.Table) (s : S) :
    ∃ d : M.Row s, ∀ a : M.Row s, tilt u (M.r s d) + (M.P s d).mean (M.score u l) ≤
      tilt u (M.r s a) + (M.P s a).mean (M.score u l) := by
  refine M.pick s (fun x => (∑ i, u i * ((joint x).mean (fun a => G.reward s a i) - b i)) +
    (transition G x).mean (M.score u l)) ?_
  simp only [transition_mean]
  exact (continuous_finsetSum _ fun _ _ =>
    continuous_const.mul ((continuous_joint_mean _).sub continuous_const)).add
      (continuous_joint_mean _)

/-- Optimal schedule for the given linear objective and horizon. -/
def best (u : I → ℝ) : ℕ → List M.Table
  | 0 => []
  | n+1 => let l := best u n; (fun s => (M.next u l s).choose) :: l

theorem best_length (u : I → ℝ) (n : ℕ) : (M.best u n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [best,List.length_cons,ih]

theorem best_step (u : I → ℝ) (n : ℕ) (s : S) (d : M.Row s) :
    M.score u (M.best u (n + 1)) s ≤ tilt u (M.r s d) +
      (M.P s d).mean (M.score u (M.best u n)) := by
  rw [best, score_cons]
  exact (M.next u (M.best u n) s).choose_spec d

theorem best_mean (u : I → ℝ) (n : ℕ) :
    M.μ.mean (fun p => M.score u (M.best u n) (M.site p)) ≤ 0 := by
  induction n with
  | zero => simp [best,score,tilt,val,Law.const]
  | succ n ih =>
    refine (M.μ.mono (fun p => M.best_step u n (M.site p) (M.entry p))).trans ?_
    rw [Law.add, dot_zero, zero_add]
    exact (M.invariant (M.score u (M.best u n))).le.trans ih

theorem best_shift (u : I → ℝ) {R : ℝ} (hb : ∀ s d, |tilt u (M.r s d)| ≤ R)
    (n : ℕ) (s : S) : M.score u (M.best u n) s ≤ M.score u (M.best u (n + 1)) s + R := by
  induction n generalizing s with
  | zero =>
    simp only [best,score_cons]
    have hz : M.score u [] = fun _ => 0 := by funext t; simp [score,tilt,val]
    simp only [hz, Law.const]
    rw [add_zero]
    exact neg_le_iff_add_nonneg.mp (abs_le.mp (hb s _)).1
  | succ n ih =>
    let d := (M.next u (M.best u (n + 1)) s).choose
    have h := (M.P s d).mono ih
    rw [Law.add,Law.const] at h
    change _ ≤ M.score u
      ((fun s => (M.next u (M.best u (n + 1)) s).choose) :: M.best u (n + 1)) s + R
    rw [score_cons]
    exact (M.best_step u n s d).trans (by
      dsimp only [d] at h ⊢
      linarith only [h])

theorem uniform_scalar :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : I → ℝ) (R : ℝ), 0 ≤ R →
      (∀ s d, |tilt u (M.r s d)| ≤ R) →
      ∀ n s, s ∈ M.C → M.score u (M.best u n) s ≤ K * R := by
  obtain ⟨K,hK,hs⟩ := M.span
  refine ⟨2*K,by positivity,?_⟩
  intro u R hR hb n s hs'
  have cmp (t : S) (_ : t ∈ M.C) (d : M.Row t) :
      M.score u (M.best u n) t ≤ (M.P t d).mean (M.score u (M.best u n)) + 2*R := by
    linarith only [M.best_shift u hb n t, M.best_step u n t d, (abs_le.mp (hb t d)).2]
  have h := hs s hs' _ _ (by positivity : 0 ≤ 2*R) cmp
  linarith only [h,M.best_mean u n]

omit [∀ s i, Nonempty (A s i)] in
theorem val_append (l k : List M.Table) (s : S) (i : I) :
    |M.val (l ++ k) s i - M.val l s i| ≤ k.length * (2*G.B) := by
  induction l generalizing s with
  | nil => simpa [val] using M.val_bound k s i
  | cons f l ih =>
    rw [List.cons_append,val,val,add_sub_add_left_eq_sub,← Law.sub]
    exact Law.bound _ fun t => ih t

omit [∀ s i, Nonempty (A s i)] in
theorem scalar_append (l k : List M.Table) (u : I → ℝ) {R : ℝ}
    (h : ∀ s ∈ M.C, M.score u k s ≤ R) (s : S) (hs : s ∈ M.C) :
    M.score u (l ++ k) s - M.score u l s ≤ R := by
  induction l generalizing s with
  | nil =>
    have hz : M.score u [] s = 0 := by simp [score,tilt,val]
    rw [List.nil_append,hz,sub_zero]
    exact h s hs
  | cons f l ih =>
    rw [List.cons_append,score_cons,score_cons,add_sub_add_left_eq_sub,← Law.sub]
    exact (Law.mono_support _ (fun t ht => ih t (((f s).property hs).1 t ht))).trans
      ((M.P s (f s)).const R).le

omit [∀ s i, Nonempty (A s i)] in
theorem weight_bound (l : List M.Table) (s t : S) (d : M.Row t) :
    |tilt (M.val l s) (M.r t d)| ≤ l.length * (Fintype.card I * (2 * G.B)^2) := by
  have hB := G.nonneg
  have cmp (i : I) (_ : i ∈ univ) :
      |M.val l s i * M.r t d i| ≤ l.length * (2 * G.B) * (2 * G.B) := by
    rw [abs_mul]
    exact mul_le_mul (M.val_bound _ _ _) (M.r_bound _ _ _) (abs_nonneg _) (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum cmp).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem blocks :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : S), s ∈ M.C → ∀ n k : ℕ, ∃ l : List M.Table,
      l.length = k*n ∧ sq (M.val l s) ≤
        (k * (n:ℝ)^2 + (k:ℝ)^2 * K * n) * (Fintype.card I * (2*G.B)^2) := by
  obtain ⟨K,hK,hs⟩ := M.uniform_scalar
  let Q : ℝ := Fintype.card I * (2*G.B)^2
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨K,hK,?_⟩
  intro s h n k
  induction k with
  | zero => exact ⟨[],by simp,by simp [sq,val]⟩
  | succ k ih =>
    obtain ⟨l,hl,he⟩ := ih
    let u := M.val l s
    let r := M.best u n
    let v := M.val (l ++ r) s
    have hr : r.length = n := M.best_length u n
    have hR : 0 ≤ (l.length : ℝ) * Q := by positivity
    have hu : ∀ t ∈ M.C, M.score u r t ≤ K * (l.length * Q) :=
      hs u _ hR (M.weight_bound l s) n
    have hstep : tilt u (fun i => v i - u i) ≤ K * (l.length * Q) := by
      have hh := M.scalar_append l r u hu s h
      simpa only [score,tilt,mul_sub,sum_sub_distrib] using hh
    have hsq : sq (fun i => v i - u i) ≤ (n:ℝ)^2 * Q := by
      refine (sq_bound (M.val_append l r s)).trans ?_
      rw [hr]
      dsimp only [Q]
      exact le_of_eq (by ring)
    refine ⟨l ++ r,by rw [List.length_append,hl,hr,Nat.succ_mul],?_⟩
    rw [hl,Nat.cast_mul] at hstep
    change sq v ≤ (_ + _) * Q
    change sq u ≤ (_ + _) * Q at he
    rw [sq_step u v,Nat.cast_succ]
    have hn : 0 ≤ K * n * Q := by positivity
    linarith only [he,hstep,hsq,hn]

theorem schedule (hρ : 0 < ρ) :
    ∃ H : ℕ, 0 < H ∧ ∀ s ∈ M.C, ∃ l : List M.Table, l.length = H ∧
      ∀ i, |M.val l s i| ≤ H * ρ := by
  obtain ⟨K,hK,h⟩ := M.blocks
  let Q : ℝ := Fintype.card I * (2*G.B)^2
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt ((1+K)*Q / ρ^2)
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  have hn0 : 0 < n := by exact_mod_cast hn'
  refine ⟨n*n,by positivity,?_⟩
  intro s hs
  obtain ⟨l,hl,he⟩ := h s hs n n
  refine ⟨l,hl,fun i => ?_⟩
  have hsq : (M.val l s i)^2 ≤ sq (M.val l s) :=
    single_le_sum (f := fun j => (M.val l s j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have hk := (div_lt_iff₀ (by positivity : 0 < ρ^2)).mp hn
  have big := mul_le_mul_of_nonneg_left hk.le (show 0 ≤ (n:ℝ)^3 by positivity)
  change _ ≤ _ * Q at he
  rw [Nat.cast_mul]
  have hbound : (M.val l s i)^2 ≤ ((n:ℝ)*n*ρ)^2 := by linarith only [he,hsq,big]
  exact (sq_le_sq.mp hbound).trans_eq (abs_of_pos (by positivity))

/-- The public memory keeps the unfinished tables and the expected per-stage
error of the whole cycle, fixed at its starting state. Subtracting this error
at every step gives a single bounded bias that resets to zero. -/
theorem cycle (hρ : 0 < ρ) : ∃ P : Plan G m b ρ, ∀ s ∈ M.C, ∃ q, P.valid q s := by
  obtain ⟨H,hH,h⟩ := M.schedule hρ
  have hp : 0 < (H : ℝ) := by exact_mod_cast hH
  let Q := {p : List M.Table × (I → ℝ) // p.1.length ≤ H ∧ ∀ i, |p.2 i| ≤ ρ}
  let empty : Q := ⟨([],0),Nat.zero_le _,fun _ => by simpa using hρ.le⟩
  let V (q : Q) (s : S) (i : I) := M.val q.val.1 s i - q.val.1.length * q.val.2 i
  have scripts (s : S) : ∃ q : Q, s ∈ M.C → q.val.1 ≠ [] ∧ ∀ i, V q s i = 0 := by
    by_cases hs : s ∈ M.C
    · obtain ⟨l,hl,hb⟩ := h s hs
      have bound (i) : |M.val l s i / H| ≤ ρ := by
        rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm]
        exact hb i
      refine ⟨⟨(l,_),hl.le,bound⟩,fun _ => ⟨?_,fun i => ?_⟩⟩
      · exact List.ne_nil_of_length_pos (hl.symm ▸ hH)
      simp only [V,hl,mul_div_cancel₀ _ hp.ne',sub_self]
    exact ⟨empty,fun e => (hs e).elim⟩
  choose start hs using scripts
  let run (q : Q) (s : S) : Q := if q.val.1 = [] then start s else q
  let rest (q : Q) (s : S) : Q :=
    ⟨((run q s).val.1.tail,(run q s).val.2), by
      rw [List.length_tail]; exact (Nat.sub_le _ _).trans (run q s).property.1,
      (run q s).property.2⟩
  let head (q : Q) (s : S) := (run q s).val.1.headD (fun t => (M.next 0 [] t).choose)
  have hB := G.nonneg
  refine ⟨{
    Q := Q
    valid := fun _ s => s ∈ M.C
    mix := fun q s => (head q s s).val
    step := fun q s _ => rest q s
    bias := V
    K := H * (2 * G.B + ρ)
    nonneg := by positivity
    bound := ?_
    stay := fun q s hc a ha t ht => ((head q s s).property hc).1 t (reachable ha ht)
    floor := fun _ s hc => M.floor s hc
    safe := fun q s hc => ((head q s s).property hc).2
    drift := ?_
  },fun s hc => ⟨empty,hc⟩⟩
  · intro q s i
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q.val.1.length),mul_add]
    have le := Nat.cast_le (α := ℝ) |>.mpr q.property.1
    exact add_le_add ((M.val_bound _ _ _).trans (mul_le_mul_of_nonneg_right le (by positivity)))
      (mul_le_mul le (q.property.2 i) (abs_nonneg _) hp.le)
  intro q s hc i
  have eq : V q s i = V (run q s) s i := by
    unfold run
    split
    · next he => rw [(hs s hc).2]; simp [V,he,val]
    rfl
  have split : (run q s).val.1 = head q s :: (run q s).val.1.tail := by
    have ne : (run q s).val.1 ≠ [] := by
      unfold run
      split
      · exact (hs _ hc).1
      assumption
    unfold head
    cases he : (run q s).val.1 with
    | nil => exact (ne he).elim
    | cons => rfl
  rw [eq]
  have step := congrArg (fun l => M.val l s i - l.length * (run q s).val.2 i) split
  change V (run q s) s i = _ at step
  rw [step]
  simp only [rest,V,val,r,P,transition_mean,Law.add,Law.sub,Law.const,
    List.length_cons,Nat.cast_succ]
  convert (run q s).property.2 i using 2
  ring

end Menu

/-- The communication paths may depend on the requested accuracy. -/
theorem menu_statewise [∀ s i, Nonempty (A s i)] (G : Game A)
    (m : S → I → ℝ) (b : I → ℝ) (s : S) (hcap : G.Cap m)
    (hm : ∀ ρ : ℝ, 0 < ρ → ∃ M : Menu G m b ρ D, s ∈ M.C) :
    G.Statewise s := by
  obtain ⟨M,_⟩ := hm 1 one_pos
  refine G.occupation_statewise m b s hcap M.bound ?_
  intro ρ hp
  obtain ⟨Q,hq⟩ := hm ρ hp
  obtain ⟨P,hP⟩ := Q.cycle hp
  exact ⟨P,hP s hq⟩

end
end MathEconLib.GameTheory.Stochastic.Game.Occupation
end
