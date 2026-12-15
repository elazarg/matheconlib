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
open Finset Filter Discounted

variable {I S D : Type} [Fintype I] [DecidableEq I] [Fintype S] [Fintype D]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {b : I → ℝ} {ρ : ℝ}

namespace Menu
variable (M : Menu G m b ρ D)

theorem val_append (l k : List (S → D)) (s : S) (i : I) :
    |M.val (l ++ k) s i - M.val l s i| ≤ k.length * (2*G.B) := by
  induction l generalizing s with
  | nil => simpa [val] using M.val_bound k s i
  | cons f l ih =>
    rw [List.cons_append,val,val,add_sub_add_left_eq_sub,← Law.sub]
    exact Law.bound _ fun t => ih t

theorem scalar_append (l k : List (S → D)) (u : I → ℝ) {R : ℝ}
    (h : ∀ s ∈ M.C, M.score u k s ≤ R) (s : S) (hs : s ∈ M.C) :
    M.score u (l ++ k) s - M.score u l s ≤ R := by
  induction l generalizing s with
  | nil =>
    have hz : M.score u [] s = 0 := by simp [score,tilt,val]
    rw [List.nil_append,hz,sub_zero]
    exact h s hs
  | cons f l ih =>
    rw [List.cons_append,score_cons,score_cons,add_sub_add_left_eq_sub,← Law.sub]
    exact (Law.mono_support _ (fun t ht => ih t (M.closed s hs (f s) t ht))).trans
      ((M.P s (f s)).const R).le

theorem weight_bound (l : List (S → D)) (s t : S) (d : D) :
    |tilt (M.val l s) (M.r t d)| ≤ l.length * (Fintype.card I * (2 * G.B)^2) := by
  have hB := G.nonneg
  have cmp (i : I) (_ : i ∈ univ) :
      |M.val l s i * M.r t d i| ≤ l.length * (2 * G.B) * (2 * G.B) := by
    rw [abs_mul]
    exact mul_le_mul (M.val_bound _ _ _) (M.r_bound _ _ _) (abs_nonneg _) (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum cmp).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

variable [Nonempty D]

theorem blocks :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : S), s ∈ M.C → ∀ n k : ℕ, ∃ l : List (S → D),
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
    ∃ H : ℕ, 0 < H ∧ ∀ s ∈ M.C, ∃ l : List (S → D), l.length = H ∧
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

end Menu
end

/-! Reset a finite schedule at successive cycle boundaries. Public memory
is a list of the remaining state-dependent action tables. The empty list
asks the current state to select the next schedule. -/
section
open Finset Filter Discounted

variable {I S D : Type} [Fintype I] [DecidableEq I] [Fintype S] [Fintype D]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {b : I → ℝ} {ρ : ℝ}

namespace Menu
variable (M : Menu G m b ρ D)

theorem shift (f : S → D) (l : List (S → D)) (s : S) (i : I) (y : ℝ) :
    (joint (M.x s (f s))).mean (fun a => G.reward s a i +
      (G.move s a).mean (fun t => M.val l t i + y)) =
    M.val (f :: l) s i + b i + y := by
  simp only [Law.add,Law.const,val,r,P,transition_mean]
  ring

variable [Nonempty D]

theorem cycle (hρ : 0 < ρ) : ∃ P : Plan G m b ρ, ∀ s ∈ M.C, ∃ q, P.valid q s := by
  obtain ⟨H,hH,h⟩ := M.schedule hρ
  let Q := {l : List (S → D) // l.length ≤ H}
  let empty : Q := ⟨[], Nat.zero_le _⟩
  have scripts (s : S) : ∃ q : Q, s ∈ M.C →
      q.val.length = H ∧ ∀ i, |M.val q.val s i| ≤ H * ρ := by
    by_cases hs : s ∈ M.C
    · obtain ⟨l,hl,hb⟩ := h s hs
      exact ⟨⟨l,hl.le⟩,fun _ => ⟨hl,hb⟩⟩
    exact ⟨empty,fun e => (hs e).elim⟩
  choose start hs using scripts
  let run (q : Q) (s : S) : Q := if q.val = [] then start s else q
  let rest (q : Q) (s : S) : Q :=
    ⟨(run q s).val.tail, by rw [List.length_tail]; exact (Nat.sub_le _ _).trans (run q s).property⟩
  let head (q : Q) (s : S) : S → D :=
    (run q s).val.headD (fun _ => Classical.choice ‹Nonempty D›)
  have split (q : Q) (s : S) (hc : s ∈ M.C) :
      (run q s).val = head q s :: (rest q s).val := by
    have ne : (run q s).val ≠ [] := by
      unfold run
      split
      · intro hz
        have hn := (hs s hc).1
        rw [hz,List.length_nil] at hn
        exact hH.ne hn
      · assumption
    dsimp only [head,rest]
    cases he : (run q s).val with
    | nil => exact (ne he).elim
    | cons => rfl
  let K := H * (2 * G.B + ρ)
  have hb (q : Q) (s : S) (i : I) {y : ℝ} (hy : |y| = ρ) :
      |M.val q.val s i + q.val.length * y| ≤ K := by
    have hB := G.nonneg
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q.val.length),hy]
    refine (add_le_add (M.val_bound _ _ _) le_rfl).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr q.property) (by positivity)
  have hB := G.nonneg
  let out : Plan G m b ρ := {
    Q := Q
    valid := fun _ s => s ∈ M.C
    mix := fun q s => M.x s (head q s s)
    step := fun q s _ => rest q s
    hi := fun q s i => M.val q.val s i + q.val.length * (-ρ)
    lo := fun q s i => M.val q.val s i + q.val.length * ρ
    K := K
    nonneg := by dsimp [K]; positivity
    upper := fun q s i => hb q s i (by rw [abs_neg,abs_of_pos hρ])
    lower := fun q s i => hb q s i (abs_of_pos hρ)
    stay := fun q s hc a ha t ht => M.closed s hc _ t (reachable ha ht)
    floor := fun _ s hc => M.floor s hc
    safe := fun q s hc => M.safe s hc _
    drift_hi := by
      intro q s hc i
      rw [M.shift (head q s) (rest q s).val s i ((rest q s).val.length * (-ρ)),
        ← split q s hc]
      have len := congrArg List.length (split q s hc)
      rw [List.length_cons] at len
      have eq : ((run q s).val.length : ℝ) = (rest q s).val.length + 1 := by exact_mod_cast len
      have le : M.val (run q s).val s i + (run q s).val.length * (-ρ) ≤
          M.val q.val s i + q.val.length * (-ρ) := by
        unfold run
        split
        · next hz =>
          rw [hz,List.length_nil,Nat.cast_zero,val,(hs s hc).1]
          linarith only [(abs_le.mp ((hs s hc).2 i)).2]
        exact le_rfl
      rw [eq] at le
      linarith only [le]
    drift_lo := by
      intro q s hc i
      rw [M.shift (head q s) (rest q s).val s i ((rest q s).val.length * ρ),
        ← split q s hc]
      have len := congrArg List.length (split q s hc)
      rw [List.length_cons] at len
      have eq : ((run q s).val.length : ℝ) = (rest q s).val.length + 1 := by exact_mod_cast len
      have le : M.val q.val s i + q.val.length * ρ ≤
          M.val (run q s).val s i + (run q s).val.length * ρ := by
        unfold run
        split
        · next hz =>
          rw [hz,List.length_nil,Nat.cast_zero,val,(hs s hc).1]
          linarith only [(abs_le.mp ((hs s hc).2 i)).1]
        exact le_rfl
      rw [eq] at le
      linarith only [le]
  }
  exact ⟨out,fun s hc => ⟨empty,hc⟩⟩

end Menu

/-- A finite communicating menu may depend on the target accuracy. -/
theorem menu_statewise (G : Game A) (m : S → I → ℝ) (b : I → ℝ) (s : S)
    (hcap : G.Cap m)
    (hm : ∀ ρ : ℝ, 0 < ρ → ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D)
      (M : Menu G m b ρ D), s ∈ M.C) :
    G.Statewise s := by
  obtain ⟨D,fd,nd,M,_⟩ := hm 1 one_pos
  refine G.occupation_statewise m b s hcap M.bound ?_
  intro ρ hp
  obtain ⟨T,ft,nt,Q,hq⟩ := hm ρ hp
  obtain ⟨P,hP⟩ := Q.cycle hp
  exact ⟨P,hP s hq⟩
end

/-! The prescription frequencies are exact. Routes between states are used
only to connect blocks of play, so they may depend on the desired accuracy. -/
section
open Finset Filter Topology Discounted

variable {I S D : Type} [Fintype I] [DecidableEq I] [Fintype S] [Fintype D]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {m : S → I → ℝ} {b : I → ℝ} {ρ : ℝ} {C : Finset S}

variable {c : I → ℝ}

/-- Balanced frequencies supported on safe profiles with sufficient rewards. -/
structure SafeOccupation (G : Game A) (m : S → I → ℝ) (c b : I → ℝ)
    (C : Finset S) (D : Type) [Fintype D] where
  /-- Prescribed actions for each state and menu entry. -/
  x : ∀ s, D → Mix A s
  /-- Stationary frequencies of states and menu entries. -/
  μ : Law (S × D)
  support : ∀ p, 0 < μ.mass p → p.1 ∈ C ∧ G.Admits m c 0 C (x p.1 p.2)
  invariant : ∀ f : S → ℝ, μ.mean (fun p => (transition G (x p.1 p.2)).mean f) =
    μ.mean (fun p => f p.1)
  reward : ∀ i, μ.mean (fun p => (joint (x p.1 p.2)).mean
    (fun a => G.reward p.1 a i)) = b i
  common : ∀ s ∈ C, m s = c
  floor : c ≤ b
  connect : ∀ ρ, 0 < ρ → G.Communicates m c ρ C

namespace SafeOccupation
variable (O : SafeOccupation G m c b C D)

theorem weaken {s : S} {x : Mix A s} (h : G.Admits m c 0 C x) (hρ : 0 < ρ) :
    G.Admits m c ρ C x :=
  ⟨h.1,fun i d => (h.2 i d).trans (add_le_add_right hρ.le _)⟩

include O in
theorem menu (hρ : 0 < ρ) : ∃ M : Menu G m b ρ (D ⊕ S), M.C = C := by
  obtain ⟨⟨s₀,d₀⟩,h₀⟩ := O.μ.some_mass
  have filler (s : S) : ∃ y : Mix A s, s ∈ C → G.Admits m c ρ C y := by
    by_cases hs : s ∈ C
    · have h := O.support (s₀,d₀) h₀
      rcases (O.connect ρ hρ s hs s₀ h.1).cases_head with rfl | ⟨_,⟨_,x,hx,_⟩,_⟩
      · exact ⟨_,fun _ => weaken h.2 hρ⟩
      exact ⟨x,fun _ => hx⟩
    exact ⟨O.x s d₀,fun h => (hs h).elim⟩
  choose base hb using filler
  have route (s t : S) : ∃ y : Mix A s, (s ∈ C → G.Admits m c ρ C y) ∧
      (G.Edge m c ρ C s t → 0 < (transition G y).mass t) := by
    by_cases he : G.Edge m c ρ C s t
    · obtain ⟨_,y,hy,ht⟩ := he
      exact ⟨y,fun _ => hy,fun _ => ht⟩
    exact ⟨base s,hb s,fun h => (he h).elim⟩
  choose via hv hp using route
  let x (s : S) : D ⊕ S → Mix A s
    | .inl d => if 0 < O.μ.mass (s,d) then O.x s d else base s
    | .inr t => via s t
  have good (s : S) (hs : s ∈ C) (k : D ⊕ S) : G.Admits m c ρ C (x s k) := by
    cases k with
    | inr t => exact hv s t hs
    | inl d =>
      dsimp only [x]
      split
      · next h => exact weaken (O.support (s,d) h).2 hρ
      exact hb s hs
  have same (q : S × D) (hq : 0 < O.μ.mass q) : x q.1 (.inl q.2) = O.x q.1 q.2 := by
    simp [x,hq]
  refine ⟨{
    C := C
    x := x
    floor := fun s hs i => (congrFun (O.common s hs) i).le.trans (O.floor i)
    safe := fun s hs k i d =>
      ((good s hs k).2 i d).trans (add_le_add_left (O.floor i) _)
    closed := fun s hs k => (good s hs k).1
    connect := by
      intro s hs t ht
      refine Relation.ReflTransGen.mono ?_ s t (O.connect ρ hρ s hs t ht)
      intro u v he
      exact ⟨he.1,(hv u v he.1).1 v (hp u v he),Sum.inr v,hp u v he⟩
    μ := extendLabels O.μ
    support := by
      rintro ⟨s,d|t⟩ h
      · exact (O.support (s,d) h).1
      exact (lt_irrefl (0 : ℝ) h).elim
    invariant := by
      intro f
      rw [extendLabels_mean,extendLabels_mean,← O.invariant f]
      exact O.μ.congr_support fun q hq => by rw [same q hq]
    reward := by
      intro i
      rw [extendLabels_mean,← O.reward i]
      exact O.μ.congr_support fun q hq => by rw [same q hq]
  },rfl⟩

include O in
theorem statewise (hcap : G.Cap m) (s : S) (hs : s ∈ C) : G.Statewise s := by
  let _ : Nonempty S := ⟨s⟩
  refine menu_statewise G m b s hcap ?_
  intro ρ hp
  obtain ⟨M,eq⟩ := O.menu hp
  exact ⟨D ⊕ S,inferInstance,inferInstance,M,eq.symm ▸ hs⟩

end SafeOccupation
end

end MathEconLib.GameTheory.Stochastic.Game.Occupation
end
