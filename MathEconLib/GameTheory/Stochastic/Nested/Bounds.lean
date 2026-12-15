/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.Nested.Basic

/-!
# Nested Bounds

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

/-! The density bounds can depend on the fixed cutoff. Only the
total change in a marginal needs to vanish with the exit probability. -/
section
namespace Device
variable (T : Device I S) (G : Game A)

theorem bounds : ∃ L M : ℝ, 0 < L ∧ 1 ≤ M ∧ ∀ s (x : Mix A s) i k d,
    L ≤ T.factor G x i k d ∧ T.factor G x i k d ≤ M := by
  have small : ∀ᶠ l : ℝ in 𝓝[>] 0, ∀ i k, l ≤ T.ratio i k := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    exact mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (T.positive i k))
  obtain ⟨l,hl,hp,ho⟩ := (small.and ((show ∀ᶠ l : ℝ in 𝓝[>] 0, 0 < l from self_mem_nhdsWithin).and
    (show ∀ᶠ l : ℝ in 𝓝[>] 0, l ≤ 1 from mem_nhdsWithin_of_mem_nhds
      (ge_mem_nhds zero_lt_one)))).exists
  have large : ∀ᶠ M : ℝ in atTop, ∀ i k, T.ratio i k ≤ M :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨M,hM,one⟩ := (large.and (eventually_ge_atTop 1)).exists
  exact ⟨l,M,hp,one,fun _ _ i k _ =>
    ⟨le_interp (ramp_mem _ _) ho (hl i k),interp_le (ramp_mem _ _) one (hM i k)⟩⟩

theorem bounded : ∃ K : ℝ, 0 ≤ K ∧ ∀ s (x : Mix A s) i j d,
    (T.tilt G x i j).mass d ≤ K * (x j).mass d := by
  obtain ⟨L,M,hl,hm,bd⟩ := T.bounds G
  have pm := zero_le_one.trans hm
  refine ⟨M/L,div_nonneg pm hl.le,?_⟩
  intro s x i k d
  have le : L ≤ (x k).mean (T.factor G x i k) :=
    ((x k).const L).symm.le.trans ((x k).mono (fun a => (bd _ x i k a).1))
  have di : T.density G x i k d ≤ M/L :=
    (div_le_div_iff₀ (T.normal_pos G x i k) hl).mpr
      (mul_le_mul (bd s x i k d).2 le hl.le pm)
  exact (mul_le_mul_of_nonneg_left di ((x k).pos d)).trans_eq (mul_comm _ _)

variable {T} {m : S → I → ℝ}

theorem Sound.control (h : T.Sound m η α C) (G : Game A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s (x : Mix A s) i, TiltBound G C x (T.tilt G x i) K := by
  obtain ⟨L,M,hl,hm,bd⟩ := T.bounds G
  have pm := zero_le_one.trans hm
  have hr := T.pos
  refine ⟨Fintype.card I * (2*(M/T.r)/L),by positivity,?_⟩
  intro s x i
  refine tilt_bound x _ (T.factor G x i) hr hl pm (fun k d => (bd _ x i k d).1)
    ?_ ?_ (T.tilt_eq G x i)
  · intro k d
    obtain ⟨lo,hi⟩ := bd s x i k d
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  intro k d hd
  rw [← chance_eq]
  have hi : T.r ≤ T.risk G x k d := le_of_not_gt fun lt =>
    hd (by rw [factor,ramp_zero hr lt.le,interp_zero])
  exact hi.trans ((G.response x k d).mono (h.ray k))

/-- Departure tests at equilibria that stay inside the set. -/
def Tested (T : Device I S) (G : Game A) (C : Finset S) (s : S) :=
  ∀ x ∈ T.Z G C s, ∀ (a : Joint A s) (H : Finset I) (q : ℝ) (π : Law S),
    G.MinimalExit C x a H q π → (∀ i ∈ H, (x i).mass (a i) = 0) →
    (∀ i ∈ H, ∀ d, T.score G s x i d ≤ T.score G s x i (a i)) →
    (joint (force x a H)).mean (T.F G s x) < 0

variable {G} {D : G.Data}
theorem Sound.top [∀ s i, Nonempty (A s i)] (h : T.Sound D.m η α C)
    (hn : C.Nonempty) (pos : ∀ i, 0 < T.w i)
    (test : ∀ s ∈ C, T.Tested G C s)
    (index : ∀ s ∈ C, ind (T.score G s) (T.Z G C s) ≠ 0) :
    ∃ s ∈ C, G.Statewise s := by
  obtain ⟨K,hK,bd⟩ := h.control G
  let R : Tests G D.m (fun i => α i + η) C := {
    common := fun _ hs => funext (fun i => h.tight i (pos i).ne' _ hs)
    g := T.score G
    cg := fun s _ => T.continuous_score G s
    tilt := fun _ => T.tilt G
    continuous := fun _ i => (varies_const T).tilt G continuous_id i
    own := fun _ _ => T.own G
    dominates := fun _ _ => h.dominates G
    l := T.w
    pos := pos
    K := K
    nonneg := hK
    bound := fun s _ => bd s
    F := T.F G
    cf := fun _ _ => (varies_const T).corner G continuous_id
    inactive := fun _ _ => h.off G
    identity := fun s _ => T.identity G s
  }
  exact R.solved (D := D) hn test index

end Device
end

/-! A new test may discount the last loss if the action is already
exceptional at an earlier contact. In this case the preceding estimate
alone pays for the whole new test, uniformly in its activation level. -/
section
variable {m : S → I → ℝ} {M r g z : ℝ} {T : Account I S}
    {k : I} {U : Finset S} {d l : S → ℝ}

theorem absorb {p q v : ℝ} (hb : 0 < b) (hM : 0 ≤ M) (hg : 0 ≤ g)
    (hr : 0 < r) (hr' : r ≤ 1) (hs : 2 * r * (M + g) ≤ b)
    (hp : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (high : v ≤ M * q) (low : q ≤ r / 2 → v ≤ M * q - g * p) :
    r^2 * (v + g*p) ≤ b*q := by
  by_cases h : q ≤ r/2
  · have le : r^2*M ≤ b := by
      calc
        _ ≤ 2*r*(M+g) := mul_le_mul (by nlinarith) (by linarith) hM (by positivity)
        _ ≤ _ := hs
    refine (mul_le_mul_of_nonneg_left (show v + g*p ≤ M*q by linarith [low h])
      (sq_nonneg r)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right le hq
  have large : r ≤ 2*q := by linarith
  calc
    _ ≤ r^2 * (M+g) := mul_le_mul_of_nonneg_left
      (add_le_add (high.trans (mul_le_of_le_one_right hM hq1))
        (mul_le_of_le_one_right hg hp)) (sq_nonneg _)
    _ = 2*r*(M+g) * (r/2) := by ring
    _ ≤ b*q := mul_le_mul hs (by linarith) (by positivity) hb.le

/-- Upper and lower score bounds relative to two nested state sets. -/
def Pricing (C B : Finset S) (d l : S → ℝ) (M g : ℝ) : Prop :=
  (∀ t, d t ≤ M * outside C t) ∧
  ∀ t, l t ≤ M * outside C t - g * outside B t

theorem priced {p : Law S} {v : ℝ} {n : ℕ}
    (h : Pricing C B d l M g) (sub : C ⊆ U)
    (ha : (Entry.mk U d l n).Allows p r v) :
    v ≤ M * p.mean (outside C) ∧
    (p.mean (outside C) ≤ r / 2 → v ≤ M * p.mean (outside C) - g * p.mean (outside B)) := by
  constructor
  · exact ha.1.trans ((p.mono h.1).trans_eq (p.smul _ _))
  intro low
  have le : p.mean (outside U) ≤ p.mean (outside C) := by
    refine p.mono fun t => ?_
    unfold outside
    by_cases ht : t ∈ C
    · simp [ht,sub ht]
    simp only [ht,↓reduceIte]
    split <;> norm_num
  have step := (ha.2 (le.trans low)).trans (p.mono h.2)
  simpa only [Law.sub,Law.smul] using step

theorem outside_le (C : Finset S) (p : Law S) : p.mean (outside C) ≤ 1 :=
  (p.mono (g := fun _ => 1) (fun t => by unfold outside; split <;> norm_num)).trans_eq (p.const 1)

namespace Account

theorem Low.add (h : T.Low G m η α C r b)
    (hk : k ∉ T.members) (hμ : T.seed k = 0) (sub : B ⊆ C) (sub' : C ⊆ U)
    (hb : 0 < b) (hM : 0 ≤ M) (hg : 0 ≤ g)
    (hr : 0 < r) (hr' : r ≤ 1) (hs : 2 * r * (M + g) ≤ b)
    (price : Pricing C B d l M g) :
    (T.extend k U d l).Low G m η α B r g := by
  intro s hB x hx a J stay small f hf
  let p := transition G (force x a J)
  obtain ⟨old,new⟩ := T.extend_allows hk hf
  have prev := h s (sub hB) x ⟨hx.1.mono sub,hx.2⟩ a J
    (fun K hK => (stay K hK).mono sub) small f old
  obtain ⟨hi,lo⟩ := priced price sub' new
  have step := absorb hb hM hg hr hr' hs (outside_le B p)
    (hazard_nonneg (G := G) (C := C) (force x a J)) (outside_le C p) hi lo
  change r^2 * (f k + g * hazard G B (force x a J)) ≤ b * hazard G C (force x a J) at step
  rw [extend_total T hk hμ]
  change _ ≤ -(g * (r^2)^T.depth.succ) * _
  rw [pow_succ]
  linarith only [prev, mul_le_mul_of_nonneg_left step
    (show 0 ≤ (r^2)^T.depth by positivity)]

theorem Valid.priced (h : T.Valid G m η α C)
    (hk : k ∉ T.members) (hμ : T.seed k = 0) (sub : B ⊆ C) (sub' : C ⊆ U)
    (hM : 0 ≤ M) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z l, 0 ≤ z → z ≤ g → Pricing C B d l M z →
      (T.extend k U d l).Low G m η α B r z := by
  obtain ⟨b,hb,low⟩ := h
  have lim : Tendsto (fun r : ℝ => 2*r*(M+g)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => 2*r*(M+g)) := by fun_prop
    have hh := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [mul_zero,zero_mul] using hh
  filter_upwards [low,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one),
      lim.eventually (ge_mem_nhds hb)] with r lowr hr hr' small
  intro z l hz hzg price
  refine lowr.add hk hμ sub sub' hb hM hz hr hr' ?_ price
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add_right hzg _)
    (mul_nonneg (by norm_num) (le_of_lt hr))) small

theorem Valid.add (h : T.Valid G m η α C)
    (hk : k ∉ T.members) (hμ : T.seed k = 0) (sub : B ⊆ C) (sub' : C ⊆ U)
    (hM : 0 ≤ M) (hg : 0 < g) (price : Pricing C B d l M g) :
    (T.extend k U d l).Valid G m η α B :=
  ⟨g,hg,(h.priced (g := g) (d := d) hk hμ sub sub' hM).mono fun _ hr => hr g l hg.le le_rfl price⟩

end Account
end

/-! Local isolation is a statement at a positive cutoff. It also
applies along paths when the selected class first shrinks, by using
the older weighted sum at the point of contraction. -/
section
namespace Device
open RareGroups
variable [∀ s i, Nonempty (A s i)]
variable {P : Type} [MetricSpace P] {T : P → Device I S}
variable {F : P → Mix A s → Joint A s → ℝ}
    (ct : Varies T)
    (cf : ∀ a, Continuous (fun v : P × Mix A s => F v.1 v.2 a))
    (off : ∀ p x a, Esc G C s a = 0 → F p x a = 0)

/-- Isolation model for a continuously varying family of games. -/
def model (ct : Varies T)
    (cf : ∀ a, Continuous (fun v : P × Mix A s => F v.1 v.2 a))
    (off : ∀ p x a, Esc G C s a = 0 → F p x a = 0) :
    Isolation.Model (A s) (P × Mix A s) where
  x v := raw v.2
  g := Esc G C s
  F v := F v.1 v.2
  gap v d := univ.sup' univ_nonempty ((T v.1).score G s v.2 d.1) - (T v.1).score G s v.2 d.1 d.2
  box v := raw_box _
  pos := esc_nonneg _
  inactive v := off v.1 v.2
  cx i d := (continuous_mass d).comp ((continuous_apply i).comp continuous_snd)
  cf := cf
  cg d := by
    have hc := (continuous_apply d.1).comp ((ct.comp continuous_fst).score G
      (X := fun v : P × Mix A s => v.2) continuous_snd)
    exact (Continuous.finset_sup'_apply
      (f := fun a (v : P × Mix A s) => (T v.1).score G s v.2 d.1 a) univ_nonempty
      (fun a _ => (continuous_apply a).comp hc)).sub ((continuous_apply d.2).comp hc)

variable {p : P}

theorem checked (hx : x ∈ (T p).Z G C s) (test : (T p).Tested G C s)
    (eq : F p = (T p).F G s) : (model ct cf off).Tested (p,x) := by
  classical
  intro L hL hm hg
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hL
  obtain ⟨r,π,ex⟩ := minimal_coalition hx.2 (mem_filter.mp hz).2 hm
  change coeff (raw x) (Esc G C s) (raw x) (F p x) (changes (raw x) z) < 0
  rw [minimal_coeff hm _ (off p x),eq]
  refine test x hx z _ _ _ ex (fun _ hi => (mem_filter.mp hi).2) ?_
  intro i hi d
  have he := hg ⟨i,z i⟩ ((mem_changed _ _ i _).mpr ⟨hi,rfl⟩)
  exact (le_sup' ((T p).score G s x i) (mem_univ d)).trans (sub_nonpos.mp he)

theorem near {v : P × Mix A s} {e : ℝ} (h : Near ((T v.1).score G s) v.2 e) :
    (model ct cf off).Near v e := by
  intro d hd
  have hp := ((v.2 d.1).pos d.2).lt_of_ne (Ne.symm hd)
  exact sub_le_iff_le_add'.mpr (sup'_le _ _ (fun a _ => h d.1 d.2 hp a))

include ct cf off in
theorem isolate (hx : x ∈ (T p).Z G C s) (test : (T p).Tested G C s)
    (eq : F p = (T p).F G s) :
    ∀ᶠ v : P × Mix A s in 𝓝 (p,x), v.2 ∈ eqSet ((T v.1).score G s) →
      0 ≤ (joint v.2).mean (F v.1 v.2) → hazard G C v.2 = 0 := by
  have hn := (model ct cf off).isolation (isCompact_singleton (x := (p,x)))
    (by rintro _ rfl; exact checked ct cf off hx test eq) _ rfl
  filter_upwards [hn] with v hv best pos
  rw [hazard_prob]
  refine hv (near ct cf off ?_) pos
  exact fun i d hd a => by rw [add_zero]; exact best i d hd a

variable {R : Device I S} {m : S → I → ℝ}

theorem closed (R : Device I S) (G : Game A) (C : Finset S) (s : S) :
    IsClosed (R.Z G C s) := by
  have hc : Continuous (fun x : Mix A s => hazard G C x) := by
    simp only [hazard,transition_mean]
    exact continuous_joint_mean _
  exact (isClosed_eqSet (R.continuous_score G s)).inter (isClosed_eq hc continuous_const)

theorem Sound.loss (h : R.Sound m η α C) (ht : R.Tested G C s) : R.Loss G C s := by
  let T : ℝ → Device I S := fun _ => R
  let F : ℝ → Mix A s → Joint A s → ℝ := fun _ => R.F G s
  have ct : Varies T := varies_const _
  have cf : ∀ a, Continuous (fun v : ℝ × Mix A s => F v.1 v.2 a) :=
    fun a => (ct.comp continuous_fst).corner G continuous_snd a
  have off : ∀ p x a, Esc G C s a = 0 → F p x a = 0 := fun _ => h.off G
  let f (x : Mix A s) : ℝ × Mix A s := (0,x)
  have hc : Continuous f := continuous_const.prodMk continuous_id
  obtain ⟨b,hb,hb'⟩ := (model ct cf off).neighborhood
    ((R.closed G C s).isCompact.image hc) (by
      rintro _ ⟨x,hx,rfl⟩
      exact checked ct cf off hx ht rfl)
  refine ⟨b,b,hb,hb,?_⟩
  intro x hx
  filter_upwards [(hc.tendsto x).eventually (hb' _ ⟨x,hx,rfl⟩)] with y hy hn
  rw [← R.identity G s,hazard_prob]
  exact hy (near ct cf off hn)

theorem Sound.positive (h : R.Sound D.m η α C) (hs : s ∈ C)
    (hx : x ∈ eqSet (R.score G s)) : 0 ≤ (joint x).mean (R.F G s x) := by
  rw [identity]
  refine sum_nonneg fun i _ => ?_
  by_cases hw : R.w i = 0
  · rw [hw,zero_mul]
  obtain ⟨d,hd⟩ := (row_of_tendsto G i ((D.floors.converges D.caps) i) s).2 (R.tilt G x i)
  rw [h.tight i hw s hs] at hd
  exact mul_nonneg (h.nonneg i) ((sub_nonneg.mpr hd).trans
    ((h.dominates G x i d).trans ((eqSet_iff _ _).mp hx i d)))

end Device
end

/-! Continuation of the zero-exit index. A change of class is permitted
if equilibria near a parameter test the same way against its old class.
The isolating neighborhood is local in the parameter. -/
section
namespace Device
variable [∀ s i, Nonempty (A s i)]
variable {P : Type} [MetricSpace P] {T : P → Device I S}
variable {K : P → Finset S}

/-- Equilibrium index of the profiles that stay inside. -/
def number (R : Device I S) (G : Game A) (C : Finset S) (s : S) :=
  ind (R.score G s) (R.Z G C s)

/-- Conditions for following one part of the equilibrium correspondence. -/
structure Tracks (T : P → Device I S) (G : Game A) (K : P → Finset S) (s : S) : Prop where
  cont : Varies T
  stay : ∀ p, ∀ᶠ q in 𝓝 p, ∀ x ∈ eqSet ((T q).score G s),
    hazard G (K q) x = 0 ↔ hazard G (K p) x = 0
  localTest : ∀ p, ∀ x ∈ (T p).Z G (K p) s, ∀ᶠ v : P × Mix A s in 𝓝 (p,x),
    v.2 ∈ eqSet ((T v.1).score G s) → hazard G (K p) v.2 = 0

namespace Tracks
variable (h : Tracks T G K s)
include h

omit [∀ s i, Nonempty (A s i)] in
theorem scores : Continuous (fun v : P × Mix A s => (T v.1).score G s v.2) :=
  (h.cont.comp continuous_fst).score G continuous_snd

theorem graph : IsClosed {v : P × Mix A s | v.2 ∈ eqSet ((T v.1).score G s)} := by
  simp only [← nash_iff]
  exact isClosed_eq (continuous_nash (g := fun v : P × Mix A s => (T v.1).score G s)
    continuous_snd h.scores) continuous_snd

theorem zeros : IsClosed {v : P × Mix A s | v.2 ∈ (T v.1).Z G (K v.1) s} := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  rintro ⟨p,x⟩ hx
  by_cases he : x ∈ eqSet ((T p).score G s)
  · have hn : hazard G (K p) x ≠ 0 := fun h0 => hx ⟨he,h0⟩
    have hc : Continuous (fun v : P × Mix A s => hazard G (K p) v.2) := by
      simp only [hazard,transition_mean]
      exact (continuous_joint_mean _).comp continuous_snd
    filter_upwards [(continuous_fst.tendsto (p,x)).eventually (h.stay p),
      (hc.tendsto (p,x)).eventually (isClosed_singleton.isOpen_compl.mem_nhds hn)]
      with v hv ne
    exact fun h0 => ne ((hv v.2 h0.1).mp h0.2)
  exact mem_of_superset (h.graph.isOpen_compl.mem_nhds he) (fun _ hn hz => hn hz.1)

theorem others : IsClosed {v : P × Mix A s |
    v.2 ∈ eqSet ((T v.1).score G s) \ (T v.1).Z G (K v.1) s} := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  rintro ⟨p,x⟩ hx
  by_cases he : x ∈ eqSet ((T p).score G s)
  · have hz : x ∈ (T p).Z G (K p) s := by_contra fun hn => hx ⟨he,hn⟩
    filter_upwards [(continuous_fst.tendsto (p,x)).eventually (h.stay p),
      h.localTest p x hz] with v hv ht
    exact fun b => b.2 ⟨b.1,(hv v.2 b.1).mpr (ht b.1)⟩
  exact mem_of_superset (h.graph.isOpen_compl.mem_nhds he) (fun _ hn hz => hn hz.1)

theorem locally (p : P) :
    ∀ᶠ q in 𝓝 p, (T q).number G (K q) s = (T p).number G (K p) s :=
  ind_locally_constant (G := fun v => (T v).score G s)
    (B := fun v => (T v).Z G (K v) s) h.scores (fun _ => Set.inter_subset_left) h.zeros h.others p

theorem constant [PreconnectedSpace P] (p q : P) :
    (T p).number G (K p) s = (T q).number G (K q) s :=
  ind_constant (G := fun v => (T v).score G s)
    (B := fun v => (T v).Z G (K v) s) h.scores (fun _ => Set.inter_subset_left) h.zeros h.others p q

end Tracks

theorem Varies.tracks {β : P → I → ℝ} (h : Varies T)
    (hs : s ∈ C) (ok : ∀ p, (T p).Sound D.m η (β p) C)
    (ht : ∀ p, (T p).Tested G C s) : Tracks T G (fun _ => C) s := by
  refine ⟨h,fun _ => Eventually.of_forall fun _ _ _ => Iff.rfl,?_⟩
  intro p x hx
  have cf : ∀ a, Continuous (fun v : P × Mix A s => (T v.1).F G s v.2 a) :=
    fun a => (h.comp continuous_fst).corner G continuous_snd a
  have off : ∀ p x a, Esc G C s a = 0 → (T p).F G s x a = 0 := fun p => (ok p).off G
  filter_upwards [isolate h cf off hx (ht p) rfl] with v hv
  exact fun he => hv he ((ok v.1).positive hs he)

theorem Sound.isolated {R : Device I S} (h : R.Sound D.m η α C)
    (hs : s ∈ C) (ht : R.Tested G C s) :
    Isolated (R.score G s) (R.Z G C s) := by
  have tr : Tracks (fun _ : ℝ => R) G (fun _ => C) s :=
    (varies_const R).tracks (β := fun _ => α) hs (fun _ => h) (fun _ => ht)
  exact ⟨Set.inter_subset_left,R.closed _ _ _,tr.others.preimage
    ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)⟩

end Device
end

/-! Conditional evaluation under a fixed set of pure changes. Only
a singleton change can contribute a nontrivial density factor. -/
section
namespace Device
variable {T : Device I S} {m : S → I → ℝ} {k : I}

/-- Score increment for a change of branch. -/
def switchInc (T : Device I S) (G : Game A) (x : Mix A s) (k : I) (d : A s k) :
    I → S → ℝ := Function.update T.low k (T.inc G x k d)

theorem forced_mean (T : Device I S) (G : Game A) (x y : Mix A s)
    (f : I → S → ℝ) (u : I → ℝ)
    (hf : ∀ a, 0 < (joint y).mass a → ∀ i, T.inc G x i (a i) = f i)
    (hu : ∀ a, 0 < (joint y).mass a → ∀ i, (∏ j, T.density G x i j (a j)) = u i) :
    (joint y).mean (T.F G s x) =
      ∑ i, T.w i * u i * (transition G y).mean (f i) := by
  let g (i : I) (a : Joint A s) := (G.move s a).mean (f i)
  have he (a : Joint A s) (ha : 0 < (joint y).mass a) :
      T.F G s x a = ∑ i, T.w i * u i * g i a := by
    refine sum_congr rfl fun i _ => ?_
    rw [hu a ha,hf a ha,← mul_assoc]
  rw [(joint y).congr_support he,mean_linear (joint y) univ (fun i => T.w i * u i) g]
  exact sum_congr rfl fun i _ => congrArg (T.w i * u i * ·) (transition_mean y (f i)).symm

namespace Sound
variable (h : T.Sound m η α C)
include h

theorem plain {i : I} {d : A s i} (hx : G.Stays C x) (hd : chance G C x i d = 0) :
    T.inc G x i d = T.low i ∧ ∀ j, T.density G x j i d = 1 := by
  have he : T.risk G x i d ≤ 0 := ((G.response x i d).mono (h.ray i)).trans_eq hd
  constructor
  · funext t
    rw [inc,ramp_zero (half_pos T.pos) (he.trans (half_pos T.pos).le),interp_zero]
  intro j
  rw [density,h.normal hx,factor,ramp_zero T.pos (he.trans T.pos.le),interp_zero,div_one]

theorem joint_value (ex : G.MinimalExit C x a J q ρ) (multi : ∀ i, J ≠ {i}) :
    (joint (force x a J)).mean (T.F G s x) =
      ∑ i, T.w i * (transition G (force x a J)).mean (T.low i) := by
  have zero (z : Joint A s) (hz : 0 < (joint (force x a J)).mass z) (i : I) :
      chance G C x i (z i) = 0 := by
    have hi := action_of_pos hz i
    by_cases hm : i ∈ J
    · have he : z i = a i := by
        by_contra hn
        simp [force,hm,pointMass,hn] at hi
      have sub := singleton_subset_iff.mpr hm
      rw [he,chance_forced]
      exact hazard_zero (ex.stay {i} ⟨sub, fun hv => multi i (Subset.antisymm hv sub)⟩)
    exact chance_zero ex.base i _ (by simpa [force,hm] using hi)
  rw [forced_mean T G x (force x a J) T.low (fun _ => 1)
    (fun z hz i => (h.plain ex.base (zero z hz i)).1)
    (fun z hz i => prod_eq_one fun j _ => (h.plain ex.base (zero z hz j)).2 i)]
  simp only [mul_one]

theorem single_value (hx : G.Stays C x) (k : I) (d : A s k) :
    (play k x d).mean (T.F G s x) =
      ∑ i, T.w i * T.factor G x i k d *
        (G.response x k d).mean (T.switchInc G x k d i) := by
  let y := Function.update x k (pointMass d)
  have same (a : Joint A s) (ha : 0 < (joint y).mass a) (j : I) (hj : j ≠ k) :
      chance G C x j (a j) = 0 :=
    chance_zero hx j _ (by simpa [y,hj] using action_of_pos ha j)
  refine T.forced_mean G x y (T.switchInc G x k d) (fun i => T.factor G x i k d) ?_ ?_
  · intro a ha i
    by_cases hi : i = k
    · subst i
      rw [switchInc,Function.update_self,(supported_play (i := k) (x := x) (d := d) ha).1]
    rw [switchInc,Function.update_of_ne hi]
    exact (h.plain hx (same a ha _ hi)).1
  intro a ha i
  rw [← mul_prod_erase _ _ (mem_univ k)]
  have he : (∏ j ∈ univ.erase k, T.density G x i j (a j)) = 1 :=
    prod_eq_one fun j hj => (h.plain hx (same a ha j (mem_erase.mp hj).1)).2 i
  rw [he,mul_one,density,h.normal hx,div_one,(supported_play (i := k) (x := x) (d := d) ha).1]

end Sound
end Device
end

/-! A system of fixed contacts determines the auxiliary game at each
positive cutoff. Inactive recipients have weight zero in the test. -/
section
variable {m : S → I → ℝ} {M r g z : ℝ} {k : I}

/-- Account and score data generating auxiliary games at varying scales. -/
structure Scheme (I S : Type) where
  /-- Recorded constraints and weights. -/
  book : Account I S
  /-- Lower score assigned to each successor. -/
  low : I → S → ℝ
  /-- Upper score assigned to each successor. -/
  high : I → S → ℝ
  /-- Risk weights for departures. -/
  ray : I → S → ℝ
  /-- Coefficients in the aggregate loss tests. -/
  row : I → I → ℝ
  seed_nonneg : ∀ i, 0 ≤ book.seed i
  row_nonneg : ∀ k i, 0 ≤ row k i
  diagonal : ∀ i, row i i = book.seed i

namespace Scheme
variable (L : Scheme I S)

/-- Weight of a player at the chosen scale. -/
def costs (r : ℝ) (i : I) := if i ∈ L.book.members then L.book.weight r i else 0
/-- Relative price of a pair of players. -/
def price (r : ℝ) (k i : I) := L.row k i + L.book.extra r i

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem weight_pos (hr : 0 < r) (i : I) : 0 < L.book.weight r i :=
  add_pos_of_nonneg_of_pos (L.seed_nonneg i) (L.book.extra_pos hr i)

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem price_pos (hr : 0 < r) (k i : I) : 0 < L.price r k i :=
  add_pos_of_nonneg_of_pos (L.row_nonneg k i) (L.book.extra_pos hr i)

/-- Device at a positive scale. -/
def game (r : ℝ) (hr : 0 < r) : Device I S where
  r := r
  pos := hr
  low := L.low
  high := L.high
  ray := L.ray
  ratio i k := L.price r k i / L.book.weight r i
  positive i k := div_pos (L.price_pos hr k i) (L.weight_pos hr i)
  diag i := by
    have h : L.price r i i = L.book.weight r i := by rw [price,L.diagonal]; rfl
    rw [h,div_self (L.weight_pos hr i).ne']
  w := L.costs r

/-- Compatibility of the scheme with the current floors and covered states. -/
structure Correct (m : S → I → ℝ) (η : ℝ) (α : I → ℝ) (C : Finset S) : Prop where
  tight : ∀ i ∈ L.book.members, ∀ t ∈ C, m t i = α i + η
  vanish : ∀ i, ∀ t ∈ C, L.low i t = 0 ∧ L.high i t = 0 ∧ L.ray i t = 0
  ray : ∀ i t, outside L.book.root t ≤ L.ray i t ∧ L.ray i t ≤ outside C t
  floor : ∀ i t, m t i - (α i + η) ≤ L.low i t ∧ L.low i t ≤ L.high i t
  limits : ∀ i ∈ L.book.members, ∀ t, L.high i t ≤ (L.book.record i).high t ∧
    L.low i t ≤ (L.book.record i).low t ∧ L.ray i t ≤ outside (L.book.record i).scope t

variable {L}
omit [Fintype I] [Fintype S] in
theorem Correct.sound (h : L.Correct m η α C) (hr : 0 < r) :
    (L.game r hr).Sound m η α C := by
  refine ⟨?_,?_,h.vanish,fun i t => (h.ray i t).2,fun i t =>
    ⟨(h.floor i t).1,(h.floor i t).1.trans (h.floor i t).2⟩⟩
  · intro i
    change 0 ≤ L.costs r i
    unfold costs
    split
    · exact (L.weight_pos hr i).le
    exact le_rfl
  intro i hi
  exact h.tight i (by_contra fun hn => hi (ite_eq_right hn))

omit [Fintype I] [DecidableEq I] in
theorem Correct.base (h : L.Correct m η α C) (r : ℝ) (i : I) (hi : i ∈ L.book.members)
    (p : Law S) : (L.book.record i).Allows p r (p.mean (L.low i)) :=
  ⟨p.mono (fun t => (h.floor i t).2.trans (h.limits i hi t).1),
    fun _ => p.mono (fun t => (h.limits i hi t).2.1)⟩

theorem Correct.allows (h : L.Correct m η α C) (hr : 0 < r)
    (G : Game A) (x : Mix A s) (k : I) (d : A s k) :
    L.book.Allows (G.response x k d) r
      (fun i => (G.response x k d).mean ((L.game r hr).switchInc G x k d i)) := by
  intro i hi
  by_cases he : i = k
  · subst i
    simp only [Device.switchInc,Function.update_self]
    constructor
    · refine Law.mono _ fun t => ?_
      exact (interp_le (ramp_mem _ _) (h.floor k t).2 le_rfl).trans (h.limits k hi t).1
    intro low
    have lt : (L.game r hr).risk G x k d ≤ r/2 :=
      ((G.response x k d).mono (fun t => (h.limits k hi t).2.2)).trans low
    refine Law.mono _ fun t => ?_
    change interp (ramp (r/2) _) (L.low k t) (L.high k t) ≤ _
    rw [ramp_zero (half_pos hr) lt,interp_zero]
    exact (h.limits k hi t).2.1
  simp only [Device.switchInc,Function.update_of_ne he]
  exact h.base r i hi _

omit [Fintype S] in
theorem costs_sum (L : Scheme I S) (r : ℝ) (f : I → ℝ) :
    ∑ i, L.costs r i * f i = L.book.total r f := by
  rw [Account.total,← sum_subset (subset_univ L.book.members)
    (f := fun i => L.costs r i * f i) (fun i _ hi => by simp [costs,hi])]
  exact sum_congr rfl fun i hi => by simp [costs,hi]

omit [Fintype S] in
theorem factor_sum (L : Scheme I S) (hr : 0 < r) (k : I) (e : ℝ) (f : I → ℝ) :
    ∑ i, L.costs r i * interp e 1 ((L.game r hr).ratio i k) * f i =
    interp e (L.book.total r f) (∑ i ∈ L.book.members, L.price r k i * f i) := by
  rw [← sum_subset (subset_univ L.book.members)
    (f := fun i => L.costs r i * interp e 1 ((L.game r hr).ratio i k) * f i)
    (fun i _ hi => by simp [costs,hi])]
  simp only [Account.total,interp,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [costs,ite_eq_left hi]
  change L.book.weight r i * ((1-e)*1 + e*(L.price r k i / L.book.weight r i)) * f i = _
  have hn := (L.weight_pos hr i).ne'
  field_simp

end Scheme
end

end MathEconLib.GameTheory.Stochastic.Game.Nested
end
