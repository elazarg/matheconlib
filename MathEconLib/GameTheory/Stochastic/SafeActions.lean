/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.GameTheory.Stochastic.BlockExit
public import MathEconLib.GameTheory.Stochastic.Top.Tests

/-!
# Safe Actions

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MathEconLib.Probability

noncomputable section
namespace MathEconLib.GameTheory.Stochastic.Game
open Finset Filter Topology Discounted Occupation Index

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
variable {A : S → I → Type} [∀ s i, Fintype (A s i)]
variable {G : Game A} {s : S} {C H : Finset S} {η c b : ℝ} {D : G.Data}
    {w e : I → ℝ} {V : S → (I → ℝ) → ℝ} {x : Mix A s}
    {u : S → I → ℝ} {a : Joint A s} {J : Finset I} {q : ℝ} {ρ : Law S}

/-! An action that stays in the pending set can be included at positive
probability in a nearby product. Along a zero coordinate of a descent
direction such an action must be the player's unique prescribed action. -/
section
theorem Stays.mix_one (h : G.Stays H x) (a : Joint A s) (i : I)
    (hi : G.Stays H (Function.update x i (pointMass (a i)))) (n : ℕ) :
    G.Stays H (tremble x a {i} n) := by
  intro t ht
  by_contra hn
  have sp := tremble_split x a ∅ n i (notMem_empty _) (fun z => (G.move s z).mass t)
  have he (y : Mix A s) : tremble y a ∅ n = y := by funext j; simp [tremble]
  have zero {y : Mix A s} (hh : G.Stays H y) :
      (joint y).mean (fun z => (G.move s z).mass t) = 0 := by
    simpa only [hn, ↓reduceIte, transition, Law.mass] using hh.zero_exit t
  rw [he, he, force_one, zero h, zero hi, mul_zero, mul_zero, add_zero] at sp
  exact ht.ne' sp

theorem MinimalExit.changed (h : G.MinimalExit C x a J q ρ) (i : I) (hi : i ∈ J) :
    x i ≠ pointMass (a i) := by
  intro eq
  have hf : force x a (J.erase i) = force x a J := by
    funext j
    by_cases ne : j = i
    · subst j
      simp [force, eq, hi]
    simp [force, ne]
  have hs := h.stay _ (erase_ssubset hi)
  rw [hf] at hs
  obtain ⟨t, ht⟩ := ρ.some_mass
  exact (mul_pos h.positive ht).ne ((hs.zero_exit t).symm.trans (h.exit t))

namespace Block
variable (B : Block D η c V H C b w u)
include B

theorem unique_safe (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (down : Down D η V s w e) {i : I} (hi : e i = 0) {d : A s i}
    (hd : G.Stays H (Function.update x i (pointMass d))) : x i = pointMass d := by
  obtain ⟨z, _⟩ := (joint x).some_mass
  let a : Joint A s := Function.update z i d
  have eq : a i = d := Function.update_self _ _ _
  have stay' : G.Stays H (Function.update x i (pointMass (a i))) := by rwa [eq]
  obtain ⟨n, pn, sn⟩ := ((eventually_gt_atTop 0).and
    (B.near_safe hx stay a {i})).exists
  have ad : G.Admits D.m w (3 * η) H (tremble x a {i} n) :=
    ⟨stay.mix_one a i stay' n, sn⟩
  have hp : 0 < (tremble x a {i} n i).mass d := by
    simpa [tremble, eq] using blend_pos (x i) (a i) n
  have hm := B.region.zero_coordinate hs ⟨B.close hs ad, ad.2⟩ down i hi d hp
  simp only [tremble, mem_singleton, ↓reduceIte, eq, blend, pointMass,Law.mass_mk, mul_one] at hm
  have pn' : 0 < (n : ℝ) := by exact_mod_cast pn
  field_simp at hm
  exact law_one (mul_left_cancel₀ pn'.ne' (show (n:ℝ) * (x i).mass d = (n:ℝ) * 1 by linarith))

theorem nonsingleton_unchanged (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (down : Down D η V s w e) (ex : G.MinimalExit C x a J q ρ)
    {i : I} (hi : e i = 0) (different : J ≠ {i}) : i ∉ J := by
  intro hJ
  have sub : ({i} : Finset I) ⊂ J :=
    ⟨singleton_subset_iff.mpr hJ, fun he =>
      different (Subset.antisymm he (singleton_subset_iff.mpr hJ))⟩
  have st := (ex.stay _ sub).mono B.sub
  rw [force_one] at st
  exact ex.changed i hJ (B.unique_safe hs hx stay down hi st)

theorem stay_pure (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (down : Down D η V s w e) {i : I} (hi : e i = 0) :
    ∃ d : A s i, x i = pointMass d ∧
      ∀ z, z ≠ d → G.ordinary s D.m x i z < w i + η := by
  obtain ⟨d,hd⟩ := (x i).some_mass
  have he := law_one (B.region.zero_coordinate hs (B.safe hs hx stay) down i hi d hd)
  refine ⟨d, he, fun z hz => B.strict_cap hx stay i z ?_⟩
  intro st
  have eq := he.symm.trans (B.unique_safe hs hx stay down hi st)
  have h1 := congrArg (fun p : Law (A s i) => p.mass z) eq
  simp [pointMass,Law.mass_mk, hz] at h1

end Block
end

/-! A signed-game boundary argument. At a lower face the only action
that can attain the one-stage minmax in a nearby product is the player's
unique safe action. This gives the sign of the departing distribution,
without any sign assumption on the actual rewards. -/
section
namespace Block
variable (B : Block D η c V H C b w u)
include B

theorem floor_direction (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (down : Down D η V s w e) (ex : G.MinimalExit C x a J q ρ)
    (i : I) (hw : w i = D.lo η s i) (different : J ≠ {i}) :
    0 ≤ ρ.mean (offset w u i) := by
  have hi : e i = 0 := down.tangent i fun mem => (Morse.mem_free.mp mem).1.ne hw.symm
  have unchanged := B.nonsingleton_unchanged hs hx stay down ex hi different
  obtain ⟨d,hd,hstrict⟩ := B.stay_pure hs hx stay down hi
  have val : w i + η = D.m s i := by rw [hw, Data.lo, sub_add_cancel]
  have near : ∀ᶠ n in atTop, ∀ z, z ≠ d →
      G.ordinary s D.m (tremble x a J n) i z < D.m s i := by
    refine eventually_all.mpr fun z => ?_
    by_cases hz : z = d
    · exact Eventually.of_forall fun _ h => (h hz).elim
    have lim := ((continuous_play_mean i
      (fun a : Joint A s => (G.move s a).mean (fun t => D.m t i)) z).tendsto x).comp
      (tremble_limit x a J)
    filter_upwards [lim.eventually (gt_mem_nhds ((hstrict z hz).trans_eq val))] with n hn _
    exact hn
  obtain ⟨n, sn⟩ := near.exists
  let y := tremble x a J n
  obtain ⟨z, hz⟩ := (D.recur s i).2 y
  have re : z = d := by_contra fun he => (sn z he).not_ge hz
  subst z
  have hm : D.m s i ≤ (transition G y).mean (fun t => D.m t i) := by
    have eq : y i = pointMass d := by simp [y, tremble, unchanged, hd]
    rw [transition_mean, disintegrate i, eq, pointMass_mean]
    exact hz
  have same (t : S) (ht : t ∈ C) : D.m t i = D.m s i := by
    have eq := hw.symm.trans (B.shared_floor hs i hw t ht)
    unfold Data.lo at eq
    linarith
  have av := (ex.scale n).average (f := fun t => D.m t i) same
  have hp := ex.positive
  have pq : 0 < (1/((n:ℝ)+1))^J.card * q := by positivity
  have lower : 0 ≤ ρ.mean (fun t => D.m t i - D.m s i) := by
    rw [av] at hm
    exact nonneg_of_mul_nonneg_right (by linarith only [hm]) pq
  refine lower.trans (ρ.mono fun t => ?_)
  unfold offset
  linarith only [val, ((B.inputs.box B.land.small.1.le t) i).1]

/-- Every indifferent unilateral exit and every minimal simultaneous
exit would give a feasible direction of strictly negative derivative. -/
theorem exclusion (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (down : Down D η V s w e) (ex : G.MinimalExit C x a J q ρ)
    (neutral : ∀ i, J = {i} → ρ.mean (offset w u i) = 0) : False := by
  apply (B.sign hs hx stay ex neutral).not_ge
  apply down.stat
  intro i
  constructor
  · intro hw
    by_cases eq : J = {i}
    · exact (neutral i eq).ge
    exact B.floor_direction hs hx stay down ex i hw eq
  intro hw
  refine (ρ.mono (g := fun _ => 0) ?_).trans_eq (ρ.const _)
  intro t
  change u t i - w i ≤ 0
  rw [hw]
  exact sub_nonpos.mpr (((B.inputs.box B.land.small.1.le t) i).2)

theorem no_joint_exit (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (down : Down D η V s w e) (ex : G.MinimalExit C x a J q ρ) (size : 1 < J.card) : False := by
  refine B.exclusion hs hx stay down ex fun i eq => ?_
  simp [eq] at size

end Block
end

/-! No unilateral indifference on exit. The whole best-response
rectangle stays inside the block, including simultaneous changes
to actions outside the original supports. -/
section
theorem exit_of_not_stays (h : ¬ G.Stays C x) : ∃ q ρ, 0 < q ∧ G.Exit C x q ρ := by
  have hp : 0 < Top.hazard G C x := by
    unfold Stays at h
    push Not at h
    obtain ⟨t, ht, out⟩ := h
    have le := single_le_sum (f := fun v => (transition G x).mass v * Top.outside C v)
      (fun v _ => mul_nonneg ((transition G x).pos v) (show 0 ≤ Top.outside C v by
        unfold Top.outside; split <;> norm_num)) (mem_univ t)
    exact lt_of_lt_of_le (by simpa [Top.outside, out] using ht) le
  obtain ⟨π, hπ⟩ := Top.conditioned x hp
  exact ⟨_, π, hp, hπ⟩

theorem Stays.force_empty (h : G.Stays C x) (a : Joint A s) : G.Stays C (force x a ∅) := by
  have eq : force x a ∅ = x := by funext j; simp [force]
  exact eq.symm ▸ h

theorem Stays.minimal (h : G.Stays C x) (hJ : ¬ G.Stays C (force x a J)) :
    ∃ K ⊆ J, ∃ q ρ, G.MinimalExit C x a K q ρ := by
  classical
  let L := J.powerset.filter fun K => ¬ G.Stays C (force x a K)
  have he : J ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hJ⟩
  obtain ⟨K,hK,hm⟩ := exists_min_image L card ⟨J, he⟩
  obtain ⟨hk, out⟩ := mem_filter.mp hK
  have sub := mem_powerset.mp hk
  obtain ⟨q, π, pq, ex⟩ := exit_of_not_stays out
  have ne : K.Nonempty := nonempty_iff_ne_empty.mpr fun eq => out (eq.symm ▸ h.force_empty a)
  refine ⟨K, sub, q, π, ne, pq, ex, ?_⟩
  intro M ht
  by_contra he'
  have mem : M ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (ht.1.trans sub), he'⟩
  exact (card_lt_card ht).not_ge (hm M mem)

open Classical in
/-- Pure choices that keep the next state inside the indicated set. -/
def allowed (G : Game A) (H : Finset S) (x : Mix A s) (i : I) : Finset (A s i) :=
  univ.filter fun d => G.Stays H (Function.update x i (pointMass d))

open Classical in
theorem mem_allowed (i : I) (d : A s i) :
    d ∈ G.allowed H x i ↔ G.Stays H (Function.update x i (pointMass d)) :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem Stays.allowed (stay : G.Stays H x) : x ∈ rectangle (G.allowed H x) := by
  intro i d hd
  refine (mem_allowed _ _).mpr ?_
  intro t ht
  by_contra hn
  have hz := stay.zero_entry i d hd t
  simp only [kernel, hn, ↓reduceIte] at hz
  exact ht.ne' hz

theorem Stays.constant (stay : G.Stays H x) (hu : ∀ t ∈ H, u t = w) :
    G.output u x = w := by
  funext i
  exact ((transition G x).congr_support (f := fun t => u t i) (g := fun _ => w i)
    (fun t ht => by rw [hu t (stay t ht)])).trans ((transition G x).const _)

theorem score_eq (hu : ∀ t ∈ H, u t = w) {i : I} {d : A s i}
    (h : d ∈ G.allowed H x i) : G.ordinary s u x i d = w i := by
  rw [ordinary, ← response_mean]
  exact congrFun (((mem_allowed i d).mp h).constant hu) i

namespace Block
variable (B : Block D η c V H C b w u)
include B

theorem best_stays (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (down : Down D η V s w e) {i : I} {d : A s i}
    (best : ∀ z, G.ordinary s u x i z ≤ G.ordinary s u x i d) :
    G.Stays C (Function.update x i (pointMass d)) := by
  obtain ⟨z, pz⟩ := (x i).some_mass
  have vw := score_eq B.fixed (stay.allowed i z pz)
  have hd : G.ordinary s u x i d = w i :=
    le_antisymm ((hx i z pz d).trans_eq vw) (vw.ge.trans (best z))
  by_contra out
  obtain ⟨p,π,hp,ex⟩ := exit_of_not_stays out
  obtain ⟨a₀,_⟩ := (joint x).some_mass
  let a := Function.update a₀ i d
  have eq : force x a {i} = Function.update x i (pointMass d) := by
    rw [force_one, show a i = d from Function.update_self _ _ _]
  have h : G.MinimalExit C x a {i} p π := by
    refine ⟨singleton_nonempty _, hp, by rwa [eq], fun K hk => ?_⟩
    rw [show K = ∅ from card_eq_zero.mp (by simpa using card_lt_card hk)]
    exact (B.safe hs hx stay).1.force_empty a
  apply B.exclusion hs hx stay down h
  intro j hj
  have ej := singleton_inj.mp hj
  subst j
  have av := ex.average (f := fun t => u t i) (k := w i)
    (fun t ht => by rw [B.fixed t (B.sub ht)])
  rw [ordinary, ← response_mean] at hd
  have zero : p * π.mean (offset w u i) = 0 := by
    change (G.response x i d).mean (fun t => u t i) = w i + p * π.mean (offset w u i) at av
    linarith only [av, hd]
  exact (mul_eq_zero.mp zero).resolve_left hp.ne'

theorem best_set (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (down : Down D η V s w e) (i : I) (d : A s i) :
    d ∈ G.allowed H x i ↔ ∀ z, G.ordinary s u x i z ≤ G.ordinary s u x i d := by
  refine ⟨fun hd z => ?_, fun h => (mem_allowed i d).mpr
    ((B.best_stays hs hx stay down h).mono B.sub)⟩
  rw [score_eq B.fixed hd]
  exact (G.no_improvement hx i z).trans_eq (congrFun (stay.constant B.fixed) i)

theorem corners (hs : s ∈ C) (hx : x ∈ eqSet (G.ordinary s u)) (stay : G.Stays H x)
    (down : Down D η V s w e) (a : Joint A s) (ha : ∀ i, a i ∈ G.allowed H x i)
    (t : S) (ht : 0 < (G.move s a).mass t) : t ∈ C := by
  have st := (B.safe hs hx stay).1
  by_contra nt
  have dep : ¬ G.Stays C (force x a univ) := by
    intro hz
    refine nt (hz t (reachable ?_ ht))
    rw [joint_mass]
    exact prod_pos fun i _ => by simp [force, pointMass]
  obtain ⟨J, _, q, π, ex⟩ := st.minimal dep
  refine B.exclusion hs hx stay down ex ?_
  intro i hi
  subst J
  have law := ex.exit
  rw [force_one] at law
  have safe := B.best_stays hs hx stay down ((B.best_set hs hx stay down i _).mp (ha i))
  obtain ⟨v,pv⟩ := π.some_mass
  exact False.elim ((mul_pos ex.positive pv).ne ((safe.zero_exit v).symm.trans (law v)))

end Block
end

end MathEconLib.GameTheory.Stochastic.Game
end
