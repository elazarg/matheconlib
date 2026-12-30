/-
Copyright (c) 2026 MathEconLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MathEconLib contributors
-/
module

public import MathEconLib.VanishingSignals.Public
public import MathEconLib.ForMathlib.MeasureTheory.UniformPushforward

/-!
# A public profile held fixed while physical realizations change

Uniform approximation of the physical map controls all deviations at
once. The public lottery and the response plan are fixed on the space of
labels. Only measurability of the response plan is required.
-/

@[expose] public section

open Set Function MeasureTheory Topology Filter

noncomputable section

namespace MathEconLib.VanishingSignals

namespace PublicModel

variable {X C K Y : Type*} [MetricSpace X] [MetricSpace C] [CompactSpace X] [CompactSpace C]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C] [BorelSpace C]
    [MeasurableSpace K] [MeasurableSpace Y]

/-- The physical move and mark induced by a particular profile. -/
def markedLaw (q : K → X) (ρ : ProbabilityMeasure K) (s : K → C) :=
  ρ.map fun a ↦ (q a, s a)

/-- Test the specified profile at all observations. -/
def Plays (G : PublicModel X C) (q : K → X) (ρ : ProbabilityMeasure K) (s : K → C) (ε : ℝ) :=
  Measurable s ∧ ρ.map s ∈ G.feasible ∧ ∀ a, G.loss (markedLaw q ρ s) (q a, s a) ≤ ε

variable {G : PublicModel X C} {q : K → X} {ρ : ProbabilityMeasure K} {s : K → C}
    {μ : ProbabilityMeasure (X × C)} {ε : ℝ}

omit [MetricSpace X] [MetricSpace C] [CompactSpace X] [CompactSpace C] [BorelSpace X]
  [BorelSpace C] in
theorem mark_marginal (hq : Measurable q) (hs : Measurable s) (ρ : ProbabilityMeasure K) :
    (markedLaw q ρ s).map Prod.snd = ρ.map s := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [markedLaw, ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_snd
    (hq.prodMk hs)]
  rfl

theorem implements_iff_plays (hq : Measurable q) :
    G.Implements q μ ε ↔ ∃ ρ s, G.Plays q ρ s ε ∧ markedLaw q ρ s = μ := by
  constructor
  · rintro ⟨hm, ν, t, ht, rfl, hl⟩
    exact ⟨ν, t, ⟨ht, (mark_marginal hq ht ν) ▸ hm, hl⟩, rfl⟩
  rintro ⟨ν, t, ⟨ht, hm, hl⟩, rfl⟩
  exact ⟨by rwa [mark_marginal hq ht], ν, t, ht, rfl, hl⟩

omit [MetricSpace X] [MetricSpace C] [CompactSpace X] [CompactSpace C] [BorelSpace X]
  [BorelSpace C] in
theorem marked_reindex (e : K ≃ᵐ Y) {p : Y → X} (hp : Measurable p)
    (hs : Measurable s) (ρ : ProbabilityMeasure K) :
    markedLaw p (ρ.map e) (s ∘ e.symm) = markedLaw (p ∘ e) ρ s := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [markedLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (hp.prodMk (hs.comp e.symm.measurable)) e.measurable]
  simp [comp_def]

theorem plays_reindex (e : K ≃ᵐ Y) {p : Y → X} (hp : Measurable p) (hs : Measurable s) :
    G.Plays p (ρ.map e) (s ∘ e.symm) ε ↔ G.Plays (p ∘ e) ρ s ε := by
  have hm : (ρ.map e).map (s ∘ e.symm) = ρ.map s := by
    rw [← mark_marginal hp (hs.comp e.symm.measurable), marked_reindex e hp hs,
      mark_marginal (hp.comp e.measurable) hs]
  simp only [Plays, hm, marked_reindex e hp hs, hs, hs.comp e.symm.measurable, true_and]
  exact and_congr Iff.rfl (e.surjective.forall.trans (forall_congr' fun a ↦ by simp))

variable {J : Type*} {l : Filter J} {p : J → K → X}

theorem tendsto_markedLaw (hp : ∀ j, Measurable (p j)) (hq : Measurable q)
    (ht : TendstoUniformly p q l) (ρ : ProbabilityMeasure K) (hs : Measurable s) :
    Tendsto (fun j ↦ markedLaw (p j) ρ s) l (𝓝 (markedLaw q ρ s)) := by
  apply tendsto_map_of_tendstoUniformly (μ := fun _ ↦ ρ) (fun j ↦ (hp j).prodMk hs)
    (hq.prodMk hs) _ tendsto_const_nhds
  refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp ht ε hε] with j hj a
  simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hj a

/-- Exact optimality is equivalent to eventual optimality at every
positive tolerance. The same plan is used after every rescaling. -/
theorem plays_iff_limit [l.NeBot] (hp : ∀ j, Measurable (p j)) (hq : Measurable q)
    (ht : TendstoUniformly p q l) :
    G.Plays q ρ s 0 ↔ ∀ ε > 0, ∀ᶠ j in l, G.Plays (p j) ρ s ε := by
  constructor
  · rintro ⟨hs, hm, he⟩ ε hε
    obtain ⟨U, hu, V, hv, hsub⟩ := mem_nhds_prod_iff.mp
      (G.loss_near (markedLaw q ρ s) hε)
    have hv' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ ∈ V :=
      (eventually_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds hv)
    obtain ⟨δ, hδ, hd⟩ := hv'.exists
    filter_upwards [(tendsto_markedLaw hp hq ht ρ hs).eventually hu,
      Metric.tendstoUniformly_iff.mp ht δ hδ] with j hj ha
    refine ⟨hs, hm, fun a ↦ ?_⟩
    exact hsub (show (markedLaw (p j) ρ s, δ) ∈ U ×ˢ V from ⟨hj, hd⟩)
      (q a, s a) (p j a, s a) (he a) (by simpa [Prod.dist_eq] using (ha a).le)
  intro h
  obtain ⟨_, hs, hm, _⟩ := (h 1 one_pos).exists
  refine ⟨hs, hm, fun a ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  rw [zero_add]
  apply le_of_tendsto ((G.continuous.tendsto (markedLaw q ρ s, q a, s a)).comp
    ((tendsto_markedLaw hp hq ht ρ hs).prodMk_nhds
      ((ht.tendsto_at a).prodMk_nhds tendsto_const_nhds)))
  exact (h ε hε).mono fun i hi ↦ hi.2.2 a

/-- With message-independent incentives the tolerance stays zero at
every scale, even without a convergence assumption. -/
theorem Plays.at_scale (h : G.Plays q ρ s 0) (hg : G.MessageIndependent)
    (hq : Measurable q) {r : K → X} (hr : Measurable r) : G.Plays r ρ s 0 := by
  refine ⟨h.1, h.2.1, fun a ↦ ?_⟩
  have he : (markedLaw r ρ s).map Prod.snd = (markedLaw q ρ s).map Prod.snd := by
    rw [mark_marginal hr h.1, mark_marginal hq h.1]
  exact (hg _ _ he (r a, s a) (q a, s a) rfl).trans_le (h.2.2 a)

end PublicModel

end MathEconLib.VanishingSignals
