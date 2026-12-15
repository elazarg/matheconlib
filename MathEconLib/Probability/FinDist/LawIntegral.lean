/-
Copyright (c) 2026 Yannik Ole Schiffner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannik Ole Schiffner
-/
module

public import MathEconLib.ForMathlib.Analysis.CalculusImports
public import MathEconLib.Probability.FinDist.Law

/-!
# Integrating a finite expectation

Adapted for MathEconLib from [Schiffner (2026)](https://doi.org/10.5281/zenodo.25130585).
-/

@[expose] public section

open MeasureTheory Finset
namespace MathEconLib.Probability
namespace Law
variable {T X : Type} [Fintype T] [MeasurableSpace X] {μ : Measure X}
variable (p : Law T) {f : T → X → ℝ}

theorem integrable_mean (hf : ∀ t, Integrable (f t) μ) :
    Integrable (fun z => p.mean fun t => f t z) μ :=
  integrable_finsetSum univ (f := fun t z => p.mass t * f t z)
    (fun t _ => (hf t).const_mul _)

theorem integral_mean (hf : ∀ t, Integrable (f t) μ) :
    (∫ z, p.mean (fun t => f t z) ∂μ) = p.mean (fun t => ∫ z, f t z ∂μ) := by
  unfold mean
  rw [integral_finsetSum _ (f := fun t z => p.mass t * f t z)
    (fun t _ => (hf t).const_mul _)]
  simp only [integral_const_mul]
end Law

end MathEconLib.Probability
