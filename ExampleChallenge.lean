module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Normed.Operator.NormedSpace

@[expose] public section

namespace CyclicityExamples

open Set Filter MeasureTheory
open scoped unitInterval Topology ComplexOrder

set_option synthInstance.maxSize 512
set_option maxSynthPendingDepth 64
set_option synthInstance.maxHeartbeats 1000000

abbrev CircleOfAngles := AddCircle (2 * Real.pi)
instance circleOfAnglesPeriodPos : Fact (0 < 2 * Real.pi) := ⟨mul_pos zero_lt_two Real.pi_pos⟩
abbrev ProductFunctions := C(CircleOfAngles, C(unitInterval, ℂ))

/-- The example of §4, with both actions specified by their values, the strong derivative
in the uniform norm, and the complete spectrum and resolvent conclusions. -/
def VolterraExampleStatement : Prop :=
  ∃ (T : ℝ → ProductFunctions →L[ℂ] ProductFunctions)
    (V : ProductFunctions →L[ℂ] ProductFunctions)
    (A : Submodule ℂ (ProductFunctions × ProductFunctions))
    (R : ℂ → ProductFunctions →L[ℂ] ProductFunctions) (e : ℤ → ProductFunctions),
    (∀ t f θ x, T t f θ x = f (θ + (t : CircleOfAngles)) x) ∧
    (∀ f θ (x : unitInterval), V f θ x =
      ∫ t : ℝ in 0..(x:ℝ), f θ (Set.projIcc 0 1 zero_le_one t)) ∧
    (∀ f g, (f,g) ∈ A ↔ HasDerivWithinAt (fun t => T t f) (g - V f) (Ici 0) 0) ∧
    (∀ z : ℂ, (∃ S : ProductFunctions →L[ℂ] ProductFunctions,
      ∀ f g, (f,g) ∈ A ↔ S (z • f-g) = f) ↔ z ∉ range (fun n : ℤ => (n:ℂ)*Complex.I)) ∧
    (∀ z ∉ range (fun n : ℤ => (n:ℂ)*Complex.I), ∀ f g, (f,g) ∈ A ↔ R z (z • f-g) = f) ∧
    (∀ (z : ℂ) (f : ProductFunctions), (f,z • f) ∈ A → f = 0) ∧
    (∀ n θ x, e n θ x = fourier n θ) ∧
    (∀ z ∉ range (fun n : ℤ => (n:ℂ)*Complex.I), ∀ n θ (x : unitInterval),
      R z (e n) θ x = fourier n θ * ((z-(n:ℂ)*Complex.I)⁻¹ *
        Complex.exp ((x:ℝ) / (z-(n:ℂ)*Complex.I)))) ∧
    (∀ n : ℤ, (∀ᶠ z : ℂ in 𝓝[≠] ((n:ℂ)*Complex.I), AnalyticAt ℂ R z) ∧
      ¬ MeromorphicAt R ((n:ℂ)*Complex.I)) ∧
    (∀ a : ℝ, 0 < a → ‖(a:ℂ) • R (a:ℂ)‖ = Real.exp (1/a)) ∧
    (∀ n : ℕ, ‖V^n‖ = 1/n.factorial) ∧
    (∃ Q : ℂ → ProductFunctions →L[ℂ] ProductFunctions,
      (∀ z f θ, Q z f θ = (1-Complex.exp (-z*((2*Real.pi:ℝ):ℂ)))⁻¹ •
        ∫ t : ℝ in 0..(2*Real.pi), Complex.exp (-z*(t:ℂ)) • f (θ+(t:CircleOfAngles))) ∧
      (∀ z ∉ range (fun n : ℤ => (n:ℂ)*Complex.I), Commute V (Q z) ∧
        R z = Q z * Ring.inverse (1 - V * Q z) ∧
        HasSum (fun m : ℕ => Q z ^ (m+1) * V^m) (R z))) ∧
    (∀ a : ℝ, 0 < a → ∀ f : ProductFunctions, (∀ θ x, 0 ≤ f θ x) → ∀ θ x, 0 ≤ R (a:ℂ) f θ x) ∧
    (let S (t : ℝ) := NormedSpace.exp ((t:ℂ) • V) * T t
     S 0 = ContinuousLinearMap.id ℂ ProductFunctions ∧
     (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s+t) = (S s).comp (S t)) ∧
     (∀ f, ContinuousOn (fun t : ℝ => S t f) (Ici 0)) ∧
     (∀ t : ℝ, 0 ≤ t → ∀ f : ProductFunctions, (∀ θ x, 0 ≤ f θ x) → ∀ θ x, 0 ≤ S t f θ x) ∧
     (∀ f g, (f,g) ∈ A ↔ HasDerivWithinAt (fun t => S t f) g (Ici 0) 0))

/-- Rotations with the Volterra perturbation, manuscript lines 602–639. -/
theorem rotations_with_volterra_perturbation : VolterraExampleStatement := by
  sorry

end CyclicityExamples
