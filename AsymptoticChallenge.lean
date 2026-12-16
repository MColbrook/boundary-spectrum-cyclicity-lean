module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# Asymptotic behaviour of positive semigroups

The graph spectrum, complex Banach lattice and semigroup definitions are
reproduced here from `PaperDefinitions` so that this Challenge imports only
Mathlib. Their bodies agree with the definitions used by the Solution.
No proof module imports this file.
-/

namespace CyclicityPalo

universe u v

section Relations

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Inverting the shifted relation gives the graph of the bounded operator `R`. -/
def IsResolvent (A : Submodule ℂ (E × E)) (z : ℂ) (R : E →L[ℂ] E) : Prop :=
  ∀ x y : E, (x, y) ∈ A ↔ R (z • x - y) = x

def relationResolventSet (A : Submodule ℂ (E × E)) : Set ℂ :=
  {z | ∃ R : E →L[ℂ] E, IsResolvent A z R}

def relationSpectrum (A : Submodule ℂ (E × E)) : Set ℂ :=
  (relationResolventSet A)ᶜ

end Relations

section Complexification

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]

/-- The real-linear isometry `j` identifies `F` with the real part of `E`.
The lattice modulus of `j u + i • j v` is the least upper bound in `F` of
its rotated real parts. Its real-lattice norm is the given complex norm. -/
structure IsLatticeComplexification (j : F →ₗᵢ[ℝ] E) : Prop where
  unique_parts : ∀ x : E, ∃! p : F × F, x = j p.1 + Complex.I • j p.2
  modulus_norm : ∀ u v : F, ∃ m : F,
    IsLUB (Set.range (fun θ : ℝ => Real.cos θ • u + Real.sin θ • v)) m ∧
      ‖j u + Complex.I • j v‖ = ‖m‖

/-- A complex-linear operator maps each element of the embedded positive cone
to an element of that cone. -/
def PreservesRealCone (j : F →ₗᵢ[ℝ] E) (R : E →L[ℂ] E) : Prop :=
  ∀ u : F, 0 ≤ u → ∃ v : F, 0 ≤ v ∧ R (j u) = j v

end Complexification


section Semigroups

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]

/-- Only times in [0, ∞) occur in the semigroup laws, positivity, and strong
continuity. The values assigned to negative times do not affect this predicate. -/
structure IsPositiveC0Semigroup (j : F →ₗᵢ[ℝ] E) (T : ℝ → E →L[ℂ] E) : Prop where
  zero_time : T 0 = ContinuousLinearMap.id ℂ E
  add_time : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t)
  strong_continuity : ∀ x : E, ContinuousOn (fun t : ℝ => T t x) (Set.Ici 0)
  positive : ∀ t : ℝ, 0 ≤ t → PreservesRealCone j (T t)

/-- The graph contains precisely the pairs consisting of an initial vector
and its orbit's strong right derivative at zero. -/
def IsGeneratorGraph (T : ℝ → E →L[ℂ] E) (A : Submodule ℂ (E × E)) : Prop :=
  ∀ x y : E, (x, y) ∈ A ↔ HasDerivWithinAt (fun t : ℝ => T t x) y (Set.Ici 0) 0

end Semigroups

open Set

/-- Theorem 4.4. With spectral bound zero, right norm continuity at one
positive time rules out nonzero imaginary spectrum. If zero is isolated,
the semigroup splits into an exponentially stable part and a part whose
generator has spectrum exactly {0}. -/
theorem positiveC0Semigroup_asymptotics
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F] [CompleteSpace F]
    (j : F →ₗᵢ[ℝ] E) (hLattice : IsLatticeComplexification j)
    (T : ℝ → E →L[ℂ] E) (hT : IsPositiveC0Semigroup j T)
    (A : Submodule ℂ (E × E)) (hA : IsGeneratorGraph T A)
    (hs : IsLUB (Complex.re '' relationSpectrum A) 0)
    (hc : ∃ t₀ : ℝ, 0 < t₀ ∧ ContinuousWithinAt T (Ici t₀) t₀) :
    (relationSpectrum A ∩ {z : ℂ | z.re = 0} = {(0 : ℂ)}) ∧
    ((∃ r : ℝ, 0 < r ∧ ∀ z ∈ relationSpectrum A, ‖z‖ < r → z = 0) →
      ∃ E₁ E₂ : Submodule ℂ E, IsClosed (E₁ : Set E) ∧ IsClosed (E₂ : Set E) ∧
        IsCompl E₁ E₂ ∧
        (∀ t : ℝ, 0 ≤ t → Set.MapsTo (T t) E₁ E₁ ∧ Set.MapsTo (T t) E₂ E₂) ∧
        (∃ M ε : ℝ, 1 ≤ M ∧ 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → ∀ x ∈ E₁,
          ‖T t x‖ ≤ M * Real.exp (-ε * t) * ‖x‖) ∧
        ∃ (U : ℝ → E₂ →L[ℂ] E₂) (A₂ : Submodule ℂ (E₂ × E₂)),
          (∀ t : ℝ, 0 ≤ t → ∀ x : E₂, (U t x : E) = T t x) ∧
          IsGeneratorGraph U A₂ ∧ relationSpectrum A₂ = {0}) := by
  sorry

end CyclicityPalo
