module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! Mathematical definitions used by the proof modules. -/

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

/-- The shifted inverse exists and is positive on a whole real half-line. -/
def IsResolventPositive (j : F →ₗᵢ[ℝ] E) (A : Submodule ℂ (E × E)) : Prop :=
  ∃ a₀ : ℝ, ∀ a : ℝ, a₀ < a →
    ∃ R : E →L[ℂ] E, IsResolvent A (a : ℂ) R ∧ PreservesRealCone j R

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


end CyclicityPalo

namespace CyclicityBinomial

/-- The symmetric binomial row. The formula and support theorems identify it with the manuscript's signed index. -/
noncomputable def weight (n : ℕ) (j : ℤ) : ℝ := ((2 * n).choose (n + j.natAbs) : ℝ) / 4 ^ n

end CyclicityBinomial
