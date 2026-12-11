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
# Boundary cyclicity for resolvent-positive linear relations

AI-authored challenge statements for Theorem 1.1 and its positive semigroup
specialization. Both theorems below are open proof targets.

The real Banach lattice is `F`. Its complexification is described on the
given complex Banach space `E` by real and imaginary parts and by the
canonical lattice modulus. No spectral or resolvent facts enter that description.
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

/-- The shifted inverse exists and is positive on a whole real half-line. -/
def IsResolventPositive (j : F →ₗᵢ[ℝ] E) (A : Submodule ℂ (E × E)) : Prop :=
  ∃ a₀ : ℝ, ∀ a : ℝ, a₀ < a →
    ∃ R : E →L[ℂ] E, IsResolvent A (a : ℂ) R ∧ PreservesRealCone j R

end Complexification

/-- **Open challenge.** The real parts of the spectrum have a finite least
upper bound. It belongs to the spectrum and its boundary line is additively cyclic. -/
theorem resolventPositive_boundaryCyclicity
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F] [CompleteSpace F]
    (j : F →ₗᵢ[ℝ] E) (hLattice : IsLatticeComplexification j)
    (A : Submodule ℂ (E × E)) (hPositive : IsResolventPositive j A)
    (hSpectrum : (relationSpectrum A).Nonempty) :
    ∃ s : ℝ, IsLUB (Complex.re '' relationSpectrum A) s ∧
      (s : ℂ) ∈ relationSpectrum A ∧
      ∀ β : ℝ, (s : ℂ) + (β : ℂ) * Complex.I ∈ relationSpectrum A →
        ∀ k : ℤ, (s : ℂ) + Complex.ofReal ((k : ℝ) * β) * Complex.I ∈ relationSpectrum A := by
  sorry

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

/-- **Open challenge.** The generator of a positive strongly continuous
semigroup with nonempty spectrum has additively cyclic boundary spectrum. -/
theorem positiveC0Semigroup_boundaryCyclicity
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F] [CompleteSpace F]
    (j : F →ₗᵢ[ℝ] E) (hLattice : IsLatticeComplexification j)
    (T : ℝ → E →L[ℂ] E) (hSemigroup : IsPositiveC0Semigroup j T)
    (A : Submodule ℂ (E × E)) (hGenerator : IsGeneratorGraph T A)
    (hSpectrum : (relationSpectrum A).Nonempty) :
    ∃ s : ℝ, IsLUB (Complex.re '' relationSpectrum A) s ∧
      (s : ℂ) ∈ relationSpectrum A ∧
      ∀ β : ℝ, (s : ℂ) + (β : ℂ) * Complex.I ∈ relationSpectrum A →
        ∀ k : ℤ, (s : ℂ) + Complex.ofReal ((k : ℝ) * β) * Complex.I ∈ relationSpectrum A := by
  sorry

end CyclicityPalo

namespace CyclicityBinomial

/-- The symmetric binomial row. The formula and support theorems identify it with the manuscript's signed index. -/
noncomputable def weight (n : ℕ) (j : ℤ) : ℝ := ((2 * n).choose (n + j.natAbs) : ℝ) / 4 ^ n

end CyclicityBinomial

open Filter Topology CyclicityPalo
open scoped BigOperators

namespace CyclicityVerified

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A : Submodule ℂ (E × E)} {z w : ℂ} {R S : E →L[ℂ] E}

/-- Definition of the inverse relation. -/
theorem resolvent_unique (hR : IsResolvent A w R) (hS : IsResolvent A w S) : R = S := by
  sorry

/-- Equation (2.1), invertibility criterion. -/
theorem factorization (hR : IsResolvent A w R) :
    z ∈ relationResolventSet A ↔ IsUnit (1 + (z - w) • R) := by
  sorry

/-- Equation (2.1), value of the inverse. -/
theorem inverse_formula (hR : IsResolvent A w R) (hS : IsResolvent A z S)
    {u : (E →L[ℂ] E)ˣ} (hu : (u : E →L[ℂ] E) = 1 + (z - w) • R) :
    S = R * (↑(u⁻¹) : E →L[ℂ] E) := by
  sorry

/-- Equation (2.2). -/
theorem resolvent_identity (hR : IsResolvent A w R) (hS : IsResolvent A z S) :
    S - R = (w - z) • (S * R) := by
  sorry

/-- Commutation of resolvents. -/
theorem commute (hR : IsResolvent A w R) (hS : IsResolvent A z S) : Commute R S := by
  sorry

/-- Equation (2.3), nonzero spectral mapping. -/
theorem spectral_mapping (hR : IsResolvent A w R) (μ : ℂ) (hμ : μ ≠ 0) :
    μ ∈ spectrum ℂ R ↔ w - μ⁻¹ ∈ relationSpectrum A := by
  sorry

/-- Equation (1.2). -/
theorem target_equivalence (t : ℂ) (hR : IsResolvent A (1 + t) R) :
    1 ∈ spectrum ℂ R ↔ t ∈ relationSpectrum A := by
  sorry

/-- Closedness used in §4. -/
theorem closed_spectrum [CompleteSpace E] (A : Submodule ℂ (E × E)) : IsClosed (relationSpectrum A) := by
  sorry

/-- Equation (2.7), scalar action on a given common eigenvector. -/
theorem common_eigenvector (hR : IsResolvent A w R) (hS : IsResolvent A z S) (v : E)
    (hv : R v = v) (hd : 1 + (z - w) ≠ 0) : S v = (1 + (z - w))⁻¹ • v := by
  sorry

/-- Norm limit at the end of §3.2. -/
theorem fixed_spectral_limit {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → B} {b : B} (μ : ℂ)
    (hf : Tendsto f l (𝓝 b)) (hm : ∀ᶠ i in l, μ ∈ spectrum ℂ (f i)) : μ ∈ spectrum ℂ b := by
  sorry

/-- Scalar equality in Lemma 3.1. -/
theorem disc_midpoint (ζ : ℂ) (h : ‖ζ‖ ≤ 1) : ‖(1 + ζ) / 2‖ = 1 ↔ ζ = 1 := by
  sorry

/-- Coefficient estimate in the proof of Lemma 2.2. -/
theorem order_telescope {V : Type*} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]
    (P : V →+ V) (hm : Monotone P) (hc : ∀ v, 0 ≤ v → P v ≤ v)
    (v : V) (hv : 0 ≤ v) (n : ℕ) : v - (P^[n]) v ≤ n • (v - P v) := by
  sorry

/-- Closedness of the boundary ordinates. -/
theorem closed_ordinates (σ : Set ℂ) (s : ℝ) (hσ : IsClosed σ) :
    IsClosed {β : ℝ | (s : ℂ) + (β : ℂ) * Complex.I ∈ σ} := by
  sorry

/-- Corollary 4.1, zero from integer dilation. -/
theorem zero_mem (Γ : Set ℝ) (hne : Γ.Nonempty) (hm : ∀ x ∈ Γ, ∀ k : ℤ, (k : ℝ) * x ∈ Γ) : 0 ∈ Γ := by
  sorry

/-- Corollary 4.1(i), under the integer-dilation hypothesis. -/
theorem bounded_ordinates (Γ : Set ℝ) (hne : Γ.Nonempty) (hm : ∀ x ∈ Γ, ∀ k : ℤ, (k : ℝ) * x ∈ Γ) :
    Bornology.IsBounded Γ ↔ Γ = {0} := by
  sorry

/-- Corollary 4.1(ii), under the integer-dilation hypothesis. -/
theorem accumulating_ordinates (Γ : Set ℝ) (hc : IsClosed Γ) (hm : ∀ x ∈ Γ, ∀ k : ℤ, (k : ℝ) * x ∈ Γ)
    (ha : AccPt (0 : ℝ) (Filter.principal Γ)) : Γ = Set.univ := by
  sorry

/-- Positive nilpotent-resolvent example of §2.1. -/
theorem nilpotent_example :
    ∃ (A : Submodule ℂ ((ℂ × ℂ) × (ℂ × ℂ))) (N : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)),
      (∀ x y : ℂ × ℂ, (x, y) ∈ A ↔ x.1 = -y.2 ∧ x.2 = 0) ∧
      (∀ x : ℂ × ℂ, N x = (x.2, 0)) ∧ (∀ z : ℂ, IsResolvent A z N) ∧
      relationSpectrum A = ∅ ∧ (∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
        ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ N ((u : ℂ), (v : ℂ)) = ((a : ℂ), (b : ℂ))) := by
  sorry

/-- Binomial coefficients for -n ≤ j ≤ n. -/
theorem binomial_formula (n i : ℕ) (hi : i ≤ 2*n) :
    CyclicityBinomial.weight n ((i : ℤ) - n) = ((2*n).choose i : ℝ) / 4^n := by
  sorry

/-- Zero outside the binomial row. -/
theorem binomial_support (n : ℕ) (j : ℤ) (hj : n < j.natAbs) : CyclicityBinomial.weight n j = 0 := by
  sorry

/-- Normalisation of the finite averages. -/
theorem binomial_mass (n : ℕ) :
    ∑ i ∈ Finset.range (2*n+1), CyclicityBinomial.weight n ((i : ℤ)-n) = 1 := by
  sorry

/-- Explicit finite quantitative replacement for decay of the central weight. -/
theorem binomial_peak_bound (n : ℕ) : CyclicityBinomial.weight n 0 ^ 2 * (n + 1 : ℝ) ≤ 1 := by
  sorry

/-- Exact unit-translation variation in §3.2. -/
theorem binomial_one_shift (n : ℕ) : HasSum (fun j : ℤ => |CyclicityBinomial.weight n (j+1) - CyclicityBinomial.weight n j|)
    (2 * CyclicityBinomial.weight n 0) := by
  sorry

/-- All-integer translation bound in §3.2. -/
theorem binomial_translation (n : ℕ) (k : ℤ) : (∑' j : ℤ, |CyclicityBinomial.weight n (j+k) - CyclicityBinomial.weight n j|)
    ≤ 2 * (k.natAbs : ℝ) * CyclicityBinomial.weight n 0 := by
  sorry

/-- Convergence of the translated weights in ℓ¹. -/
theorem binomial_limit (k : ℤ) : Tendsto (fun n : ℕ => ∑' j : ℤ, |CyclicityBinomial.weight n (j+k) - CyclicityBinomial.weight n j|)
    atTop (𝓝 0) := by
  sorry

/-- Lemma 2.1: the attained real spectral bound and positivity at every real parameter above it. -/
theorem normalization {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
    [IsScalarTower ℝ ℂ X] [CompleteSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Lattice F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F] [CompleteSpace F]
    (j : F →ₗᵢ[ℝ] X) (hL : IsLatticeComplexification j) (G : Submodule ℂ (X × X))
    (hP : IsResolventPositive j G) (hne : (relationSpectrum G).Nonempty) :
    ∃ b : ℝ, IsLUB (Complex.re '' relationSpectrum G) b ∧ (b : ℂ) ∈ relationSpectrum G ∧
      ∀ a : ℝ, b < a → ∃ Q : X →L[ℂ] X, IsResolvent G (a : ℂ) Q ∧ PreservesRealCone j Q := by
  sorry

/-- The spectral-radius Neumann expansion used in the Fourier approximation. -/
theorem neumann_series {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (D : B) (hr : spectralRadius ℂ D < 1) (c : ℂ) (hc : ‖c‖ ≤ 1) :
    HasSum (fun m : ℕ => c ^ m • D ^ m) (Ring.inverse (1 - c • D)) ∧
      Summable (fun m : ℕ => ‖D ^ m‖) := by
  sorry

/-- Lemma 3.1 restricted to commutative Banach algebras. -/
theorem commutative_maximum {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    {Ω : Set ℂ} (ho : IsOpen Ω) (hc : IsPreconnected Ω) {H : ℂ → B}
    (hH : DifferentiableOn ℂ H Ω) (hr : ∀ w ∈ Ω, spectralRadius ℂ (H w) ≤ 1)
    {w₀ : ℂ} (hw₀ : w₀ ∈ Ω) (h₀ : (1 : ℂ) ∈ spectrum ℂ (H w₀)) :
    ∀ w ∈ Ω, (1 : ℂ) ∈ spectrum ℂ (H w) := by
  sorry

/-- Lemma 3.1 for a general unital complex Banach algebra. -/
theorem spectral_maximum {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    {Ω : Set ℂ} (ho : IsOpen Ω) (hc : IsPreconnected Ω) {H : ℂ → B}
    (hH : DifferentiableOn ℂ H Ω) (hr : ∀ w ∈ Ω, spectralRadius ℂ (H w) ≤ 1)
    {w₀ : ℂ} (hw₀ : w₀ ∈ Ω) (h₀ : (1 : ℂ) ∈ spectrum ℂ (H w₀)) :
    ∀ w ∈ Ω, (1 : ℂ) ∈ spectrum ℂ (H w) := by
  sorry

/-- Unit approximate eigenvectors at a boundary point of the spectrum. -/
theorem unit_approximate_eigenvectors [CompleteSpace E] {Q : E →L[ℂ] E} {p : ℂ}
    (hp : p ∈ spectrum ℂ Q) (hc : p ∈ closure (resolventSet ℂ Q)) :
    ∃ v : ℕ → E, (∀ n, ‖v n‖ = 1) ∧ Tendsto (fun n => p • v n - Q (v n)) atTop (𝓝 0) := by
  sorry

/-- Continuation for affine pencils to the closed unit disc in Section 3. -/
theorem closed_pencil {D : Type*} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D]
    (B C : D) (hr : ∀ w : ℂ, ‖w‖ < 1 → spectralRadius ℂ (B + w • C) ≤ 1)
    {v : ℂ} (hv : ‖v‖ < 1) (hm : (1 : ℂ) ∈ spectrum ℂ (B + v • C)) :
    ∀ w : ℂ, ‖w‖ ≤ 1 → (1 : ℂ) ∈ spectrum ℂ (B + w • C) := by
  sorry

/-- The vector-valued estimate for the translated binomial sum in Section 3.2. -/
theorem weighted_translation_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : ℤ → V) (M : ℝ) (h : ∀ j, ‖v j‖ ≤ M) (n : ℕ) (k : ℤ) :
    ‖∑' j : ℤ, (CyclicityBinomial.weight n (j+k) - CyclicityBinomial.weight n j) • v j‖ ≤
      2 * (k.natAbs : ℝ) * CyclicityBinomial.weight n 0 * M := by
  sorry

/-- Monotonicity of the spectral radius on positive operators, used in Section 3.1. -/
theorem positive_radius_monotone {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
    [IsScalarTower ℝ ℂ X] [CompleteSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Lattice F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F]
    (j : F →ₗᵢ[ℝ] X) (hL : IsLatticeComplexification j) (S T : X →L[ℂ] X)
    (hS : PreservesRealCone j S) (hT : PreservesRealCone j T) (hD : PreservesRealCone j (T-S)) :
    spectralRadius ℂ S ≤ spectralRadius ℂ T := by
  sorry

/-- Exponential boundedness of the strongly continuous semigroup in the generator application. -/
theorem semigroup_growth {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
    [CompleteSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    (j : F →ₗᵢ[ℝ] X) (T : ℝ → X →L[ℂ] X) (hT : IsPositiveC0Semigroup j T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ‖T t‖ ≤ C * Real.exp (C*t) := by
  sorry

/-- Corollary 4.1. The ordinates on the spectral boundary are closed under
integer dilation. Boundedness and accumulation at zero determine the two stated cases. -/
theorem boundary_geometry {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
    [IsScalarTower ℝ ℂ X] [CompleteSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Lattice F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F] [CompleteSpace F]
    (j : F →ₗᵢ[ℝ] X) (hL : IsLatticeComplexification j) (G : Submodule ℂ (X × X))
    (hpos : IsResolventPositive j G) (hne : (relationSpectrum G).Nonempty) :
    ∃ s : ℝ,
      let Γ : Set ℝ := {β | (s : ℂ) + (β : ℂ) * Complex.I ∈ relationSpectrum G}
      let Λ : Set ℂ := {z | z ∈ relationSpectrum G ∧ z.re = s}
      IsLUB (Complex.re '' relationSpectrum G) s ∧
        Λ = (fun β : ℝ => (s : ℂ) + (β : ℂ) * Complex.I) '' Γ ∧
        IsClosed Γ ∧ 0 ∈ Γ ∧ (∀ k : ℤ, Set.MapsTo (fun β : ℝ => (k : ℝ) * β) Γ Γ) ∧
        (Bornology.IsBounded Γ ↔ Γ = {0}) ∧
        (AccPt (0 : ℝ) (Filter.principal Γ) → Γ = Set.univ ∧ Λ = {z : ℂ | z.re = s}) := by
  sorry

end CyclicityVerified
