module

public import RelationProofs
public import GeometryProofs
public import SpectralProofs
public import ExampleProofs
public import BinomialProofs
public import LatticeProofs
public import FourierProofs
public import MaximumPrinciple
public import VesentiniProofs
public import ApproximateProofs
public import PencilProofs
public import CriticalProofs
public import TranslationProofs
public import SemigroupProofs
public import GeneratorProofs
public import MainProof
public import PaperGeometry

@[expose] public section

/-! Named proofs used in the supporting comparison. -/

-- The implementation also imports C*-algebras. Use the same normed-field
-- instance for the complex scalars as the independently elaborated Challenge.
attribute [-instance] instCommCStarAlgebraComplex RCLike.innerProductSpace

open Filter Topology CyclicityPalo
open scoped BigOperators

namespace CyclicityPalo

universe u v

/-- Theorem 1.1 for a resolvent-positive linear relation with nonempty spectrum. -/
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
        ∀ k : ℤ, (s : ℂ) + Complex.ofReal ((k : ℝ) * β) * Complex.I ∈ relationSpectrum A :=
  boundaryCyclicity_of_positive_graph j hLattice A hPositive hSpectrum

/-- Boundary cyclicity for the strong generator of a positive semigroup. -/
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
        ∀ k : ℤ, (s : ℂ) + Complex.ofReal ((k : ℝ) * β) * Complex.I ∈ relationSpectrum A :=
  resolventPositive_boundaryCyclicity j hLattice A
    (positiveC0Semigroup_resolventPositive hSemigroup hGenerator) hSpectrum

end CyclicityPalo

namespace CyclicityVerified

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A : Submodule ℂ (E × E)} {z w : ℂ} {R S : E →L[ℂ] E}

/-- Definition of the inverse relation. -/
theorem resolvent_unique (hR : IsResolvent A w R) (hS : IsResolvent A w S) : R = S :=
  hR.unique hS

/-- Equation (2.1), invertibility criterion. -/
theorem factorization (hR : IsResolvent A w R) :
    z ∈ relationResolventSet A ↔ IsUnit (1 + (z - w) • R) :=
  relation_resolvent_factorization hR

/-- Equation (2.1), value of the inverse. -/
theorem inverse_formula (hR : IsResolvent A w R) (hS : IsResolvent A z S)
    {u : (E →L[ℂ] E)ˣ} (hu : (u : E →L[ℂ] E) = 1 + (z - w) • R) :
    S = R * (↑(u⁻¹) : E →L[ℂ] E) :=
  hR.eq_mul_inv hS hu

/-- Equation (2.2). -/
theorem resolvent_identity (hR : IsResolvent A w R) (hS : IsResolvent A z S) :
    S - R = (w - z) • (S * R) :=
  relation_resolvent_identity hR hS

/-- Commutation of resolvents. -/
theorem commute (hR : IsResolvent A w R) (hS : IsResolvent A z S) : Commute R S :=
  hR.commute hS

/-- Equation (2.3), nonzero spectral mapping. -/
theorem spectral_mapping (hR : IsResolvent A w R) (μ : ℂ) (hμ : μ ≠ 0) :
    μ ∈ spectrum ℂ R ↔ w - μ⁻¹ ∈ relationSpectrum A :=
  relation_resolvent_spectral_mapping hR hμ

/-- Equation (1.2). -/
theorem target_equivalence (t : ℂ) (hR : IsResolvent A (1 + t) R) :
    1 ∈ spectrum ℂ R ↔ t ∈ relationSpectrum A :=
  one_mem_resolvent_spectrum_iff hR

/-- Closedness used in §4. -/
theorem closed_spectrum [CompleteSpace E] (A : Submodule ℂ (E × E)) : IsClosed (relationSpectrum A) :=
  isClosed_relationSpectrum A

/-- Equation (2.7), scalar action on a given common eigenvector. -/
theorem common_eigenvector (hR : IsResolvent A w R) (hS : IsResolvent A z S) (v : E)
    (hv : R v = v) (hd : 1 + (z - w) ≠ 0) : S v = (1 + (z - w))⁻¹ • v :=
  hR.common_eigenvector hS hv hd

/-- Norm limit at the end of §3.2. -/
theorem fixed_spectral_limit {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → B} {b : B} (μ : ℂ)
    (hf : Tendsto f l (𝓝 b)) (hm : ∀ᶠ i in l, μ ∈ spectrum ℂ (f i)) : μ ∈ spectrum ℂ b :=
  spectral_mem_of_tendsto μ hf hm

/-- Scalar equality in Lemma 3.1. -/
theorem disc_midpoint (ζ : ℂ) (h : ‖ζ‖ ≤ 1) : ‖(1 + ζ) / 2‖ = 1 ↔ ζ = 1 :=
  midpoint_norm_eq_one h

/-- Coefficient estimate in the proof of Lemma 2.2. -/
theorem order_telescope {V : Type*} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]
    (P : V →+ V) (hm : Monotone P) (hc : ∀ v, 0 ≤ v → P v ≤ v)
    (v : V) (hv : 0 ≤ v) (n : ℕ) : v - (P^[n]) v ≤ n • (v - P v) :=
  iterate_defect_le P hm hc v hv n

/-- Closedness of the boundary ordinates. -/
theorem closed_ordinates (σ : Set ℂ) (s : ℝ) (hσ : IsClosed σ) :
    IsClosed {β : ℝ | (s : ℂ) + (β : ℂ) * Complex.I ∈ σ} :=
  CyclicityGeometry.isClosed_boundaryOrdinates σ s hσ

/-- Corollary 4.1, zero from integer dilation. -/
theorem zero_mem (Γ : Set ℝ) (hne : Γ.Nonempty) (hm : ∀ x ∈ Γ, ∀ k : ℤ, (k : ℝ) * x ∈ Γ) : 0 ∈ Γ :=
  CyclicityGeometry.zero_mem Γ hne hm

/-- Corollary 4.1(i), under the integer-dilation hypothesis. -/
theorem bounded_ordinates (Γ : Set ℝ) (hne : Γ.Nonempty) (hm : ∀ x ∈ Γ, ∀ k : ℤ, (k : ℝ) * x ∈ Γ) :
    Bornology.IsBounded Γ ↔ Γ = {0} :=
  CyclicityGeometry.bounded_iff_eq_singleton Γ hne hm

/-- Corollary 4.1(ii), under the integer-dilation hypothesis. -/
theorem accumulating_ordinates (Γ : Set ℝ) (hc : IsClosed Γ) (hm : ∀ x ∈ Γ, ∀ k : ℤ, (k : ℝ) * x ∈ Γ)
    (ha : AccPt (0 : ℝ) (Filter.principal Γ)) : Γ = Set.univ :=
  CyclicityGeometry.eq_univ_of_zero_accPt Γ hc hm ha

/-- Positive nilpotent-resolvent example of §2.1. -/
theorem nilpotent_example :
    ∃ (A : Submodule ℂ ((ℂ × ℂ) × (ℂ × ℂ))) (N : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)),
      (∀ x y : ℂ × ℂ, (x, y) ∈ A ↔ x.1 = -y.2 ∧ x.2 = 0) ∧
      (∀ x : ℂ × ℂ, N x = (x.2, 0)) ∧ (∀ z : ℂ, IsResolvent A z N) ∧
      relationSpectrum A = ∅ ∧ (∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
        ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ N ((u : ℂ), (v : ℂ)) = ((a : ℂ), (b : ℂ))) :=
  ⟨nilRelation, nilShift, fun _ _ => Iff.rfl, fun _ => rfl,
    nilRelation_resolvent, nilRelation_empty, nilShift_positive⟩

/-- Binomial coefficients for -n ≤ j ≤ n. -/
theorem binomial_formula (n i : ℕ) (hi : i ≤ 2*n) :
    CyclicityBinomial.weight n ((i : ℤ) - n) = ((2*n).choose i : ℝ) / 4^n :=
  CyclicityBinomial.weight_at_index n i hi

/-- Zero outside the binomial row. -/
theorem binomial_support (n : ℕ) (j : ℤ) (hj : n < j.natAbs) : CyclicityBinomial.weight n j = 0 :=
  CyclicityBinomial.weight_outside n j hj

/-- Normalisation of the finite averages. -/
theorem binomial_mass (n : ℕ) :
    ∑ i ∈ Finset.range (2*n+1), CyclicityBinomial.weight n ((i : ℤ)-n) = 1 :=
  CyclicityBinomial.sum_weights n

/-- Explicit finite quantitative replacement for decay of the central weight. -/
theorem binomial_peak_bound (n : ℕ) : CyclicityBinomial.weight n 0 ^ 2 * (n + 1 : ℝ) ≤ 1 :=
  CyclicityBinomial.central_weight_sq_bound n

/-- Exact unit-translation variation in §3.2. -/
theorem binomial_one_shift (n : ℕ) : HasSum (fun j : ℤ => |CyclicityBinomial.weight n (j+1) - CyclicityBinomial.weight n j|)
    (2 * CyclicityBinomial.weight n 0) :=
  CyclicityBinomial.unit_translation_hasSum n

/-- All-integer translation bound in §3.2. -/
theorem binomial_translation (n : ℕ) (k : ℤ) : (∑' j : ℤ, |CyclicityBinomial.weight n (j+k) - CyclicityBinomial.weight n j|)
    ≤ 2 * (k.natAbs : ℝ) * CyclicityBinomial.weight n 0 :=
  CyclicityBinomial.translation_bound n k

/-- Convergence of the translated weights in ℓ¹. -/
theorem binomial_limit (k : ℤ) : Tendsto (fun n : ℕ => ∑' j : ℤ, |CyclicityBinomial.weight n (j+k) - CyclicityBinomial.weight n j|)
    atTop (𝓝 0) :=
  CyclicityBinomial.translation_tendsto_zero k

/-- Lemma 2.1: the attained real spectral bound and positivity at every real parameter above it. -/
theorem normalization {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
    [IsScalarTower ℝ ℂ X] [CompleteSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Lattice F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F] [CompleteSpace F]
    (j : F →ₗᵢ[ℝ] X) (hL : IsLatticeComplexification j) (G : Submodule ℂ (X × X))
    (hP : IsResolventPositive j G) (hne : (relationSpectrum G).Nonempty) :
    ∃ b : ℝ, IsLUB (Complex.re '' relationSpectrum G) b ∧ (b : ℂ) ∈ relationSpectrum G ∧
      ∀ a : ℝ, b < a → ∃ Q : X →L[ℂ] X, IsResolvent G (a : ℂ) Q ∧ PreservesRealCone j Q :=
  normalization_of_resolventPositive hL hP hne

/-- The spectral-radius Neumann expansion used in the Fourier approximation. -/
theorem neumann_series {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (D : B) (hr : spectralRadius ℂ D < 1) (c : ℂ) (hc : ‖c‖ ≤ 1) :
    HasSum (fun m : ℕ => c ^ m • D ^ m) (Ring.inverse (1 - c • D)) ∧
      Summable (fun m : ℕ => ‖D ^ m‖) :=
  CyclicityFourier.neumann_fourier D hr c hc

/-- Lemma 3.1 restricted to commutative Banach algebras. -/
theorem commutative_maximum {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    {Ω : Set ℂ} (ho : IsOpen Ω) (hc : IsPreconnected Ω) {H : ℂ → B}
    (hH : DifferentiableOn ℂ H Ω) (hr : ∀ w ∈ Ω, spectralRadius ℂ (H w) ≤ 1)
    {w₀ : ℂ} (hw₀ : w₀ ∈ Ω) (h₀ : (1 : ℂ) ∈ spectrum ℂ (H w₀)) :
    ∀ w ∈ Ω, (1 : ℂ) ∈ spectrum ℂ (H w) :=
  spectralMaximumPrinciple_commutative ho hc hH hr hw₀ h₀

/-- Lemma 3.1 for a general unital complex Banach algebra. -/
theorem spectral_maximum {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    {Ω : Set ℂ} (ho : IsOpen Ω) (hc : IsPreconnected Ω) {H : ℂ → B}
    (hH : DifferentiableOn ℂ H Ω) (hr : ∀ w ∈ Ω, spectralRadius ℂ (H w) ≤ 1)
    {w₀ : ℂ} (hw₀ : w₀ ∈ Ω) (h₀ : (1 : ℂ) ∈ spectrum ℂ (H w₀)) :
    ∀ w ∈ Ω, (1 : ℂ) ∈ spectrum ℂ (H w) :=
  CyclicityVesentini.spectral_maximum_principle ho hc hH hr hw₀ h₀

/-- Unit approximate eigenvectors at a boundary point of the spectrum. -/
theorem unit_approximate_eigenvectors [CompleteSpace E] {Q : E →L[ℂ] E} {p : ℂ}
    (hp : p ∈ spectrum ℂ Q) (hc : p ∈ closure (resolventSet ℂ Q)) :
    ∃ v : ℕ → E, (∀ n, ‖v n‖ = 1) ∧ Tendsto (fun n => p • v n - Q (v n)) atTop (𝓝 0) :=
  approximate_sequence_of_boundary hp hc

/-- Continuation for affine pencils to the closed unit disc in Section 3. -/
theorem closed_pencil {D : Type*} [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D]
    (B C : D) (hr : ∀ w : ℂ, ‖w‖ < 1 → spectralRadius ℂ (B + w • C) ≤ 1)
    {v : ℂ} (hv : ‖v‖ < 1) (hm : (1 : ℂ) ∈ spectrum ℂ (B + v • C)) :
    ∀ w : ℂ, ‖w‖ ≤ 1 → (1 : ℂ) ∈ spectrum ℂ (B + w • C) :=
  one_mem_spectrum_closed_pencil B C hr hv hm

/-- The vector-valued estimate for the translated binomial sum in Section 3.2. -/
theorem weighted_translation_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : ℤ → V) (M : ℝ) (h : ∀ j, ‖v j‖ ≤ M) (n : ℕ) (k : ℤ) :
    ‖∑' j : ℤ, (CyclicityBinomial.weight n (j+k) - CyclicityBinomial.weight n j) • v j‖ ≤
      2 * (k.natAbs : ℝ) * CyclicityBinomial.weight n 0 * M :=
  norm_translated_binomial_sum_le v M h n k

/-- Monotonicity of the spectral radius on positive operators, used in Section 3.1. -/
theorem positive_radius_monotone {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
    [IsScalarTower ℝ ℂ X] [CompleteSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Lattice F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F]
    (j : F →ₗᵢ[ℝ] X) (hL : IsLatticeComplexification j) (S T : X →L[ℂ] X)
    (hS : PreservesRealCone j S) (hT : PreservesRealCone j T) (hD : PreservesRealCone j (T-S)) :
    spectralRadius ℂ S ≤ spectralRadius ℂ T :=
  spectralRadius_le_of_positive_difference hL hS hT hD

/-- Exponential boundedness of the strongly continuous semigroup in the generator application. -/
theorem semigroup_growth {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
    [CompleteSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    (j : F →ₗᵢ[ℝ] X) (T : ℝ → X →L[ℂ] X) (hT : IsPositiveC0Semigroup j T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ‖T t‖ ≤ C * Real.exp (C*t) :=
  hT.exponential_bound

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
        (AccPt (0 : ℝ) (Filter.principal Γ) → Γ = Set.univ ∧ Λ = {z : ℂ | z.re = s}) :=
  CyclicityPalo.boundary_geometry_of_positive_graph j hL G hpos hne

end CyclicityVerified
