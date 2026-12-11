module

public import MainProof
public import GeometryProofs

@[expose] public section

namespace CyclicityPalo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Ordinates of the spectral points on the vertical line through s. -/
def boundaryOrdinates (A : Submodule ℂ (E × E)) (s : ℝ) : Set ℝ :=
  {β | (s:ℂ) + (β:ℂ) * Complex.I ∈ relationSpectrum A}

/-- Spectral points on the vertical line through s. -/
def boundarySpectrumAt (A : Submodule ℂ (E × E)) (s : ℝ) : Set ℂ :=
  {z | z ∈ relationSpectrum A ∧ z.re = s}

theorem boundarySpectrumAt_eq_image (A : Submodule ℂ (E × E)) (s : ℝ) :
    boundarySpectrumAt A s = (fun β : ℝ => (s:ℂ) + (β:ℂ)*Complex.I) '' boundaryOrdinates A s := by
  ext z
  constructor
  · intro ⟨hz,hs⟩
    have he : (s:ℂ) + (z.im:ℂ)*Complex.I = z := by
      rw [← hs]
      exact Complex.re_add_im z
    refine ⟨z.im,?_,he⟩
    change (s:ℂ) + (z.im:ℂ)*Complex.I ∈ relationSpectrum A
    rwa [he]
  · rintro ⟨β,hβ,rfl⟩
    exact ⟨hβ,by simp⟩

/-- All the geometry assertions for a specified spectral bound and its integer multiples. -/
theorem geometry_of_boundary_spectrum [CompleteSpace E] {A : Submodule ℂ (E × E)} {s : ℝ}
    (hs : (s:ℂ) ∈ relationSpectrum A) (hk : ∀ β ∈ boundaryOrdinates A s, ∀ k : ℤ,
      (k:ℝ)*β ∈ boundaryOrdinates A s) :
    let Γ := boundaryOrdinates A s
    IsClosed Γ ∧ 0 ∈ Γ ∧ (∀ k : ℤ, Set.MapsTo (fun β : ℝ => (k:ℝ)*β) Γ Γ) ∧
      (Bornology.IsBounded Γ ↔ Γ = {0}) ∧
      (AccPt (0:ℝ) (Filter.principal Γ) →
        Γ = Set.univ ∧ boundarySpectrumAt A s = {z : ℂ | z.re = s}) := by
  have hclosed : IsClosed (boundaryOrdinates A s) :=
    CyclicityGeometry.isClosed_boundaryOrdinates _ _ (isClosed_relationSpectrum A)
  have hzero : (0:ℝ) ∈ boundaryOrdinates A s := by simpa [boundaryOrdinates] using hs
  refine ⟨hclosed,hzero,fun k β hβ => hk β hβ k,
    CyclicityGeometry.bounded_iff_eq_singleton _ ⟨0,hzero⟩ hk, ?_⟩
  intro hacc
  have hall := CyclicityGeometry.eq_univ_of_zero_accPt _ hclosed hk hacc
  refine ⟨hall,?_⟩
  ext z
  constructor
  · exact fun hz => hz.2
  · intro hz
    have hi : z.im ∈ boundaryOrdinates A s := hall.symm ▸ Set.mem_univ _
    have he : (s:ℂ) + (z.im:ℂ)*Complex.I = z := by
      change z.re = s at hz
      rw [← hz]
      exact Complex.re_add_im z
    exact ⟨he ▸ hi, hz⟩

/-- Corollary 4.1 for a resolvent-positive linear relation with nonempty spectrum. -/
theorem boundary_geometry_of_positive_graph
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F] [CompleteSpace F]
    (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j) (A : Submodule ℂ (E × E))
    (hpos : IsResolventPositive j A) (hne : (relationSpectrum A).Nonempty) :
    ∃ s : ℝ, IsLUB (Complex.re '' relationSpectrum A) s ∧
      boundarySpectrumAt A s = (fun β : ℝ => (s:ℂ)+(β:ℂ)*Complex.I) '' boundaryOrdinates A s ∧
      IsClosed (boundaryOrdinates A s) ∧ 0 ∈ boundaryOrdinates A s ∧
      (∀ k : ℤ, Set.MapsTo (fun β : ℝ => (k:ℝ)*β) (boundaryOrdinates A s) (boundaryOrdinates A s)) ∧
      (Bornology.IsBounded (boundaryOrdinates A s) ↔ boundaryOrdinates A s = {0}) ∧
      (AccPt (0:ℝ) (Filter.principal (boundaryOrdinates A s)) →
        boundaryOrdinates A s = Set.univ ∧ boundarySpectrumAt A s = {z : ℂ | z.re = s}) := by
  obtain ⟨s,hbound,hs,hk⟩ := boundaryCyclicity_of_positive_graph j hL A hpos hne
  exact ⟨s,hbound,boundarySpectrumAt_eq_image A s,geometry_of_boundary_spectrum hs hk⟩

end CyclicityPalo
