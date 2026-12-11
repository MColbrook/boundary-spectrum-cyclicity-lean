module

public import NormalizeMain
public import LiftedRadius
public import NormalizedCyclicity
public import OrderBidualExtension
public import PhaseIsometry

@[expose] public section

/-! Theorem 1.1. The input is the original graph and its positive real resolvent ray. -/

namespace CyclicityPalo

open CyclicityFourier

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Lattice F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F] [CompleteSpace F]

theorem boundaryCyclicity_of_positive_graph (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j)
    (G : Submodule ℂ (E × E)) (hP : IsResolventPositive j G) (hne : (relationSpectrum G).Nonempty) :
    ∃ s : ℝ, IsLUB (Complex.re '' relationSpectrum G) s ∧ (s:ℂ) ∈ relationSpectrum G ∧
      ∀ β : ℝ, (s:ℂ)+(β:ℂ)*Complex.I ∈ relationSpectrum G → ∀ k : ℤ,
        (s:ℂ)+((k*β : ℝ):ℂ)*Complex.I ∈ relationSpectrum G := by
  apply reduce_to_normalized_axis hL G hP hne
  intro A hzero haxis β hβ k
  letI : Nontrivial E := nontrivial_of_nonempty_relationSpectrum ⟨0,hzero⟩
  letI : BanachLattice F := banachLatticeOfStandard F
  let Y := OrderedBidual (RealSequenceQuotient F)
  letI : IsOrderedModule ℝ Y := .of_smul_nonneg fun _ ht _ hy => smul_nonneg ht hy
  let i := complexRealAxis (X := Y)
  have hY : IsLatticeComplexification i := complexRealAxis_isLatticeComplexification
  let φ := orderedSequenceExtension j hL
  let R (z : ℂ) := φ (chosenResolvent A z)
  have hhalf (z : ℂ) (hz : 0 < z.re) : z ∈ relationResolventSet A :=
    right_halfPlane_of_positive_resolvent_ray hL haxis hz
  have hs (z : ℂ) (hz : 0 < z.re) := chosenResolvent_spec (hhalf z hz)
  have hR : HasResolventIdentity R := by
    intro z w hz hw
    simpa [R] using congrArg φ (chosenResolvent_identity hhalf z w hz hw)
  have hp (t : ℝ) (ht : 0 < t) : PreservesRealCone i (R t) :=
    orderedSequenceExtension_positive j hL (chosenResolvent_positive haxis ht)
  have hb := lifted_resolvent_radius_bounds hL haxis φ
  obtain ⟨x, hn, hx⟩ := normalized_common_ordered_eigenvector j hL
    (ξ := (β:ℂ)*Complex.I) (by simp) hβ (hs (1+(β:ℂ)*Complex.I) (by simp)) hhalf
  obtain ⟨U, hU, hphase⟩ := exists_torsion_phase i hY x
  have hspec := integer_spectrum_of_common_eigenvector hY hU R hR hp hb.2 hb.1 β x hn
    (fun z hz => hx z (chosenResolvent A z) hz (hs z hz)) hphase k
  exact mem_relationSpectrum_of_one_mem_image_spectrum φ (hs _ (by simp)) hspec

end CyclicityPalo
