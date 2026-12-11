module

public import LatticeProofs
public import FourierProofs

@[expose] public section

/-! Passage from the original graph to a normalized resolvent family. -/

namespace CyclicityPalo

open CyclicityFourier

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F]

theorem reduce_to_normalized_axis [CompleteSpace E] [CompleteSpace F]
    {j : F →ₗᵢ[ℝ] E} (hL : IsLatticeComplexification j) (G : Submodule ℂ (E × E))
    (hP : IsResolventPositive j G) (hne : (relationSpectrum G).Nonempty)
    (hcyc : ∀ (A : Submodule ℂ (E × E)), (0 : ℂ) ∈ relationSpectrum A →
      (∀ a : ℝ, 0 < a → ∃ Q : E →L[ℂ] E, IsResolvent A (a:ℂ) Q ∧ PreservesRealCone j Q) →
      ∀ β : ℝ, (β:ℂ)*Complex.I ∈ relationSpectrum A → ∀ k : ℤ,
        ((k*β : ℝ):ℂ)*Complex.I ∈ relationSpectrum A) :
    ∃ s : ℝ, IsLUB (Complex.re '' relationSpectrum G) s ∧ (s:ℂ) ∈ relationSpectrum G ∧
      ∀ β : ℝ, (s:ℂ)+(β:ℂ)*Complex.I ∈ relationSpectrum G → ∀ k : ℤ,
        (s:ℂ)+((k*β : ℝ):ℂ)*Complex.I ∈ relationSpectrum G := by
  obtain ⟨s, hs, hreal, hpos⟩ := normalization_of_resolventPositive hL hP hne
  refine ⟨s, hs, hreal, ?_⟩
  let A := relationShift G s
  have hzero : (0 : ℂ) ∈ relationSpectrum A := relationSpectrum_shift_iff.mpr (by simpa using hreal)
  have haxis (a : ℝ) (ha : 0 < a) : ∃ Q : E →L[ℂ] E, IsResolvent A (a:ℂ) Q ∧ PreservesRealCone j Q := by
    obtain ⟨Q,hQ,hq⟩ := hpos (a+s) (by linarith)
    exact ⟨Q, isResolvent_relationShift_iff.mpr (by simpa using hQ), hq⟩
  intro β hβ k
  have hb : (β:ℂ)*Complex.I ∈ relationSpectrum A := relationSpectrum_shift_iff.mpr (by simpa [add_comm] using hβ)
  have hk := relationSpectrum_shift_iff.mp (hcyc A hzero haxis β hb k)
  simpa only [add_comm (s:ℂ)] using hk

noncomputable def chosenResolvent (A : Submodule ℂ (E × E)) (z : ℂ) : E →L[ℂ] E := by
  classical
  exact if h : z ∈ relationResolventSet A then h.choose else 0

theorem chosenResolvent_spec {A : Submodule ℂ (E × E)} {z : ℂ} (hz : z ∈ relationResolventSet A) :
    IsResolvent A z (chosenResolvent A z) := by
  classical
  simpa [chosenResolvent, hz] using hz.choose_spec

theorem chosenResolvent_identity {A : Submodule ℂ (E × E)}
    (hhalf : ∀ z : ℂ, 0 < z.re → z ∈ relationResolventSet A) :
    HasResolventIdentity (chosenResolvent A) :=
  fun z w hz hw => relation_resolvent_identity (chosenResolvent_spec (hhalf w hw))
    (chosenResolvent_spec (hhalf z hz))

theorem chosenResolvent_positive {j : F →ₗᵢ[ℝ] E} {A : Submodule ℂ (E × E)}
    (haxis : ∀ a : ℝ, 0 < a → ∃ Q : E →L[ℂ] E, IsResolvent A (a:ℂ) Q ∧ PreservesRealCone j Q)
    {a : ℝ} (ha : 0 < a) : PreservesRealCone j (chosenResolvent A a) := by
  obtain ⟨Q,hQ,hp⟩ := haxis a ha
  rwa [(chosenResolvent_spec ⟨Q,hQ⟩).unique hQ]

end CyclicityPalo
