module

public import Solution
public import JointProjection
public import InvariantSplit
public import CharacterEvolution

@[expose] public section

-- Use the same complex normed-field instance as in the Challenge.
attribute [-instance] instCommCStarAlgebraComplex RCLike.innerProductSpace

open Set

namespace CyclicityPalo

universe u v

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
  obtain ⟨t₀, ht, hc⟩ := hc
  have hne : (relationSpectrum A).Nonempty := by
    by_contra hn
    have hub : (-1 : ℝ) ∈ upperBounds (Complex.re '' relationSpectrum A) := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hn ⟨z, hz⟩).elim
    linarith [hs.2 hub]
  let : Nontrivial E := nontrivial_of_nonempty_relationSpectrum hne
  obtain ⟨s, hb, h0, hk⟩ := positiveC0Semigroup_boundaryCyclicity j hLattice T hT A hA hne
  have he : s = 0 := hb.unique hs
  subst s
  simp only [Complex.ofReal_zero, zero_add] at h0 hk
  have hnonpos (z : ℂ) (hz : z ∈ relationSpectrum A) : z.re ≤ 0 := hs.1 ⟨z, hz, rfl⟩
  have h1 : (1 : ℂ) ∈ relationResolventSet A := by
    by_contra hn
    have h := hnonpos 1 hn
    norm_num at h
  obtain ⟨R, hR⟩ := h1
  obtain ⟨D, hD, hr, hTD⟩ := hT.spectral_algebra hA hR
  have axis (z : ℂ) (hz : z ∈ relationSpectrum A) (hx : z.re = 0) : z = 0 := by
    have hy : (z.im : ℂ) * Complex.I = z := by simpa [hx] using Complex.re_add_im z
    have hβ : z.im = 0 := hD.no_imaginary_multiples hT hA hR hr hTD ht hc
      (hk z.im (by rwa [hy]))
    exact Complex.ext hx hβ
  constructor
  · ext z
    refine ⟨fun hz => Set.mem_singleton_iff.mpr (axis z hz.1 hz.2), ?_⟩
    rintro rfl
    exact ⟨h0, rfl⟩
  intro hi
  have hleft (z : ℂ) (hz : z ∈ relationSpectrum A) (hn : z ≠ 0) : z.re < 0 :=
    lt_of_le_of_ne (hnonpos _ hz) (fun he => hn (axis z hz he))
  have hspec : (1 : ℂ) ∈ spectrum ℂ R := by
    rw [relation_resolvent_spectral_mapping hR one_ne_zero, inv_one, sub_self]
    exact h0
  obtain ⟨P, hpd, hpp, hpn, hspecP, hdec⟩ := hD.separate hr (hTD 1 zero_le_one) hspec
    (isolated_resolvent_one hR hi) (fun φ hφ => hφ.strict_decay hT hA hR hr hTD ht hc hleft)
  have hcomm (V : E →L[ℂ] E) (hv : V ∈ D) : Commute P V :=
    congrArg (fun x : D => x.val) (hD.comm ⟨P, hpd⟩ ⟨V, hv⟩)
  exact split_of_projection hT hA hR hpp hpn (hcomm _ hr)
    (fun t h => hcomm _ (hTD t h)) hspecP hdec

end CyclicityPalo
