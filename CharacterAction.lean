module

public import JointSpectrum
public import SemiDerivative
public import RelationProofs

@[expose] public section

/-! Applying a character to the norm derivative of the regularised semigroup. -/

open Set Filter Topology
namespace CyclicityPalo

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  {j : F →ₗᵢ[ℝ] E} {T : ℝ → E →L[ℂ] E} {A : Submodule ℂ (E × E)}
  {R : E →L[ℂ] E} {t₀ : ℝ}

theorem IsPositiveC0Semigroup.spectral_algebra (hT : IsPositiveC0Semigroup j T)
    (hA : IsGeneratorGraph T A) (hR : IsResolvent A 1 R) :
    ∃ D : Subalgebra ℂ (E →L[ℂ] E), SpectralAlgebra D ∧ R ∈ D ∧ ∀ t, 0 ≤ t → T t ∈ D := by
  let S := insert R (T '' Ici 0)
  have h : S.Pairwise Commute := by
    rintro a (rfl | ⟨s, hs, rfl⟩) b (rfl | ⟨t, ht, rfl⟩) _
    · exact Commute.refl _
    · exact (hT.commute_resolvent_one hA hR ht).symm
    · exact hT.commute_resolvent_one hA hR hs
    · exact ((hT.add_time s t hs ht).symm.trans
        ((congrArg T (add_comm s t)).trans (hT.add_time t s ht hs)))
  obtain ⟨D, hS, hD⟩ := exists_spectralAlgebra S h
  exact ⟨D,hD,hS (Or.inl rfl),fun t ht => hS (Or.inr ⟨t,ht,rfl⟩)⟩

variable [CompleteSpace E] {D : Subalgebra ℂ (E →L[ℂ] E)}
  {φ : (E →L[ℂ] E) →L[ℂ] ℂ}

omit [CompleteSpace E] [IsScalarTower ℝ ℂ E] in
theorem CharacterOn.semigroup_mul (hφ : CharacterOn D φ) (hT : IsPositiveC0Semigroup j T)
    (hTD : ∀ t, 0 ≤ t → T t ∈ D) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    φ (T (s+t)) = φ (T s) * φ (T t) := by
  rw [show T (s+t) = T s * T t from hT.add_time s t hs ht]
  exact hφ.mul (hTD s hs) (hTD t ht)

theorem CharacterOn.semigroup_deriv (hφ : CharacterOn D φ)
    (hT : IsPositiveC0Semigroup j T) (hA : IsGeneratorGraph T A)
    (hR : IsResolvent A 1 R) (hr : R ∈ D) (hTD : ∀ t, 0 ≤ t → T t ∈ D)
    (ht : 0 < t₀) (hc : ContinuousWithinAt T (Ici t₀) t₀) (t : ℝ) (h : t₀ < t) :
    HasDerivAt (fun s => φ (T s) * φ R) (φ (T t) * (φ R - 1)) t := by
  have hd := (φ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (hT.hasDerivAt_mul_resolvent_one hA hR ht hc h)
  change HasDerivAt (fun s => φ (T s * R)) (φ (T t * (R - 1))) t at hd
  rw [hφ.mul (hTD t (ht.trans h).le) (D.sub_mem hr D.one_mem), map_sub, hφ.one] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (ht.trans h)] with s hs
  exact (hφ.mul (hTD s hs.le) hr).symm

theorem CharacterOn.semigroup_tendsto (hφ : CharacterOn D φ)
    (hT : IsPositiveC0Semigroup j T) (hA : IsGeneratorGraph T A)
    (hR : IsResolvent A 1 R) (hr : R ∈ D) (hTD : ∀ t, 0 ≤ t → T t ∈ D) :
    Tendsto (fun s => φ (T s) * φ R) (𝓝[>] 0) (𝓝 (φ R)) := by
  apply (φ.continuous.continuousAt.tendsto.comp (hT.tendsto_mul_resolvent_one hA hR)).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hφ.mul (hTD s (le_of_lt hs)) hr

/-- Characters annihilating the resolvent also annihilate the time-one operator. -/
theorem CharacterOn.semigroup_zero (hφ : CharacterOn D φ)
    (hT : IsPositiveC0Semigroup j T) (hA : IsGeneratorGraph T A)
    (hR : IsResolvent A 1 R) (hr : R ∈ D) (hTD : ∀ t, 0 ≤ t → T t ∈ D)
    (ht : 0 < t₀) (hc : ContinuousWithinAt T (Ici t₀) t₀) (hz : φ R = 0) :
    φ (T 1) = 0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt t₀
  have hd := hφ.semigroup_deriv hT hA hR hr hTD ht hc n hn
  rw [hz] at hd
  simp only [mul_zero, zero_sub, mul_neg, mul_one] at hd
  have he : φ (T n) = 0 := neg_eq_zero.mp (hd.unique (hasDerivAt_const _ _))
  have hp (k : ℕ) : φ (T k) = φ (T 1) ^ k := by
    induction k with
    | zero => simpa [hT.zero_time, ContinuousLinearMap.one_def] using hφ.one
    | succ k ih =>
      rw [Nat.cast_succ, hφ.semigroup_mul hT hTD _ _ (by positivity) zero_le_one, ih, pow_succ]
  exact eq_zero_of_pow_eq_zero ((hp n).symm.trans he)

end CyclicityPalo
