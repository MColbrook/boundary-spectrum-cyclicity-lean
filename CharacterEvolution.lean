module

public import CharacterAction
public import ScalarEvolution
public import SpectralSeparation

@[expose] public section

/-! Characters detect imaginary spectral values and the time-one spectral gap. -/

open Set Filter Topology
namespace CyclicityPalo

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  {j : F →ₗᵢ[ℝ] E} {T : ℝ → E →L[ℂ] E} {A : Submodule ℂ (E × E)}
  {R : E →L[ℂ] E} {t₀ : ℝ} {D : Subalgebra ℂ (E →L[ℂ] E)}
  {φ : (E →L[ℂ] E) →L[ℂ] ℂ}

theorem CharacterOn.semigroup_exp (hφ : CharacterOn D φ)
    (hT : IsPositiveC0Semigroup j T) (hA : IsGeneratorGraph T A)
    (hR : IsResolvent A 1 R) (hr : R ∈ D) (hTD : ∀ t, 0 ≤ t → T t ∈ D)
    (ht : 0 < t₀) (hc : ContinuousWithinAt T (Ici t₀) t₀) (hne : φ R ≠ 0)
    (t : ℝ) (ht' : 0 ≤ t) : φ (T t) = Complex.exp ((t : ℂ) * (1 - (φ R)⁻¹)) :=
  scalar_semigroup_exp (f := fun s => φ (T s)) ht hne (hφ.semigroup_mul hT hTD)
    (hφ.semigroup_tendsto hT hA hR hr hTD) (hφ.semigroup_deriv hT hA hR hr hTD ht hc) t ht'

/-- A spectral point of the generator forces the entire corresponding scalar
orbit on a single character of the commuting operator algebra. -/
theorem SpectralAlgebra.generator_character [Nontrivial E] (hD : SpectralAlgebra D)
    (hT : IsPositiveC0Semigroup j T) (hA : IsGeneratorGraph T A)
    (hR : IsResolvent A 1 R) (hr : R ∈ D) (hTD : ∀ t, 0 ≤ t → T t ∈ D)
    (ht : 0 < t₀) (hc : ContinuousWithinAt T (Ici t₀) t₀)
    {z : ℂ} (hz : z ∈ relationSpectrum A) :
    ∃ f : (E →L[ℂ] E) →L[ℂ] ℂ, CharacterOn D f ∧
      ∀ t : ℝ, 0 ≤ t → f (T t) = Complex.exp ((t : ℂ) * z) := by
  have hne : (1-z)⁻¹ ≠ 0 := by
    apply inv_ne_zero
    apply sub_ne_zero.mpr
    intro he
    exact hz (he ▸ (show (1:ℂ) ∈ relationResolventSet A from ⟨R,hR⟩))
  have hmem : (1-z)⁻¹ ∈ spectrum ℂ R := by
    rw [relation_resolvent_spectral_mapping hR hne, inv_inv, sub_sub_cancel]
    exact hz
  obtain ⟨f,hf,he⟩ := hD.eval hr hmem
  refine ⟨f,hf,fun t ht' => ?_⟩
  rw [hf.semigroup_exp hT hA hR hr hTD ht hc (he ▸ hne) t ht',he,inv_inv,sub_sub_cancel]

/-- A nonzero imaginary spectral point and all its integer multiples would
force norm jumps of size at least two at arbitrarily small positive steps. -/
theorem SpectralAlgebra.no_imaginary_multiples [Nontrivial E] (hD : SpectralAlgebra D)
    (hT : IsPositiveC0Semigroup j T) (hA : IsGeneratorGraph T A)
    (hR : IsResolvent A 1 R) (hr : R ∈ D) (hTD : ∀ t, 0 ≤ t → T t ∈ D)
    (ht : 0 < t₀) (hc : ContinuousWithinAt T (Ici t₀) t₀)
    {β : ℝ} (hk : ∀ k : ℤ, (↑((k:ℝ)*β):ℂ) * Complex.I ∈ relationSpectrum A) : β = 0 := by
  by_contra hb
  obtain ⟨δ, hδ, he⟩ := Metric.continuousWithinAt_iff.mp hc 1 zero_lt_one
  obtain ⟨k,h,hh,hlt,hjump⟩ := unbounded_phase_jump hb hδ
  let z := (↑((k:ℝ)*β):ℂ) * Complex.I
  obtain ⟨f,hf,hval⟩ := hD.generator_character hT hA hR hr hTD ht hc (hk k)
  have hsmall : ‖T (t₀+h) - T t₀‖ < 1 := by
    rw [← dist_eq_norm]
    apply he (show t₀+h ∈ Ici t₀ from le_add_of_nonneg_right hh.le)
    simpa [Real.dist_eq,abs_of_pos hh] using hlt
  have hnorm : ‖Complex.exp ((t₀:ℂ) * z)‖ = 1 := by
    rw [Complex.norm_exp]
    simp [z,Complex.mul_re]
  have hbad := (hf.bound (T (t₀+h) - T t₀)).trans_lt hsmall
  rw [map_sub,hval _ (add_pos ht hh).le,hval _ ht.le,Complex.ofReal_add,
    add_mul,Complex.exp_add,hjump,mul_neg_one] at hbad
  change ‖-Complex.exp ((t₀:ℂ) * z) - Complex.exp ((t₀:ℂ) * z)‖ < 1 at hbad
  rw [neg_sub_left, ← two_mul, norm_neg, norm_mul, hnorm] at hbad
  norm_num at hbad

theorem CharacterOn.strict_decay (hφ : CharacterOn D φ)
    (hT : IsPositiveC0Semigroup j T) (hA : IsGeneratorGraph T A)
    (hR : IsResolvent A 1 R) (hr : R ∈ D) (hTD : ∀ t, 0 ≤ t → T t ∈ D)
    (ht : 0 < t₀) (hc : ContinuousWithinAt T (Ici t₀) t₀)
    (hleft : ∀ z ∈ relationSpectrum A, z ≠ 0 → z.re < 0)
    (hne : φ R ≠ 1) : ‖φ (T 1)‖ < 1 := by
  by_cases hz : φ R = 0
  · rw [hφ.semigroup_zero hT hA hR hr hTD ht hc hz,norm_zero]
    exact zero_lt_one
  have hmem := (relation_resolvent_spectral_mapping hR hz).mp (hφ.mem hr)
  have hn : 1 - (φ R)⁻¹ ≠ 0 := by
    intro he
    exact hne (by simpa using congrArg (fun w : ℂ => w⁻¹) (sub_eq_zero.mp he).symm)
  rw [hφ.semigroup_exp hT hA hR hr hTD ht hc hz _ zero_le_one,
    Complex.ofReal_one,one_mul,Complex.norm_exp,Real.exp_lt_one_iff]
  exact hleft _ hmem hn

end CyclicityPalo
