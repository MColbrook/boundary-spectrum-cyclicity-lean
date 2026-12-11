module

public import NormalizeMain

@[expose] public section

namespace CyclicityPalo

open scoped ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F]
  {j : F →ₗᵢ[ℝ] E} {A : Submodule ℂ (E × E)}

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

/-- Every spectral value of the image of the positive real resolvent at t
has modulus at most 1/t. -/
theorem norm_le_inv_of_lifted_resolvent (hL : IsLatticeComplexification j)
    (haxis : ∀ t : ℝ, 0 < t → ∃ Q : E →L[ℂ] E, IsResolvent A (t:ℂ) Q ∧ PreservesRealCone j Q)
    (φ : (E →L[ℂ] E) →ₐ[ℂ] B) {t : ℝ} (ht : 0 < t) {w : ℂ}
    (hw : w ∈ spectrum ℂ (φ (chosenResolvent A t))) : ‖w‖ ≤ t⁻¹ := by
  have hs := AlgHom.spectrum_apply_subset φ (chosenResolvent A t) hw
  rcases subsingleton_or_nontrivial E with h | h
  · letI := h
    exfalso
    apply spectrum.mem_iff.mp hs
    rw [Subsingleton.elim (algebraMap ℂ (E →L[ℂ] E) w - chosenResolvent A t) 1]
    exact isUnit_one
  · letI := h
    obtain ⟨Q,hQ,_⟩ := haxis t ht
    have hr := spectralRadius_le_inv_of_positive_resolvent_ray hL haxis ht (chosenResolvent_spec ⟨Q,hQ⟩)
    have hb : (‖w‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (chosenResolvent A t) := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup_of_le w (le_iSup_of_le hs le_rfl)
    have hf := (spectralRadius_le_nnnorm (𝕜 := ℂ) (chosenResolvent A t)).trans_lt ENNReal.coe_lt_top
    exact (by simpa using ENNReal.toReal_mono hf.ne hb : ‖w‖ ≤ _).trans hr

/-- The two radius hypotheses for the filtered family follow from the
normalized positive real resolvent ray and spectral inclusion under the lift. -/
theorem lifted_resolvent_radius_bounds (hL : IsLatticeComplexification j)
    (haxis : ∀ t : ℝ, 0 < t → ∃ Q : E →L[ℂ] E, IsResolvent A (t:ℂ) Q ∧ PreservesRealCone j Q)
    (φ : (E →L[ℂ] E) →ₐ[ℂ] B) :
    spectralRadius ℂ (φ (chosenResolvent A 1)) ≤ 1 ∧
      ∀ a : ℝ, 0 < a → spectralRadius ℂ ((a:ℂ) • φ (chosenResolvent A (1+(a:ℂ)))) < 1 := by
  constructor
  · rw [spectralRadius_eq_of_unital]
    apply iSup₂_le
    intro w hw
    have h : ‖w‖ ≤ 1 := by
      simpa using norm_le_inv_of_lifted_resolvent hL haxis φ (t := 1) zero_lt_one (by simpa using hw)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h
  · intro a ha
    have ht : 0 < 1+a := by linarith
    have hb : spectralRadius ℂ ((a:ℂ) • φ (chosenResolvent A (1+(a:ℂ)))) ≤
        ENNReal.ofReal (a / (1+a)) := by
      rw [spectralRadius_eq_of_unital]
      apply iSup₂_le
      intro w hw
      let u : ℂˣ := Units.mk0 (a:ℂ) (Complex.ofReal_ne_zero.mpr ha.ne')
      change w ∈ spectrum ℂ (u • φ (chosenResolvent A (1+(a:ℂ)))) at hw
      rw [spectrum.unit_smul_eq_smul] at hw
      obtain ⟨p,hp,rfl⟩ := hw
      have h := norm_le_inv_of_lifted_resolvent hL haxis φ ht (w := p) (by simpa using hp)
      rw [← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      change ‖(a:ℂ)*p‖ ≤ a / (1+a)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left h ha.le
    apply hb.trans_lt
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ((div_lt_one ht).mpr (by linarith))

end CyclicityPalo
