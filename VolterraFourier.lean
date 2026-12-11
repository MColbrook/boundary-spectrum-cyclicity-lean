module

public import RotationProofs
public import VolterraModes
public import Mathlib.MeasureTheory.Group.Integral

/-! # Fourier coefficients and the absence of eigenvectors in the example -/

@[expose] public section

set_option synthInstance.maxSize 512
set_option maxSynthPendingDepth 64
set_option synthInstance.maxHeartbeats 1000000

namespace CyclicityPalo

open Set MeasureTheory AddCircle
open scoped unitInterval

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

omit [NormedSpace ℂ G] [CompleteSpace G] in
theorem integrable_angular (f : C(AngularCircle, G)) : Integrable f haarAddCircle :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Integrating against the conjugate character is a bounded linear map in the uniform norm. -/
noncomputable def angularCoefficient (n : ℤ) : C(AngularCircle, G) →L[ℂ] G := by
  let L : C(AngularCircle, G) →ₗ[ℂ] G := {
    toFun f := fourierCoeff f n
    map_add' f g := congrFun (fourierCoeff.add (integrable_angular f) (integrable_angular g)) n
    map_smul' c f := fourierCoeff.const_smul f c n }
  refine L.mkContinuous 1 (fun f => ?_)
  change ‖∫ k : AngularCircle, fourier (-n) k • f k ∂haarAddCircle‖ ≤ 1 * ‖f‖
  have h := MeasureTheory.norm_integral_le_of_norm_le_const (μ := haarAddCircle)
    (f := fun k : AngularCircle => fourier (-n) k • f k) (C := ‖f‖) (by
      apply Filter.Eventually.of_forall
      intro k
      simpa only [norm_smul, fourier_apply, Circle.norm_coe, one_mul] using f.norm_coe_le_norm k)
  simpa using h

omit [CompleteSpace G] in
theorem angularCoefficient_apply (n : ℤ) (f : C(AngularCircle, G)) :
    angularCoefficient n f = fourierCoeff f n := rfl

private theorem fourier_argument_add (n : ℤ) (a b : AngularCircle) :
    fourier n (a + b) = fourier n a * fourier n b := by
  simp only [fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul]

omit [CompleteSpace G] in
/-- Translation gives the character of the same (unnegated) frequency. -/
theorem angularCoefficient_rotation (n : ℤ) (f : C(AngularCircle, G)) (t : ℝ) :
    angularCoefficient n (rotationTime t f) = fourier n (t : AngularCircle) • angularCoefficient n f := by
  let a := (t : AngularCircle)
  change (∫ k : AngularCircle, fourier (-n) k • f (k+a) ∂haarAddCircle) =
    fourier n a • (∫ k : AngularCircle, fourier (-n) k • f k ∂haarAddCircle)
  rw [← MeasureTheory.integral_add_right_eq_self (μ := haarAddCircle)
    (fun k : AngularCircle => fourier (-n) k • f k) a, ← integral_smul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro k
  dsimp only
  rw [fourier_argument_add, smul_smul]
  have hc : fourier n a * fourier (-n) a = 1 := by rw [← fourier_add, add_neg_cancel, fourier_zero]
  congr 1
  linear_combination -(fourier (-n) k) * hc

/-- Taking the angular Fourier coefficient of the strong orbit derivative
multiplies that coefficient by the frequency. -/
theorem angularCoefficient_generator [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
    {f g : C(AngularCircle, G)} (h : (f,g) ∈ rotationGenerator)
    (n : ℤ) : angularCoefficient n g = ((n:ℂ) * Complex.I) • angularCoefficient n f := by
  have hcomp := ((angularCoefficient (G:=G) n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt
    (0:ℝ) ((rotationGenerator_isGeneratorGraph f g).mp h)
  have hder : HasDerivAt (fun t : ℝ => fourier n (t : AngularCircle)) ((n:ℂ)*Complex.I) 0 := by
    convert hasDerivAt_fourier (2 * Real.pi) n 0 using 1
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, AddCircle.coe_zero, fourier_eval_zero, mul_one]
    field_simp [Real.pi_ne_zero]
  have hh : HasDerivWithinAt (fun t : ℝ => angularCoefficient n (rotationTime t f))
      (((n:ℂ)*Complex.I) • angularCoefficient n f) (Ici 0) 0 := by
    simpa only [angularCoefficient_rotation] using
      (hder.smul_const (angularCoefficient n f)).hasDerivWithinAt (s:=Ici 0)
  have hu := uniqueDiffOn_Ici (0:ℝ) 0 (le_refl 0)
  exact (hcomp.derivWithin hu).symm.trans (hh.derivWithin hu)

/-- A bounded map in the second variable commutes with the angular coefficient. -/
theorem angularCoefficient_compLeft {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H]
    (L : G →L[ℂ] H) (f : C(AngularCircle,G)) (n : ℤ) :
    angularCoefficient n ((L.compLeftContinuous ℂ AngularCircle) f) = L (angularCoefficient n f) := by
  change (∫ k : AngularCircle, fourier (-n) k • L (f k) ∂haarAddCircle) =
    L (∫ k : AngularCircle, fourier (-n) k • f k ∂haarAddCircle)
  rw [← L.integral_comp_comm ((integrable_angular f).fourier_smul (-n))]
  simp only [map_smul]

/-- Continuous interval-valued functions are determined by their angular Fourier coefficients. -/
theorem eq_zero_of_angularCoefficient {f : C(AngularCircle, C(unitInterval, ℂ))}
    (h : ∀ n : ℤ, angularCoefficient n f = 0) : f = 0 := by
  ext k x
  let ev := ContinuousMap.evalCLM ℂ x (M:=ℂ)
  let g := (ev.compLeftContinuous ℂ AngularCircle) f
  have hz (n : ℤ) : fourierCoeff g n = 0 := by
    rw [← angularCoefficient_apply, angularCoefficient_compLeft, h n, map_zero]
  have heq : fourierCoeff g = 0 := funext hz
  have hs : Summable (fourierCoeff g) := heq ▸ summable_zero
  have hout := has_pointwise_sum_fourier_series_of_summable hs k
  simp only [hz, zero_smul] at hout
  exact hout.unique hasSum_zero

/-- The generator plus the actual fiberwise Volterra integral has trivial
eigenspace at every complex parameter. -/
theorem perturbed_rotation_eigenvector_eq_zero {z : ℂ} {f : C(AngularCircle, C(unitInterval, ℂ))}
    (hf : (f, z • f) ∈ addBoundedOperator rotationGenerator fiberVolterra) : f = 0 := by
  apply eq_zero_of_angularCoefficient
  intro n
  apply volterraOperator_eigenvector_eq_zero (c := z - (n:ℂ) * Complex.I)
  have hh := angularCoefficient_generator ((mem_addBoundedOperator _ _ _ _).mp hf) n
  rw [map_sub, map_smul, show angularCoefficient n (fiberVolterra f) =
      volterraOperator (angularCoefficient n f) from angularCoefficient_compLeft _ _ _] at hh
  rw [sub_smul]
  rw [← hh]
  abel

end CyclicityPalo
