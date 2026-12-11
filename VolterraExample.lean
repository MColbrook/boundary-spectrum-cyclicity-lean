module

public import VolterraModes
public import RotationSpectrum

/-! # The perturbed circle generator and its spectrum -/

@[expose] public section

set_option synthInstance.maxSize 512
set_option maxSynthPendingDepth 64
set_option synthInstance.maxHeartbeats 1000000

namespace CyclicityPalo

open Set MeasureTheory AddCircle
open scoped unitInterval

abbrev VolterraSpace := C(AngularCircle, C(unitInterval, ℂ))

noncomputable abbrev volterraRotationGenerator : Submodule ℂ (VolterraSpace × VolterraSpace) :=
  addBoundedOperator rotationGenerator fiberVolterra

theorem fiberVolterra_commutes_rotationResolvent (z : ℂ) :
    Commute (fiberVolterra (K:=AngularCircle)) (rotationResolvent z) := by
  apply ContinuousLinearMap.ext
  intro f
  ext θ x
  change volterraOperator (rotationResolvent z f θ) x = rotationResolvent z (fiberVolterra f) θ x
  rw [rotationResolvent_eval, rotationResolvent_eval, map_smul]
  congr 2
  have hi : Continuous (fun t : ℝ => Complex.exp (-z*(t:ℂ)) • f (θ+(t:AngularCircle))) := by
    fun_prop
  rw [← volterraOperator.intervalIntegral_comp_comm (hi.intervalIntegrable _ _)]
  simp only [map_smul]
  rfl

/-- The norm-convergent resolvent series for the actual perturbed generator. -/
noncomputable def volterraRotationResolvent (z : ℂ) : VolterraSpace →L[ℂ] VolterraSpace :=
  ∑' n : ℕ, (rotationResolvent z) ^ (n + 1) * fiberVolterra ^ n

theorem volterraRotationResolvent_hasSum (z : ℂ) :
    HasSum (fun n : ℕ => (rotationResolvent z) ^ (n + 1) * fiberVolterra ^ n)
      (volterraRotationResolvent z) :=
  (hasSum_commuting_factorial_series (fiberVolterra_commutes_rotationResolvent z)
    norm_fiberVolterra_pow_le).summable.hasSum

theorem volterraRotationResolvent_factorization (z : ℂ) :
    volterraRotationResolvent z = rotationResolvent z * Ring.inverse (1 - fiberVolterra * rotationResolvent z) := by
  have hc := fiberVolterra_commutes_rotationResolvent z
  rw [inverse_one_sub_mul_of_factorial hc norm_fiberVolterra_pow_le]
  exact (hasSum_commuting_factorial_series hc norm_fiberVolterra_pow_le).tsum_eq

theorem isResolvent_volterraRotationGenerator {z : ℂ} (hz : z ∉ range (fun n : ℤ => (n:ℂ)*Complex.I)) :
    IsResolvent volterraRotationGenerator z (volterraRotationResolvent z) :=
  isResolvent_addBoundedOperator_series (isResolvent_rotationGenerator hz)
    (fiberVolterra_commutes_rotationResolvent z) norm_fiberVolterra_pow_le

/-- Formula for the resolvent tested on each angular mode constant in the interval variable. -/
theorem volterraRotationResolvent_mode {z : ℂ} (hz : z ∉ range (fun n : ℤ => (n:ℂ)*Complex.I))
    (n : ℤ) (θ : AngularCircle) (x : unitInterval) :
    volterraRotationResolvent z (rotationMode n (1:C(unitInterval,ℂ))) θ x =
      fourier n θ * ((z - (n:ℂ)*Complex.I)⁻¹ * Complex.exp ((x:ℝ) / (z-(n:ℂ)*Complex.I))) := by
  have h := resolvent_separatedMode (e:=fourier n) (b:=(n:ℂ)*Complex.I) (z:=z)
    (fun h => hz ⟨n,h.symm⟩) (fun g => rotationMode_in_generator n g)
    (isResolvent_volterraRotationGenerator hz)
  exact congrArg (fun f : VolterraSpace => f θ x) h

theorem volterraRotationResolvent_at_endpoint {z : ℂ} (hz : z ∉ range (fun n : ℤ => (n:ℂ)*Complex.I))
    (n : ℤ) : volterraRotationResolvent z (rotationMode n (1:C(unitInterval,ℂ))) 0 1 =
      volterraScalarPole ((n:ℂ)*Complex.I) z := by
  rw [volterraRotationResolvent_mode hz, fourier_eval_zero, one_mul]
  change _ * Complex.exp (((1:ℝ):ℂ) / _) = _
  simp [volterraScalarPole]

end CyclicityPalo
