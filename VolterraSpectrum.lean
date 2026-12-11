module

public import VolterraFourier
public import VolterraExample

/-! # Spectrum of the Volterra-perturbed rotation generator -/

@[expose] public section

set_option synthInstance.maxSize 512
set_option maxSynthPendingDepth 64
set_option synthInstance.maxHeartbeats 1000000

namespace CyclicityPalo

open Set MeasureTheory AddCircle
open scoped unitInterval

private theorem angularCoefficient_mode (n : ℤ) (v : C(unitInterval, ℂ)) :
    angularCoefficient n (rotationMode n v) = v := by
  change (∫ θ : AngularCircle, fourier (-n) θ • (fourier n θ • v) ∂haarAddCircle) = v
  simp only [smul_smul, ← fourier_add, neg_add_cancel, fourier_zero, one_smul, integral_const,
    probReal_univ, one_smul]

/-- Integer imaginary frequencies belong to the spectrum because the
zeroth endpoint of the corresponding Fourier coefficient obstructs surjectivity. -/
theorem volterraRotationGenerator_spectrum :
    relationSpectrum volterraRotationGenerator = range (fun n : ℤ => (n:ℂ)*Complex.I) := by
  ext z
  constructor
  · intro h
    by_contra hn
    exact h ⟨_, isResolvent_volterraRotationGenerator hn⟩
  · rintro ⟨n,rfl⟩ ⟨R,hR⟩
    let b := (n:ℂ)*Complex.I
    let e := rotationMode n (1:C(unitInterval,ℂ))
    let f := R e
    have hmem : (f, b • f - e) ∈ volterraRotationGenerator := by
      apply (hR _ _).mpr
      change R (b • f - (b • f - e)) = R e
      rw [sub_sub_cancel]
    have hh := angularCoefficient_generator ((mem_addBoundedOperator _ _ _ _).mp hmem) n
    rw [map_sub, map_sub, map_smul, show angularCoefficient n e = 1 from angularCoefficient_mode _ _,
      show angularCoefficient n (fiberVolterra f) = volterraOperator (angularCoefficient n f)
        from angularCoefficient_compLeft _ _ _] at hh
    have hx := congrArg (fun g : C(unitInterval,ℂ) => g 0) hh
    change b * _ - 1 - volterraOperator (angularCoefficient n f) 0 = b * _ at hx
    rw [volterraOperator_apply] at hx
    change b * _ - 1 - (∫ t in (0:ℝ)..0, _) = b * _ at hx
    simp only [intervalIntegral.integral_same, sub_zero, sub_eq_self] at hx
    exact one_ne_zero hx

end CyclicityPalo
