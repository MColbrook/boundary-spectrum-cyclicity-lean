module

public import ExampleStatements
public import VolterraGrowth
public import VolterraSemigroup

@[expose] public section

namespace CyclicityExamples

open Set CyclicityPalo
open scoped unitInterval

set_option synthInstance.maxSize 512
set_option maxSynthPendingDepth 64
set_option synthInstance.maxHeartbeats 1000000

theorem rotations_with_volterra_perturbation : VolterraExampleStatement := by
  refine ⟨rotationTime, fiberVolterra, volterraRotationGenerator, volterraRotationResolvent,
    fun n => rotationMode n (1:C(unitInterval,ℂ)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · exact fun _ _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · exact fun f g => (mem_addBoundedOperator _ _ f g).trans (rotationGenerator_isGeneratorGraph _ _)
  · intro z
    change z ∈ relationResolventSet volterraRotationGenerator ↔ _
    rw [← volterraRotationGenerator_spectrum]
    simp [relationSpectrum]
  · exact fun z hz => isResolvent_volterraRotationGenerator hz
  · exact fun _ _ h => perturbed_rotation_eigenvector_eq_zero h
  · intro n θ x
    change fourier n θ * 1 = _
    rw [mul_one]
  · exact fun z hz => volterraRotationResolvent_mode hz
  · exact volterraRotationResolvent_essential
  · exact fun _ ha => norm_scaled_volterraRotationResolvent ha
  · exact norm_fiberVolterra_pow
  · exact ⟨rotationResolvent, rotationResolvent_eval,
      fun z _ => ⟨fiberVolterra_commutes_rotationResolvent z,
        volterraRotationResolvent_factorization z, volterraRotationResolvent_hasSum z⟩⟩
  · exact fun _ ha => volterraRotationResolvent_positive ha
  · exact ⟨volterraRotation_isPositiveC0Semigroup.zero_time, volterraRotation_isPositiveC0Semigroup.add_time,
      volterraRotation_isPositiveC0Semigroup.strong_continuity,
      fun _ ht => volterraRotationTime_positive ht, volterraRotation_isGeneratorGraph⟩

end CyclicityExamples
