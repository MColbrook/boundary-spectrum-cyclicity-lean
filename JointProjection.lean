module

public import IsoIdempotent
public import JointSpectrum

@[expose] public section

namespace CyclicityPalo

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [NormOneClass B] [Nontrivial B] {D : Subalgebra ℂ B}

/-- The Riesz projection for the isolated value 1 of R splits off all
characters at which the modulus of V can reach one. -/
theorem SpectralAlgebra.separate {R V : B} (hD : SpectralAlgebra D)
    (hr : R ∈ D) (hv : V ∈ D) (h1 : (1 : ℂ) ∈ spectrum ℂ R)
    (hi : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ spectrum ℂ R, z ≠ 1 → δ ≤ ‖z - 1‖)
    (hb : ∀ φ : B →L[ℂ] ℂ, CharacterOn D φ → φ R ≠ 1 → ‖φ V‖ < 1) :
    ∃ P : B, P ∈ D ∧ P * P = P ∧ P ≠ 0 ∧
      (∀ z ∈ spectrum ℂ ((R - 1) * P), z = 0) ∧
      ∀ z ∈ spectrum ℂ (V * (1 - P)), ‖z‖ < 1 := by
  let : NormedCommRing D := NormedCommRing.mk hD.comm
  let : CompleteSpace D := hD.closed.completeSpace_coe
  let r : D := ⟨R, hr⟩
  let v : D := ⟨V, hv⟩
  obtain ⟨δ, hδ, hsep⟩ := hi
  have hgap : ∀ z ∈ spectrum ℂ r, z ≠ 1 → δ ≤ ‖z - 1‖ := by
    rw [hD.spec]
    exact hsep
  obtain ⟨p, hp, hχp⟩ := exists_isolated_idempotent r hδ hgap
  refine ⟨p.val, p.property, congrArg Subtype.val hp, ?_, ?_, ?_⟩
  · intro hzero
    have hp0 : p = 0 := Subtype.ext hzero
    have hr1 : (1 : ℂ) ∈ spectrum ℂ r := (hD.spec r).symm ▸ h1
    obtain ⟨χ, hχ⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hr1
    have hvp := hχp χ
    rw [hp0, map_zero, ite_eq_left hχ] at hvp
    exact zero_ne_one hvp
  · intro z hz
    have hz' : z ∈ spectrum ℂ ((r - 1) * p) := (hD.spec ((r - 1) * p)).symm ▸ hz
    obtain ⟨χ, hχ⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hz'
    rw [← hχ, map_mul, map_sub, map_one, hχp]
    split
    · next h => rw [h, sub_self, zero_mul]
    · rw [mul_zero]
  · intro z hz
    have hz' : z ∈ spectrum ℂ (v * (1 - p)) := (hD.spec (v * (1 - p))).symm ▸ hz
    obtain ⟨χ, hχ⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hz'
    rw [← hχ, map_mul, map_sub, map_one, hχp]
    split
    · rw [sub_self, mul_zero, norm_zero]
      exact zero_lt_one
    · next h =>
      rw [sub_zero, mul_one]
      obtain ⟨φ, hφ, he⟩ := hD.extend χ
      rw [← he v]
      exact hb φ hφ (fun heq => h ((he r).symm.trans heq))

end CyclicityPalo
