module

public import TranslationProofs
public import DominatedPencil
public import SpectralProofs
public import FilterSeries

@[expose] public section

open Filter Topology CyclicityFilter

namespace CyclicityPalo

theorem one_mem_spectrum_conjugation {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAlgebra ℂ A] {a : A} (U : Aˣ) (k : ℤ) (h : (1 : ℂ) ∈ spectrum ℂ a) :
    (1 : ℂ) ∈ spectrum ℂ (conjugationPower U k a) := by
  have he : (1 : A) - conjugationPower U k a =
      (↑(U^k) : A) * (1-a) * (↑((U^k)⁻¹) : A) := by
    simp [conjugationPower, mul_sub, sub_mul, mul_assoc]
  simp only [spectrum.mem_iff, map_one] at h ⊢
  rw [he, Units.isUnit_mul_units, Units.isUnit_units_mul]
  exact h

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F]

/-- The operator limit in Section 3.2. At every n the spectral pencil transfers
one from the conjugated average to its sum with the complement. Their norm
limit is the required untranslated resolvent. -/
theorem one_mem_integer_translate [CompleteSpace E] [CompleteSpace F] {j : F →ₗᵢ[ℝ] E}
    {hL : IsLatticeComplexification j} {U : (E →L[ℂ] E)ˣ} (hU : IsTorsion j hL U)
    (R : ℂ → E →L[ℂ] E) (hR : CyclicityFourier.HasResolventIdentity R)
    (lam β : ℝ) (hlam : 0 < lam) (hT : PreservesRealCone j (R lam)) (hr : spectralRadius ℂ (R lam) ≤ 1)
    (hpos : ∀ a : ℝ, 0 < a → PreservesRealCone j (R ((lam:ℂ)+a)))
    (hrad : ∀ a : ℝ, 0 < a → spectralRadius ℂ ((a:ℂ) • R ((lam:ℂ)+a)) < 1)
    (hc : ∀ n : ℕ, (1 : ℂ) ∈ spectrum ℂ (freqAverage U R lam 0 β n)) (k : ℤ) :
    (1 : ℂ) ∈ spectrum ℂ (R ((lam:ℂ) + ((k*β:ℝ):ℂ)*Complex.I)) := by
  let Z := R ((lam:ℂ) + ((k*β:ℝ):ℂ)*Complex.I)
  let B (n : ℕ) := conjugationPower U k (freqAverage U R lam 0 β n)
  let C (n : ℕ) := Z - freqAverage U R lam (k*β) β n
  have hf (η : ℝ) (n : ℕ) := resolvent_filter_estimates hU R hR lam η β hlam n hpos hrad
  have hmem (n : ℕ) : (1 : ℂ) ∈ spectrum ℂ (B n + C n) := by
    have hb' := hU.dominated_conjugate (hf 0 n).2.2.2.2.1 k
    have hc' := (hf (k*β) n).2.2.2.2.2
    have h₀ : (1 : ℂ) ∈ spectrum ℂ (B n + (0 : ℂ) • C n) := by
      simpa only [zero_smul, add_zero] using one_mem_spectrum_conjugation U k (hc n)
    have hs := one_mem_spectrum_dominated_pencil hT hr hb' hc' (v := 0) (by norm_num) h₀ 1 (by norm_num)
    simpa only [one_smul] using hs
  have hb (i : ℤ) : ‖R ((lam:ℂ) + ((i*β:ℝ):ℂ)*Complex.I)‖ ≤ ‖R lam‖ := by
    simpa [freqAverage_zero] using dominatedBy_norm_le (hf (i*β) 0).2.2.2.2.1
  have ht := freqAverage_conjugate_difference_tendsto hU R lam β k ‖R lam‖ hb
  have ht' : Tendsto (fun n => B n + C n) atTop (𝓝 Z) := by
    have h := ht.add_const Z
    rw [zero_add] at h
    convert h using 1
    funext n
    dsimp [B,C]
    abel
  exact spectral_mem_of_tendsto 1 ht' (Eventually.of_forall hmem)

end CyclicityPalo
