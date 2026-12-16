module

public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

@[expose] public section
open Set
namespace CyclicityPalo

/-! The bicommutant of a commuting family is a closed commutative algebra.
Its spectra are the ambient spectra, including for nonnormal operators. -/

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

structure SpectralAlgebra (D : Subalgebra ℂ B) : Prop where
  closed : IsClosed (D : Set B)
  comm : ∀ x y : D, x * y = y * x
  spec : ∀ x : D, spectrum ℂ x = spectrum ℂ (x : B)

omit [CompleteSpace B] in
theorem exists_spectralAlgebra (S : Set B) (h : S.Pairwise Commute) :
    ∃ D : Subalgebra ℂ B, S ⊆ D ∧ SpectralAlgebra D := by
  let D := Subalgebra.centralizer ℂ (Set.centralizer S)
  refine ⟨D, Set.subset_centralizer_centralizer, Set.isClosed_centralizer _, ?_, ?_⟩
  · intro a b
    exact Subtype.ext (Set.centralizer_centralizer_comm_of_comm h a a.property b b.property)
  · intro a
    ext z
    rw [spectrum.mem_iff, spectrum.mem_iff]
    apply not_congr
    let w := algebraMap ℂ D z - a
    change IsUnit w ↔ IsUnit (w.val)
    constructor
    · intro hu
      exact hu.map D.val
    · intro hu
      have hm : (↑(hu.unit⁻¹) : B) ∈ D := by
        rw [Subalgebra.mem_centralizer_iff]
        intro x hx
        exact (Commute.units_inv_right (show Commute x (↑hu.unit : B) from
          (Subalgebra.mem_centralizer_iff ℂ).mp w.property x hx)).eq
      exact isUnit_iff_exists.mpr ⟨⟨_,hm⟩, Subtype.ext hu.unit.mul_inv, Subtype.ext hu.unit.inv_mul⟩

/-- An ambient linear functional. Multiplicativity is needed only on D. -/
structure CharacterOn (D : Subalgebra ℂ B) (φ : B →L[ℂ] ℂ) : Prop where
  one : φ 1 = 1
  mul : ∀ {a b : B}, a ∈ D → b ∈ D → φ (a * b) = φ a * φ b
  bound : ∀ a, ‖φ a‖ ≤ ‖a‖
  mem : ∀ {a : B}, a ∈ D → φ a ∈ spectrum ℂ a

variable [NormOneClass B] {D : Subalgebra ℂ B}

theorem SpectralAlgebra.extend (hD : SpectralAlgebra D) (χ : WeakDual.characterSpace ℂ D) :
    ∃ φ : B →L[ℂ] ℂ, CharacterOn D φ ∧ ∀ x : D, φ x = χ x := by
  let : NormedCommRing D := NormedCommRing.mk hD.comm
  let : CompleteSpace D := hD.closed.completeSpace_coe
  obtain ⟨φ,he,hn⟩ := exists_extension_norm_eq D.toSubmodule (WeakDual.CharacterSpace.toCLM χ)
  have he' (x : D) : φ x = χ x := he x
  have hm (x : D) : χ x ∈ spectrum ℂ (x : B) := by
    rw [← hD.spec]
    exact WeakDual.CharacterSpace.mem_spectrum_iff_exists.mpr ⟨χ,rfl⟩
  refine ⟨φ, ⟨(he' 1).trans (map_one χ), ?_, ?_, ?_⟩, he'⟩
  · intro a b ha hb
    let x : D := ⟨a,ha⟩
    let y : D := ⟨b,hb⟩
    exact (he' (x*y)).trans ((map_mul χ x y).trans (congrArg₂ (· * ·) (he' x).symm (he' y).symm))
  · have hnorm : ‖φ‖ ≤ 1 := by
      rw [hn]
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      rw [one_mul]
      exact spectrum.norm_le_norm_of_mem (a := (x.val : B)) (hm (⟨x.val,x.property⟩ : D))
    intro a
    exact (φ.le_opNorm a).trans ((mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)).trans_eq (one_mul _))
  · intro a ha
    let x : D := ⟨a,ha⟩
    exact (he' x).symm ▸ hm x

theorem SpectralAlgebra.eval (hD : SpectralAlgebra D) {x : B} (hx : x ∈ D)
    {z : ℂ} (hz : z ∈ spectrum ℂ x) :
    ∃ φ : B →L[ℂ] ℂ, CharacterOn D φ ∧ φ x = z := by
  let : NormedCommRing D := NormedCommRing.mk hD.comm
  let : CompleteSpace D := hD.closed.completeSpace_coe
  let y : D := ⟨x,hx⟩
  have hy : z ∈ spectrum ℂ y := (hD.spec y).symm ▸ hz
  obtain ⟨χ,hχ⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hy
  obtain ⟨φ,hφ,h⟩ := hD.extend χ
  exact ⟨φ,hφ,(h y).trans hχ⟩

end CyclicityPalo
