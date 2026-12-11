module

public import BanLatPort.LatticePSum.Dual
public import BanLatPort.ComplexBanachLattice.Modulus.FunctionalCalculus

/-! # The real pairing norm of two complex lattice coordinates

The finite-family duality theorem is due to Pedro Tradacete in BanLat. At
exponent two, its lattice sum is the complex modulus.
-/

@[expose] public section

namespace CyclicityPalo

open scoped Matrix

local instance : IsUniformlyCompleteVectorLattice (posHomFunctions 2) :=
  isUniformlyCompleteVectorLattice_of_banachLattice _

local instance : IsUniformlyCompleteVectorLattice C(PosHomFunction.ellInfinityUnitSphere 2, ℝ) :=
  isUniformlyCompleteVectorLattice_of_banachLattice _

private theorem pairCoordinateModulus :
    VectorLattice.complexModulus (PosHomFunction.coordinate (n:=2) 0) (PosHomFunction.coordinate 1) =
      pSumFunction 2 2 := by
  apply (PosHomFunction.ellInfinityUnitSphereEquiv (n:=2)).injective
  change PosHomFunction.restrict (VectorLattice.complexModulus _ _) = PosHomFunction.restrict _
  rw [VecLatHom.map_complexModulus]
  ext t
  rw [VectorLattice.complexModulus_apply]
  change Real.sqrt ((t.val 0)^2 + (t.val 1)^2) = ‖WithLp.toLp 2 t.val‖
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

variable {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [BanachLattice X]

local instance : IsUniformlyCompleteVectorLattice X := isUniformlyCompleteVectorLattice_of_banachLattice X
theorem latticePSum_two_eq_complexModulus (u v : X) :
    latticePSum 2 ![u,v] = VectorLattice.complexModulus u v := by
  change PosHomFunction.functionalCalculus ![u,v] (pSumFunction 2 2) = _
  rw [← pairCoordinateModulus, VecLatHom.map_complexModulus,
    PosHomFunction.functionalCalculus_coordinate, PosHomFunction.functionalCalculus_coordinate]
  rfl

local instance : IsUniformlyCompleteVectorLattice (StrongDual ℝ X) :=
  isUniformlyCompleteVectorLattice_of_banachLattice _

theorem real_pairing_le_product (u v : X) (f g : StrongDual ℝ X) :
    f u + g v ≤ ‖VectorLattice.complexModulus u v‖ * ‖VectorLattice.complexModulus f g‖ := by
  have h := abs_sum_apply_le_norm_latticePSum_mul_norm_latticePSum (p:=2) (q:=2) ![u,v] ![f,g]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    latticePSum_two_eq_complexModulus] at h
  exact (le_abs_self _).trans h

theorem dual_pair_norm_le (f g : StrongDual ℝ X) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u v : X, f u + g v ≤ C * ‖VectorLattice.complexModulus u v‖) :
    ‖VectorLattice.complexModulus f g‖ ≤ C := by
  rw [← latticePSum_two_eq_complexModulus]
  apply norm_latticePSum_dual_le (p:=2) (q:=2) _ hC
  intro x
  have he : x = ![x 0,x 1] := by funext i; fin_cases i <;> rfl
  rw [he, Fin.sum_univ_two, latticePSum_two_eq_complexModulus]
  exact h _ _

end CyclicityPalo
