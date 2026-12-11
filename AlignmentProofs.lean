module

public import FilterProofs

@[expose] public section

namespace CyclicityPalo

open CyclicityFilter CyclicityFourier

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [IsOrderedAddMonoid F] [IsOrderedModule ℝ F]

/-- The two-resolvent identity transports an eigenvalue from a real base
point to any parameter in the right half-plane. -/
theorem eigenvalue_transport (R : ℂ → E →L[ℂ] E) (hr : HasResolventIdentity R)
    {z w c : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) {x : E} (hx : R w x = c • x) :
    (1 + (z-w)*c) • R z x = c • x := by
  have he := DFunLike.congr_fun (hr z w hz hw) x
  change R z x - R w x = (w-z) • R z (R w x) at he
  rw [hx, map_smul, smul_smul] at he
  rw [add_smul, one_smul]
  have hneg : (z-w)*c = -((w-z)*c) := by ring
  rw [hneg, neg_smul]
  rw [← sub_eq_add_neg, sub_eq_iff_eq_add]
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

/-- If the resolvent at one is positive, the conjugate of the common
eigenvector at iβ is fixed by the resolvent at 1−iβ. -/
theorem conjugate_aligned {j : F →ₗᵢ[ℝ] E} (hL : IsLatticeComplexification j)
    (R : ℂ → E →L[ℂ] E) (hr : HasResolventIdentity R) (hreal : PreservesRealCone j (R 1))
    (β : ℝ) (x : E) (hx : R 1 x = (1 - (β:ℂ)*Complex.I)⁻¹ • x) :
    R (1-(β:ℂ)*Complex.I) (conjE j hL x) = conjE j hL x := by
  let c : ℂ := (1+(β:ℂ)*Complex.I)⁻¹
  have hconj : R 1 (conjE j hL x) = c • conjE j hL x := by
    rw [← conjE_positive_apply hL hreal, hx, conjE_smul]
    simp [c, map_inv₀, sub_eq_add_neg]
  have hd : (1+(β:ℂ)*Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simpa using this
  have ht := eigenvalue_transport R hr (z := 1-(β:ℂ)*Complex.I)
    (by simp) (by simp) hconj
  have hh : 1 + ((1-(β:ℂ)*Complex.I)-1)*c = c := by
    dsimp [c]
    field_simp
    ring
  rw [hh] at ht
  have hc : c ≠ 0 := inv_ne_zero hd
  simpa [smul_smul, hc] using congrArg (fun y : E => c⁻¹ • y) ht

end CyclicityPalo
