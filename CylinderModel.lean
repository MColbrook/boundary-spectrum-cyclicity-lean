module

public import RotationProofs
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

namespace CyclicityPalo

open scoped unitInterval

/-- The two function spaces used for the cylinder in the manuscript and in Lean
are complex-linearly isometric under evaluation in the two coordinates. -/
noncomputable def cylinderCurry : C(AngularCircle × unitInterval,ℂ) ≃ₗᵢ[ℂ] C(AngularCircle,C(unitInterval,ℂ)) where
  toFun := ContinuousMap.curry
  invFun := ContinuousMap.uncurry
  left_inv f := by ext ⟨θ,x⟩; rfl
  right_inv f := by ext θ x; rfl
  map_add' f g := by ext θ x; rfl
  map_smul' c f := by ext θ x; rfl
  norm_map' f := by
    apply le_antisymm
    · apply (f.curry.norm_le (norm_nonneg f)).mpr
      intro θ
      apply ((f.curry θ).norm_le (norm_nonneg f)).mpr
      intro x
      exact f.norm_coe_le_norm (θ,x)
    · apply (f.norm_le (norm_nonneg f.curry)).mpr
      rintro ⟨θ,x⟩
      exact ((f.curry θ).norm_coe_le_norm x).trans (f.curry.norm_coe_le_norm θ)

theorem cylinderCurry_apply (f : C(AngularCircle × unitInterval,ℂ)) (θ : AngularCircle) (x : unitInterval) :
    cylinderCurry f θ x = f (θ,x) := rfl

end CyclicityPalo
