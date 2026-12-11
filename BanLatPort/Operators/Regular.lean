/-
Authors: David Muñoz-Lahoz
-/

/- Adapted from BanLat.Operators.Regular in BanLat at c7b8f33e7666d5bc64aa2778383b464ad29e974c (Apache-2.0).
This copy uses modern module declarations and local import paths. -/

module

public import BanLatPort.Operators.OrderBounded
public import BanLatPort.OrderComplete

@[expose] public section

-- Preserve upstream definitions whose proof fields refer to local private lemmas.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Regular operators

An operator between vector lattices is **regular** (`IsRegularOp`) if it can
be written as the difference of two positive operators. Every regular operator
is order bounded; when the codomain is order complete, the converse holds.
-/

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  [Lattice X] [Lattice Y] [IsOrderedAddMonoid X]
  [IsOrderedAddMonoid Y] [VectorLattice X] [VectorLattice Y]

/-- A linear map is **regular** if it is the difference of two positive
operators. -/
def IsRegularOp (f : X →ₗ[ℝ] Y) : Prop :=
  ∃ g h : X →ₗ[ℝ] Y, Positive g ∧ Positive h ∧ f = g - h

namespace IsRegularOp

/-- Every regular operator is order bounded. -/
theorem isOrderBounded {f : X →ₗ[ℝ] Y}
    (hf : IsRegularOp f) : IsOrderBounded f := by
  obtain ⟨g, h, hg, hh, rfl⟩ := hf
  exact IsOrderBounded.sub
    (Positive.isOrderBounded hg) (Positive.isOrderBounded hh)

end IsRegularOp
