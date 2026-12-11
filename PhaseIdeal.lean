module

public import BanLatPort.Substructures.Band.DisjointComplement
public import PhaseOrderExtension
public import Mathlib.LinearAlgebra.Projection

/-! # The order-dense domain of the phase

The principal ideal at the modulus and its disjoint complement form a direct
sum. This sum is order dense even when the principal ideal is not norm dense
in its generated band.
-/

@[expose] public section

namespace CyclicityPalo

variable {F : Type*} [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [VectorLattice F]

/-- The ideal complementary to the principal ideal at `u` in the sense of disjointness. -/
def phaseComplement (u : F) : Submodule ℝ F :=
  (Band.disjointComplement ({u} : Set F)).toOrderIdeal.toSubmodule

theorem mem_phaseComplement_iff {u x : F} : x ∈ phaseComplement u ↔ IsVLDisjoint x u := by
  change (∀ a ∈ ({u} : Set F), IsVLDisjoint x a) ↔ _
  simp

theorem disjoint_of_mem_principal_complement {u x y : F} (hx : x ∈ OrderIdeal.principal u)
    (hy : y ∈ phaseComplement u) : IsVLDisjoint y x := by
  obtain ⟨c, hc, hcx⟩ := OrderIdeal.mem_principal.mp hx
  apply ((mem_phaseComplement_iff.mp hy).smul_right c).mono_right
  simpa only [abs_smul', abs_of_nonneg hc] using hcx

theorem disjoint_principal_phaseComplement (u : F) :
    Disjoint (OrderIdeal.principal u).toSubmodule (phaseComplement u) := by
  rw [Submodule.disjoint_def]
  intro x hx hy
  have h : |x| ⊓ |x| = 0 := disjoint_of_mem_principal_complement hx hy
  exact (abs_eq_zero_iff_zero x).mp (by simpa using h)

/-- The domain on which the phase can initially be defined by two explicit formulas. -/
def phaseDomain (u : F) : Submodule ℝ F :=
  (OrderIdeal.principal u).toSubmodule ⊔ phaseComplement u

theorem phaseDomain_orderDense {u : F} (hu : 0 ≤ u) {x : F} (hx : 0 < x) :
    ∃ w ∈ phaseDomain u, 0 < w ∧ w ≤ x := by
  have hmeet : 0 ≤ x ⊓ u := le_inf hx.le hu
  by_cases hz : x ⊓ u = 0
  · refine ⟨x, Submodule.mem_sup_right ?_, hx, le_rfl⟩
    apply mem_phaseComplement_iff.mpr
    simpa only [IsVLDisjoint, abs_of_nonneg hx.le, abs_of_nonneg hu] using hz
  · refine ⟨x ⊓ u, Submodule.mem_sup_left ?_, lt_of_le_of_ne hmeet (Ne.symm hz), inf_le_left⟩
    exact (OrderIdeal.principal u).solid (OrderIdeal.self_mem_principal u) hmeet inf_le_right

/-- Addition identifies the external direct sum with the initial domain. -/
noncomputable def phaseDomainEquiv (u : F) :
    (↥(OrderIdeal.principal u).toSubmodule × ↥(phaseComplement u)) ≃ₗ[ℝ] ↥(phaseDomain u) := by
  let I := (OrderIdeal.principal u).toSubmodule
  let J := phaseComplement u
  let T := I.subtype.coprod J.subtype
  have hi : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range,
      Submodule.ker_subtype, Submodule.ker_subtype, Submodule.prod_bot]
    rw [Submodule.range_subtype, Submodule.range_subtype]
    exact disjoint_principal_phaseComplement u
  have hR : LinearMap.range T = phaseDomain u := (Submodule.sup_eq_range I J).symm
  exact (LinearEquiv.ofInjective T hi).trans (LinearEquiv.ofEq _ _ hR)

theorem phaseDomainEquiv_apply (u : F)
    (x : ↥(OrderIdeal.principal u).toSubmodule × ↥(phaseComplement u)) :
    ((phaseDomainEquiv u x : phaseDomain u) : F) = (x.1 : F) + (x.2 : F) := rfl

/-- Glue a real-coordinate multiplier on the principal ideal to multiplication
by a real constant on its disjoint complement. -/
noncomputable def phaseCoordinateOnDomain (u : F)
    (R : ↥(OrderIdeal.principal u).toSubmodule →ₗ[ℝ] ↥(OrderIdeal.principal u).toSubmodule)
    (c : ℝ) : ↥(phaseDomain u) →ₗ[ℝ] F :=
  (((OrderIdeal.principal u).toSubmodule.subtype.comp R).coprod
    (c • (phaseComplement u).subtype)).comp (phaseDomainEquiv u).symm.toLinearMap

theorem phaseCoordinateOnDomain_add (u : F)
    (R : ↥(OrderIdeal.principal u).toSubmodule →ₗ[ℝ] ↥(OrderIdeal.principal u).toSubmodule)
    (c : ℝ) (i : ↥(OrderIdeal.principal u).toSubmodule) (j : ↥(phaseComplement u)) :
    phaseCoordinateOnDomain u R c (phaseDomainEquiv u (i, j)) = (R i : F) + c • (j : F) := by
  simp [phaseCoordinateOnDomain]

theorem phaseCoordinateOnDomain_abs_le (u : F)
    (R : ↥(OrderIdeal.principal u).toSubmodule →ₗ[ℝ] ↥(OrderIdeal.principal u).toSubmodule)
    (hR : ∀ i, |(R i : F)| ≤ |(i : F)|) {c : ℝ} (hc : |c| ≤ 1) (x : phaseDomain u) :
    |phaseCoordinateOnDomain u R c x| ≤ |(x : F)| := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (phaseDomainEquiv u).surjective x
  have h₁ := isVLDisjoint_comm.mp (disjoint_of_mem_principal_complement i.property j.property)
  have h₂ := isVLDisjoint_comm.mp (disjoint_of_mem_principal_complement (R i).property j.property)
  rw [phaseCoordinateOnDomain_add, phaseDomainEquiv_apply, abs_add_of_isVLDisjoint (h₂.smul_right c),
    abs_add_of_isVLDisjoint h₁, abs_smul']
  exact add_le_add (hR i) (by simpa using smul_le_smul_of_nonneg_right hc (abs_nonneg (j : F)))

end CyclicityPalo
