module

public import PhaseGlobal
public import FilterProofs

/-! # The modulus-preserving complex phase isometry -/

@[expose] public section

namespace CyclicityPalo

open CyclicityFilter VectorLattice

section CoordinateAction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]

/-- Assemble two real coordinates in the given complexification. -/
def phaseJoin (j : F →ₗᵢ[ℝ] E) (a b : F) : E := j a + Complex.I • j b

omit [IsScalarTower ℝ ℂ E] [Lattice F] in
private theorem phaseJoin_add (j : F →ₗᵢ[ℝ] E) (a b c d : F) :
    phaseJoin j a b + phaseJoin j c d = phaseJoin j (a + c) (b + d) := by
  simp only [phaseJoin, map_add, smul_add]
  abel

omit [Lattice F] in
private theorem phaseJoin_smul (j : F →ₗᵢ[ℝ] E) (t : ℂ) (a b : F) :
    t • phaseJoin j a b = phaseJoin j (t.re • a - t.im • b) (t.im • a + t.re • b) :=
  scalar_times_parts t a b

noncomputable def phaseCoordinateAction (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j)
    (A B : F →ₗ[ℝ] F) (z : E) : E :=
  let t := parts j hL z
  phaseJoin j (A t.1 - B t.2) (B t.1 + A t.2)

omit [IsScalarTower ℝ ℂ E] in
theorem phaseCoordinateAction_join (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j)
    (A B : F →ₗ[ℝ] F) (a b : F) :
    phaseCoordinateAction j hL A B (phaseJoin j a b) = phaseJoin j (A a - B b) (B a + A b) := by
  simp only [phaseCoordinateAction, parts_of_eq hL (show phaseJoin j a b = _ from rfl)]

/-- Complex-linear action of a pair of real linear multipliers. -/
noncomputable def complexPhaseMap (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j)
    (A B : F →ₗ[ℝ] F) : E →ₗ[ℂ] E where
  toFun := phaseCoordinateAction j hL A B
  map_add' z w := by
    obtain ⟨⟨a,b⟩, hz, _⟩ := hL.unique_parts z
    obtain ⟨⟨c,d⟩, hw, _⟩ := hL.unique_parts w
    change z = phaseJoin j a b at hz
    change w = phaseJoin j c d at hw
    rw [hz, hw]
    simp only [phaseJoin_add, phaseCoordinateAction_join, map_add]
    congr 1 <;> abel
  map_smul' t z := by
    obtain ⟨⟨a,b⟩, hz, _⟩ := hL.unique_parts z
    change z = phaseJoin j a b at hz
    rw [hz]
    simp only [phaseJoin_smul, phaseCoordinateAction_join, RingHom.id_apply, map_add, map_sub,
      map_smul]
    congr 1 <;> module

theorem complexPhaseMap_join (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j)
    (A B : F →ₗ[ℝ] F) (a b : F) :
    complexPhaseMap j hL A B (phaseJoin j a b) = phaseJoin j (A a - B b) (B a + A b) :=
  phaseCoordinateAction_join j hL A B a b

theorem complexPhaseMap_surjective (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j)
    (A B : F →ₗ[ℝ] F) (hcomm : ∀ a, A (B a) = B (A a))
    (hsq : ∀ a, A (A a) + B (B a) = a) : Function.Surjective (complexPhaseMap j hL A B) := by
  intro z
  obtain ⟨⟨a,b⟩, hz, _⟩ := hL.unique_parts z
  refine ⟨phaseJoin j (A a + B b) (A b - B a), ?_⟩
  rw [complexPhaseMap_join, hz]
  change phaseJoin j _ _ = phaseJoin j a b
  congr 1
  · calc
      _ = A (A a) + B (B a) := by rw [map_add, map_sub, hcomm b]; abel
      _ = a := hsq a
  · calc
      _ = A (A b) + B (B b) := by rw [map_add, map_sub, hcomm a]; abel
      _ = b := hsq b

omit [IsScalarTower ℝ ℂ E] in
private theorem conjE_phaseJoin (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j) (a b : F) :
    conjE j hL (phaseJoin j a b) = phaseJoin j a (-b) := by
  rw [conjE_of_parts hL (show phaseJoin j a b = j a + Complex.I • j b from rfl)]
  simp [phaseJoin, sub_eq_add_neg]

theorem complexPhaseMap_conj_sandwich (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j)
    (A B : F →ₗ[ℝ] F) (hcomm : ∀ a, A (B a) = B (A a))
    (hsq : ∀ a, A (A a) + B (B a) = a) (z : E) :
    complexPhaseMap j hL A B (conjE j hL (complexPhaseMap j hL A B z)) = conjE j hL z := by
  obtain ⟨⟨a,b⟩, hz, _⟩ := hL.unique_parts z
  change z = phaseJoin j a b at hz
  rw [hz, complexPhaseMap_join, conjE_phaseJoin, complexPhaseMap_join, conjE_phaseJoin]
  congr 1
  · calc
      _ = A (A a) + B (B a) := by rw [map_sub, map_neg, map_add, hcomm b]; abel
      _ = a := hsq a
  · calc
      _ = -(A (A b) + B (B b)) := by rw [map_sub, map_neg, map_add, hcomm a]; abel
      _ = -b := congrArg Neg.neg (hsq b)

end CoordinateAction

section PhaseIsometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [ConditionallyCompleteLattice F]
  [IsOrderedAddMonoid F] [BanachLattice F]

/-- In a complex Banach lattice whose real part is Dedekind complete, there
is a complex-linear isometric automorphism sending `|z|` to `z`. Both the
automorphism and its inverse preserve the lattice modulus pointwise. -/
theorem exists_modulus_preserving_phase (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j)
    (z : E) : ∃ U : E ≃ₗᵢ[ℂ] E, U (j (latticeAbs j hL z)) = z ∧
      (∀ w, latticeAbs j hL (U w) = latticeAbs j hL w) ∧
      (∀ w, latticeAbs j hL (U.symm w) = latticeAbs j hL w) ∧
      ∀ w, conjE j hL (U w) = U.symm (conjE j hL w) := by
  let : IsUniformlyCompleteVectorLattice F := isUniformlyCompleteVectorLattice_of_banachLattice F
  by_cases hz0 : z = 0
  · subst z
    have h0 : latticeAbs j hL 0 = 0 := norm_eq_zero.mp (by rw [norm_latticeAbs, norm_zero])
    refine ⟨LinearIsometryEquiv.refl ℂ E, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    simp [h0]
  have hmod (a b : F) : latticeAbs j hL (phaseJoin j a b) = complexModulus a b :=
    (latticeAbs_isLUB hL (show phaseJoin j a b = j a + Complex.I • j b from rfl)).unique
      (complexModulus_isLUB _ _)
  let u := latticeAbs j hL z
  have hu : 0 < u := lt_of_le_of_ne (latticeAbs_nonneg j hL z) (by
    intro heq
    apply hz0
    apply norm_eq_zero.mp
    rw [← norm_latticeAbs j hL]
    change ‖u‖ = 0
    rw [← heq, norm_zero])
  obtain ⟨⟨a,b⟩, hz, _⟩ := hL.unique_parts z
  change z = phaseJoin j a b at hz
  have hm : complexModulus a b = u := (hmod a b).symm.trans (congrArg (latticeAbs j hL) hz.symm)
  obtain ⟨C⟩ := exists_global_phase_coordinates a b u hu hm
  let T := complexPhaseMap j hL C.re C.im
  have habs (w : E) : latticeAbs j hL (T w) = latticeAbs j hL w := by
    obtain ⟨⟨p,q⟩, hw, _⟩ := hL.unique_parts w
    change w = phaseJoin j p q at hw
    rw [hw, show T (phaseJoin j p q) = _ from complexPhaseMap_join j hL C.re C.im p q,
      hmod, hmod, C.preserve]
  let I : E →ₗᵢ[ℂ] E := {
    toLinearMap := T
    norm_map' := fun w => (norm_latticeAbs j hL (T w)).symm.trans
      ((congrArg norm (habs w)).trans (norm_latticeAbs j hL w)) }
  let U := LinearIsometryEquiv.ofSurjective I (complexPhaseMap_surjective j hL C.re C.im C.commute C.sum_sq)
  refine ⟨U, ?_, habs, fun w => ?_, fun w => ?_⟩
  · change T (j u) = z
    have hu0 : j u = phaseJoin j u 0 := by simp [phaseJoin]
    rw [hu0, show T (phaseJoin j u 0) = _ from complexPhaseMap_join j hL C.re C.im u 0,
      map_zero, map_zero, sub_zero, add_zero, C.re_unit, C.im_unit, ← hz]
  · have h : latticeAbs j hL (U (U.symm w)) = latticeAbs j hL (U.symm w) := habs (U.symm w)
    rwa [U.apply_symm_apply, eq_comm] at h
  · apply U.injective
    rw [U.apply_symm_apply]
    exact complexPhaseMap_conj_sandwich j hL C.re C.im C.commute C.sum_sq w

/-- In the bounded operator algebra the phase is a torsion with the
prescribed value on the positive modulus. -/
theorem exists_torsion_phase (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j) (z : E) :
    ∃ U : (E →L[ℂ] E)ˣ, IsTorsion j hL U ∧
      (U : E →L[ℂ] E) (j (latticeAbs j hL z)) = z := by
  obtain ⟨V, hz, hV, _, hC⟩ := exists_modulus_preserving_phase j hL z
  exact ⟨V.toContinuousLinearEquiv.toUnit, ⟨hV, hC⟩, hz⟩

/-- Every integer power of the phase and its inverse preserves the modulus.
The operator-algebra unit is the form used for conjugating resolvents. -/
theorem exists_phase_unit (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j) (z : E) :
    ∃ U : (E →L[ℂ] E)ˣ, (U : E →L[ℂ] E) (j (latticeAbs j hL z)) = z ∧
      (∀ k : ℤ, ∀ w : E, latticeAbs j hL ((↑(U ^ k) : E →L[ℂ] E) w) = latticeAbs j hL w) ∧
      ∀ k : ℤ, ‖(↑(U ^ k) : E →L[ℂ] E)‖ ≤ 1 := by
  obtain ⟨V, hz, hV, hI, _⟩ := exists_modulus_preserving_phase j hL z
  let U := V.toContinuousLinearEquiv.toUnit
  have hnat (W : (E →L[ℂ] E)ˣ)
      (hW : ∀ w : E, latticeAbs j hL ((W : E →L[ℂ] E) w) = latticeAbs j hL w) :
      ∀ n : ℕ, ∀ w : E, latticeAbs j hL ((↑(W ^ n) : E →L[ℂ] E) w) = latticeAbs j hL w := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      rw [pow_succ', Units.val_mul, ContinuousLinearMap.mul_apply, hW, ih]
  have hpow (k : ℤ) (w : E) :
      latticeAbs j hL ((↑(U ^ k) : E →L[ℂ] E) w) = latticeAbs j hL w := by
    cases k with
    | ofNat n => exact hnat U hV n w
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow]
      exact hnat U⁻¹ hI (n + 1) w
  refine ⟨U, hz, hpow, fun k => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  rw [one_mul, ← norm_latticeAbs j hL ((↑(U ^ k) : E →L[ℂ] E) w), hpow, norm_latticeAbs]

end PhaseIsometry

end CyclicityPalo
