module

public import OrderLiftProofs
public import BanLatPort.ComplexBanachLattice.Complexification.Basic

@[expose] public section

namespace CyclicityPalo

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [BanachLattice X]

local instance : IsUniformlyCompleteVectorLattice X := isUniformlyCompleteVectorLattice_of_banachLattice X

/-- Real-axis inclusion in the canonical complexification of a real Banach lattice. -/
def complexRealAxis : X →ₗᵢ[ℝ] Complexification X where
  toFun x := ⟨x, 0⟩
  map_add' x y := by apply Complexification.ext <;> simp
  map_smul' c x := by
    change (⟨c • x, 0⟩ : Complexification X) = (c : ℂ) • ⟨x, 0⟩
    apply Complexification.ext
    · change c • x = (c : ℂ).re • x - (c : ℂ).im • (0:X)
      simp
    · change 0 = (c : ℂ).im • x + (c : ℂ).re • (0:X)
      simp
  norm_map' x := by
    change ‖VectorLattice.complexModulus x 0‖ = ‖x‖
    rw [VectorLattice.complexModulus_zero_right, norm_abs_eq_norm]

theorem complexRealAxis_mk (u v : X) :
    complexRealAxis u + Complex.I • complexRealAxis v = (⟨u,v⟩ : Complexification X) := by
  apply Complexification.ext <;> simp [complexRealAxis]

theorem complexRealAxis_isLatticeComplexification :
    IsLatticeComplexification (complexRealAxis (X := X)) where
  unique_parts z := ⟨(z.re, z.im), (complexRealAxis_mk _ _).symm, by
    rintro ⟨u,v⟩ he
    rw [complexRealAxis_mk] at he
    exact Prod.ext (congrArg Complexification.re he).symm (congrArg Complexification.im he).symm⟩
  modulus_norm u v := ⟨VectorLattice.complexModulus u v, VectorLattice.complexModulus_isLUB u v, by
    rw [complexRealAxis_mk]; rfl⟩

/-- The complex operator with real and imaginary operator blocks `P` and `Q`. -/
def complexBlock (P Q : X →L[ℝ] X) : Complexification X →L[ℂ] Complexification X := by
  let B : Complexification X →ₗ[ℂ] Complexification X :=
    { toFun := fun z => ⟨P z.re - Q z.im, Q z.re + P z.im⟩
      map_add' := by intro z w; apply Complexification.ext <;> simp <;> abel
      map_smul' := by intro c z; apply Complexification.ext <;> simp <;> module }
  refine B.mkContinuous (2 * (‖P‖ + ‖Q‖)) fun z => ?_
  have hr : ‖z.re‖ ≤ ‖z‖ := VectorLattice.norm_le_norm_complexModulus_left z.re z.im
  have hi : ‖z.im‖ ≤ ‖z‖ := VectorLattice.norm_le_norm_complexModulus_right z.re z.im
  have hP (x : X) (hx : ‖x‖ ≤ ‖z‖) : ‖P x‖ ≤ ‖P‖ * ‖z‖ :=
    (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg P))
  have hQ (x : X) (hx : ‖x‖ ≤ ‖z‖) : ‖Q x‖ ≤ ‖Q‖ * ‖z‖ :=
    (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg Q))
  calc
    ‖B z‖ ≤ ‖P z.re - Q z.im‖ + ‖Q z.re + P z.im‖ :=
      VectorLattice.norm_complexModulus_le_add_norm _ _
    _ ≤ (‖P z.re‖ + ‖Q z.im‖) + (‖Q z.re‖ + ‖P z.im‖) :=
      add_le_add (norm_sub_le _ _) (norm_add_le _ _)
    _ ≤ 2 * (‖P‖ + ‖Q‖) * ‖z‖ := by
      nlinarith [hP _ hr, hP _ hi, hQ _ hr, hQ _ hi]

@[simp] theorem complexBlock_re (P Q : X →L[ℝ] X) (z : Complexification X) :
    (complexBlock P Q z).re = P z.re - Q z.im := rfl

@[simp] theorem complexBlock_im (P Q : X →L[ℝ] X) (z : Complexification X) :
    (complexBlock P Q z).im = Q z.re + P z.im := rfl

theorem complexBlock_norm_le (P Q : X →L[ℝ] X) :
    ‖complexBlock P Q‖ ≤ 2 * (‖P‖ + ‖Q‖) := by
  unfold complexBlock
  apply LinearMap.mkContinuous_norm_le
  positivity

theorem complexBlock_mul (P Q U V : X →L[ℝ] X) :
    complexBlock P Q * complexBlock U V = complexBlock (P * U - Q * V) (Q * U + P * V) := by
  apply ContinuousLinearMap.ext
  intro z
  change complexBlock P Q (complexBlock U V z) = _
  apply Complexification.ext <;> simp <;> abel

theorem complexBlock_add (P Q U V : X →L[ℝ] X) :
    complexBlock (P + U) (Q + V) = complexBlock P Q + complexBlock U V := by
  apply ContinuousLinearMap.ext
  intro z
  apply Complexification.ext <;> simp <;> abel

theorem complexBlock_zero : complexBlock (0 : X →L[ℝ] X) 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro z
  apply Complexification.ext <;> simp

theorem complexBlock_one : complexBlock (1 : X →L[ℝ] X) 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro z
  apply Complexification.ext <;> simp

theorem complexBlock_smul (c : ℂ) (P Q : X →L[ℝ] X) :
    complexBlock (c.re • P - c.im • Q) (c.im • P + c.re • Q) = c • complexBlock P Q := by
  apply ContinuousLinearMap.ext
  intro z
  apply Complexification.ext <;> simp <;> module

end

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [HasSolidNorm F]

variable (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j)

/-- Real and imaginary blocks of a complex operator, obtained by restriction to the real axis. -/
def operatorRe (T : E →L[ℂ] E) : F →L[ℝ] F :=
  ((ContinuousLinearMap.fst ℝ F F).comp (latticeParts j hL)).comp
    ((T.restrictScalars ℝ).comp j.toContinuousLinearMap)

def operatorIm (T : E →L[ℂ] E) : F →L[ℝ] F :=
  ((ContinuousLinearMap.snd ℝ F F).comp (latticeParts j hL)).comp
    ((T.restrictScalars ℝ).comp j.toContinuousLinearMap)

theorem operatorBlocks_axis (T : E →L[ℂ] E) (u : F) :
    T (j u) = j (operatorRe j hL T u) + Complex.I • j (operatorIm j hL T u) :=
  latticeParts_spec j hL _

theorem operatorBlocks_norm_le (T : E →L[ℂ] E) :
    ‖operatorRe j hL T‖ ≤ ‖T‖ ∧ ‖operatorIm j hL T‖ ≤ ‖T‖ := by
  have h (u : F) : ‖operatorRe j hL T u‖ ≤ ‖T‖ * ‖u‖ ∧
      ‖operatorIm j hL T u‖ ≤ ‖T‖ * ‖u‖ := by
    have hp := norm_parts_le j hL (operatorRe j hL T u) (operatorIm j hL T u)
    rw [← operatorBlocks_axis j hL T u] at hp
    have ht := T.le_opNorm (j u)
    rw [j.norm_map] at ht
    exact ⟨hp.1.trans ht, hp.2.trans ht⟩
  exact ⟨ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun u => (h u).1),
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun u => (h u).2)⟩

theorem operatorBlocks_of_axis (T : E →L[ℂ] E) (P Q : F →L[ℝ] F)
    (h : ∀ u, T (j u) = j (P u) + Complex.I • j (Q u)) :
    operatorRe j hL T = P ∧ operatorIm j hL T = Q := by
  have hparts (u : F) : latticeParts j hL (T (j u)) = (P u, Q u) := by
    rw [h, latticeParts_mk]
  exact ⟨ContinuousLinearMap.ext (fun u => congrArg Prod.fst (hparts u)),
    ContinuousLinearMap.ext (fun u => congrArg Prod.snd (hparts u))⟩

theorem operatorBlocks_apply (T : E →L[ℂ] E) (u v : F) :
    T (j u + Complex.I • j v) =
      j (operatorRe j hL T u - operatorIm j hL T v) +
        Complex.I • j (operatorIm j hL T u + operatorRe j hL T v) := by
  rw [map_add, map_smul, operatorBlocks_axis j hL T u, operatorBlocks_axis j hL T v]
  simp only [map_sub, map_add, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
  abel

theorem operatorBlocks_mul (T S : E →L[ℂ] E) :
    operatorRe j hL (T*S) = operatorRe j hL T * operatorRe j hL S - operatorIm j hL T * operatorIm j hL S ∧
      operatorIm j hL (T*S) = operatorIm j hL T * operatorRe j hL S + operatorRe j hL T * operatorIm j hL S := by
  apply operatorBlocks_of_axis
  intro u
  change T (S (j u)) = _
  rw [operatorBlocks_axis j hL S u]
  exact operatorBlocks_apply j hL T _ _

theorem operatorBlocks_add (T S : E →L[ℂ] E) :
    operatorRe j hL (T+S) = operatorRe j hL T + operatorRe j hL S ∧
      operatorIm j hL (T+S) = operatorIm j hL T + operatorIm j hL S := by
  apply operatorBlocks_of_axis
  intro u
  change T (j u) + S (j u) = _
  rw [operatorBlocks_axis j hL T u, operatorBlocks_axis j hL S u]
  simp only [add_apply, map_add, smul_add]
  abel

theorem operatorBlocks_zero :
    operatorRe j hL 0 = 0 ∧ operatorIm j hL 0 = 0 := by
  apply operatorBlocks_of_axis
  intro u
  simp

theorem operatorBlocks_one :
    operatorRe j hL 1 = 1 ∧ operatorIm j hL 1 = 0 := by
  apply operatorBlocks_of_axis
  intro u
  simp

theorem operatorBlocks_smul (c : ℂ) (T : E →L[ℂ] E) :
    operatorRe j hL (c • T) = c.re • operatorRe j hL T - c.im • operatorIm j hL T ∧
      operatorIm j hL (c • T) = c.im • operatorRe j hL T + c.re • operatorIm j hL T := by
  apply operatorBlocks_of_axis
  intro u
  change c • T (j u) = _
  rw [operatorBlocks_axis j hL T u]
  exact scalar_times_parts c _ _

variable {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [BanachLattice X]

/-- A real algebra action on the operator blocks induces a complex algebra action
on the complexification of the target real Banach lattice. -/
def blockExtension (φ : (F →L[ℝ] F) →ₐ[ℝ] (X →L[ℝ] X)) :
    (E →L[ℂ] E) →ₐ[ℂ] (Complexification X →L[ℂ] Complexification X) where
  toFun T := complexBlock (φ (operatorRe j hL T)) (φ (operatorIm j hL T))
  map_zero' := by rw [(operatorBlocks_zero j hL).1, (operatorBlocks_zero j hL).2, map_zero, complexBlock_zero]
  map_one' := by rw [(operatorBlocks_one j hL).1, (operatorBlocks_one j hL).2, map_one, map_zero, complexBlock_one]
  map_add' T S := by
    rw [(operatorBlocks_add j hL T S).1, (operatorBlocks_add j hL T S).2,
      map_add, map_add, complexBlock_add]
  map_mul' T S := by
    rw [(operatorBlocks_mul j hL T S).1, (operatorBlocks_mul j hL T S).2,
      map_sub, map_add, map_mul, map_mul, map_mul, map_mul, complexBlock_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, (operatorBlocks_smul j hL c 1).1, (operatorBlocks_smul j hL c 1).2,
      map_sub, map_add, map_smul, map_smul, map_smul, map_smul, complexBlock_smul,
      (operatorBlocks_one j hL).1, (operatorBlocks_one j hL).2, map_one, map_zero, complexBlock_one,
      Algebra.algebraMap_eq_smul_one]

theorem blockExtension_norm_le (φ : (F →L[ℝ] F) →ₐ[ℝ] (X →L[ℝ] X))
    (hφ : ∀ A, ‖φ A‖ ≤ ‖A‖) (T : E →L[ℂ] E) : ‖blockExtension j hL φ T‖ ≤ 4 * ‖T‖ := by
  have hp := operatorBlocks_norm_le j hL T
  apply (complexBlock_norm_le _ _).trans
  linarith [(hφ (operatorRe j hL T)).trans hp.1, (hφ (operatorIm j hL T)).trans hp.2]

end
end CyclicityPalo
