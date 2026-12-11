module

public import BanLatPort.ComplexBanachLattice.Modulus.FunctionalCalculus
public import BanLatPort.Examples.CofK.Basic
public import Mathlib.Tactic

/-! # Real coordinates of the phase on a principal ideal

Kakutani's real representation sends the generating modulus to the constant
one. Its two real coordinates therefore give a pair of commuting central
multipliers with sum of squares equal to the identity.
-/

@[expose] public section

namespace CyclicityPalo

open VectorLattice

variable {F : Type*} [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
  [VectorLattice F] [IsUniformlyCompleteVectorLattice F]

/-- Real and imaginary multiplier coordinates, including the identities
expressing their inverse and the preservation of the complex modulus. -/
structure PhaseCoordinates (x y u : F) where
  re : F →ₗ[ℝ] F
  im : F →ₗ[ℝ] F
  re_abs (v : F) : |re v| ≤ |v|
  im_abs (v : F) : |im v| ≤ |v|
  re_unit : re u = x
  im_unit : im u = y
  commute (v : F) : re (im v) = im (re v)
  sum_sq (v : F) : re (re v) + im (im v) = v
  preserve (v w : F) : complexModulus (re v - im w) (im v + re w) = complexModulus v w

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Multiplication by a real continuous function as a real-linear operator. -/
noncomputable def realFunctionMultiplier (r : C(K, ℝ)) : C(K, ℝ) →ₗ[ℝ] C(K, ℝ) where
  toFun f := r * f
  map_add' f g := mul_add r f g
  map_smul' c f := by ext t; change r t * (c * f t) = c * (r t * f t); ring

/-- Pull back pointwise multiplication by the real coordinate `r`. -/
noncomputable def representedRealMultiplier (e : VecLatEquiv F C(K, ℝ)) (r : C(K, ℝ)) :
    F →ₗ[ℝ] F :=
  e.toLinearEquiv.symm.toLinearMap.comp ((realFunctionMultiplier r).comp e.toLinearMap)

omit [IsUniformlyCompleteVectorLattice F] [CompactSpace K] in
theorem representedRealMultiplier_apply (e : VecLatEquiv F C(K, ℝ)) (r : C(K, ℝ))
    (v : F) : e (representedRealMultiplier e r v) = r * e v := by
  exact e.toLinearEquiv.apply_symm_apply (r * e v)

/-- A represented real lattice admits the phase of a vector whose modulus
is represented by the constant one. -/
noncomputable def phaseCoordinatesOfKakutani (e : VecLatEquiv F C(K, ℝ)) (x y u : F)
    (hu : e u = 1) (hm : complexModulus x y = u) : PhaseCoordinates x y u := by
  letI : IsUniformlyCompleteVectorLattice C(K, ℝ) :=
    isUniformlyCompleteVectorLattice_of_banachLattice _
  let A := representedRealMultiplier e (e x)
  let B := representedRealMultiplier e (e y)
  have hA (v : F) : e (A v) = e x * e v := representedRealMultiplier_apply _ _ _
  have hB (v : F) : e (B v) = e y * e v := representedRealMultiplier_apply _ _ _
  have hunit (t : K) : e x t ^ 2 + e y t ^ 2 = 1 := by
    have h := congrArg (fun f : C(K, ℝ) => f t) ((e.map_complexModulus x y).symm.trans
      ((congrArg e hm).trans hu))
    change complexModulus (e x) (e y) t = 1 at h
    rw [complexModulus_apply] at h
    have hr := Real.sq_sqrt (show 0 ≤ e x t ^ 2 + e y t ^ 2 by positivity)
    rwa [h, one_pow, eq_comm] at hr
  have bound (r : C(K, ℝ)) (hr : ∀ t, |r t| ≤ 1) (v : F) :
      |representedRealMultiplier e r v| ≤ |v| := by
    apply (e.toOrderIso.le_iff_le).mp
    change e.toVecLatHom |representedRealMultiplier e r v| ≤ e.toVecLatHom |v|
    rw [e.toVecLatHom.map_abs, e.toVecLatHom.map_abs]
    change |e (representedRealMultiplier e r v)| ≤ |e v|
    rw [representedRealMultiplier_apply]
    intro t
    change |r t * e v t| ≤ |e v t|
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_right (hr t) (abs_nonneg (e v t))
  have ha (t : K) : |e x t| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [hunit t, sq_nonneg (e y t)]
  have hb (t : K) : |e y t| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [hunit t, sq_nonneg (e x t)]
  refine ⟨A, B, bound _ ha, bound _ hb, ?_, ?_, ?_, ?_, ?_⟩
  · apply e.toLinearEquiv.injective
    change e (A u) = e x
    rw [hA, hu, mul_one]
  · apply e.toLinearEquiv.injective
    change e (B u) = e y
    rw [hB, hu, mul_one]
  · intro v
    apply e.toLinearEquiv.injective
    change e (A (B v)) = e (B (A v))
    rw [hA, hB, hB, hA, mul_left_comm]
  · intro v
    apply e.toLinearEquiv.injective
    change e.toLinearMap (A (A v) + B (B v)) = e v
    rw [map_add]
    change e (A (A v)) + e (B (B v)) = e v
    rw [hA, hA, hB, hB]
    ext t
    change e x t * (e x t * e v t) + e y t * (e y t * e v t) = e v t
    linear_combination (e v t) * (hunit t)
  · intro v w
    apply e.toLinearEquiv.injective
    change e (complexModulus (A v - B w) (B v + A w)) = e (complexModulus v w)
    rw [e.map_complexModulus, e.map_complexModulus]
    ext t
    change complexModulus (e.toLinearMap (A v - B w)) (e.toLinearMap (B v + A w)) t = _
    rw [map_sub, map_add]
    change complexModulus (e (A v) - e (B w)) (e (B v) + e (A w)) t = _
    rw [hA, hB, hB, hA, complexModulus_apply, complexModulus_apply]
    congr 1
    change (e x t * e v t - e y t * e w t) ^ 2 + (e y t * e v t + e x t * e w t) ^ 2 = _
    linear_combination (e v t ^ 2 + e w t ^ 2) * (hunit t)

/-- Principal-ideal phase data expressed in the original ambient order and modulus. -/
structure PrincipalPhase (x y u : F) where
  re : ↥(OrderIdeal.principal u).toSubmodule →ₗ[ℝ] ↥(OrderIdeal.principal u).toSubmodule
  im : ↥(OrderIdeal.principal u).toSubmodule →ₗ[ℝ] ↥(OrderIdeal.principal u).toSubmodule
  re_abs (v) : |(re v : F)| ≤ |(v : F)|
  im_abs (v) : |(im v : F)| ≤ |(v : F)|
  re_unit : (re ⟨u, OrderIdeal.self_mem_principal u⟩ : F) = x
  im_unit : (im ⟨u, OrderIdeal.self_mem_principal u⟩ : F) = y
  commute (v) : re (im v) = im (re v)
  sum_sq (v) : re (re v) + im (im v) = v
  preserve (v w) : complexModulus ((re v : F) - (im w : F)) ((im v : F) + (re w : F)) =
    complexModulus (v : F) (w : F)

/-- Every nonzero generating modulus provides its own represented phase coordinates. -/
noncomputable def principalPhaseOfModulus (x y u : F) (hu : 0 < u)
    (hm : complexModulus x y = u) : PrincipalPhase x y u := by
  letI := OrderIdeal.principalNormedAddCommGroup u
  letI : Lattice ↥(OrderIdeal.principal u) := OrderIdeal.instLatticePrincipal u
  letI : IsOrderedAddMonoid ↥(OrderIdeal.principal u) := OrderIdeal.instIsOrderedAddMonoidPrincipal u
  letI : AMSpaceWithUnit ↥(OrderIdeal.principal u) := OrderIdeal.principalAMSpaceWithUnit hu.le
    (IsUniformlyCompleteVectorLattice.complete_principal u hu)
  letI : IsUniformlyCompleteVectorLattice ↥(OrderIdeal.principal u) :=
    isUniformlyCompleteVectorLattice_of_banachLattice _
  have mx : x ∈ OrderIdeal.principal u := OrderIdeal.mem_principal.mpr
    ⟨1, zero_le_one, by
      rw [one_smul, abs_of_nonneg hu.le]
      exact (abs_le_complexModulus_left x y).trans_eq hm⟩
  have my : y ∈ OrderIdeal.principal u := OrderIdeal.mem_principal.mpr
    ⟨1, zero_le_one, by
      rw [one_smul, abs_of_nonneg hu.le]
      exact (abs_le_complexModulus_right x y).trans_eq hm⟩
  let a : ↥(OrderIdeal.principal u) := ⟨x, mx⟩
  let b : ↥(OrderIdeal.principal u) := ⟨y, my⟩
  let v : ↥(OrderIdeal.principal u) := ⟨u, OrderIdeal.self_mem_principal u⟩
  let e := (OrderIdeal.principalKakutaniEquiv hu).toVecLatEquiv
  have hv : e v = 1 := by
    ext t
    exact t.map_unit
  let j := (OrderIdeal.principal u).subtype
  have hab : complexModulus a b = v := Subtype.ext ((j.map_complexModulus a b).trans hm)
  let C := phaseCoordinatesOfKakutani e a b v hv hab
  refine ⟨C.re, C.im, C.re_abs, C.im_abs, congrArg Subtype.val C.re_unit,
    congrArg Subtype.val C.im_unit, C.commute, C.sum_sq, ?_⟩
  intro i k
  calc
    _ = j (complexModulus (C.re i - C.im k) (C.im i + C.re k)) :=
      (j.map_complexModulus _ _).symm
    _ = j (complexModulus i k) := congrArg j (C.preserve i k)
    _ = _ := j.map_complexModulus _ _

end CyclicityPalo
