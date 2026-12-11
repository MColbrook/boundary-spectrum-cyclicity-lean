module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.UnitInterval
public import Mathlib.Tactic

/-! # The Volterra operator in Section 4

For any complex Banach space `G`, integration from zero defines the Volterra
operator on continuous `G`-valued functions on the unit interval. Taking
`G = C(𝕋, ℂ)` gives integration in the second coordinate of the example.
-/

@[expose] public section

namespace CyclicityPalo

open Set MeasureTheory
open scoped unitInterval Interval

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
  [IsScalarTower ℝ ℂ G] [CompleteSpace G]

noncomputable def intervalClamp : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one

theorem continuous_intervalClamp : Continuous intervalClamp := continuous_projIcc

theorem intervalClamp_coe (x : unitInterval) : intervalClamp x = x :=
  Set.projIcc_val _ x

omit [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G] in
theorem volterra_primitive_hasDerivAt (f : C(unitInterval, G)) (x : ℝ) :
    HasDerivAt (fun b : ℝ => ∫ t in (0 : ℝ)..b, f (intervalClamp t)) (f (intervalClamp x)) x := by
  have h := f.continuous.comp continuous_intervalClamp
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

/-- The indefinite integral as a continuous function on the closed interval. -/
noncomputable def volterraPrimitive (f : C(unitInterval, G)) : C(unitInterval, G) where
  toFun x := ∫ t in (0 : ℝ)..(x : ℝ), f (intervalClamp t)
  continuous_toFun := by
    have h : Continuous (fun b : ℝ => ∫ t in (0 : ℝ)..b, f (intervalClamp t)) :=
      continuous_iff_continuousAt.mpr fun x => (volterra_primitive_hasDerivAt f x).continuousAt
    exact h.comp continuous_subtype_val

omit [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G] in
theorem volterraPrimitive_bound (f : C(unitInterval, G)) (x : unitInterval) :
    ‖volterraPrimitive f x‖ ≤ (x : ℝ) * ‖f‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := (x : ℝ)) (C := ‖f‖) (f := fun t => f (intervalClamp t))
    (fun t _ => f.norm_coe_le_norm (intervalClamp t))
  simpa only [volterraPrimitive, ContinuousMap.coe_mk, sub_zero, abs_of_nonneg x.property.1,
    mul_comm] using h

/-- `J f(x) = ∫₀ˣ f(t) dt`, as a bounded complex-linear operator. -/
noncomputable def volterraOperator : C(unitInterval, G) →L[ℂ] C(unitInterval, G) := by
  let L : C(unitInterval, G) →ₗ[ℂ] C(unitInterval, G) := {
    toFun := volterraPrimitive
    map_add' := by
      intro f g
      ext x
      exact intervalIntegral.integral_add (μ := volume) (a := 0) (b := (x : ℝ))
        ((f.continuous.comp continuous_intervalClamp).intervalIntegrable _ _)
        ((g.continuous.comp continuous_intervalClamp).intervalIntegrable _ _)
    map_smul' := by
      intro c f
      ext x
      exact intervalIntegral.integral_smul (μ := volume) (a := 0) (b := (x : ℝ))
        c (fun t => f (intervalClamp t)) }
  refine L.mkContinuous 1 (fun f => ?_)
  rw [one_mul]
  apply ((L f).norm_le (norm_nonneg f)).mpr
  intro x
  apply (volterraPrimitive_bound f x).trans
  simpa only [one_mul] using mul_le_mul_of_nonneg_right x.property.2 (norm_nonneg f)

theorem volterraOperator_apply (f : C(unitInterval, G)) (x : unitInterval) :
    volterraOperator f x = ∫ t in (0 : ℝ)..(x : ℝ), f (intervalClamp t) := rfl

/-- The integral operator is injective, including at the endpoints of the interval. -/
theorem volterraOperator_injective : Function.Injective (volterraOperator (G := G)) := by
  change Function.Injective ⇑((volterraOperator (G := G)).toLinearMap)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro f hf
  change volterraOperator f = 0 at hf
  ext x
  have hzero (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      (∫ t in (0 : ℝ)..y, f (intervalClamp t)) = 0 :=
    congrArg (fun g : C(unitInterval, G) => g ⟨y, hy⟩) hf
  have hmatch : HasDerivWithinAt (fun _ : ℝ => (0 : G)) (f (intervalClamp x)) (Icc 0 1) (x : ℝ) :=
    (volterra_primitive_hasDerivAt f x).hasDerivWithinAt.congr (fun y hy => (hzero y hy).symm)
      (hzero x x.property).symm
  have hder := hmatch.derivWithin (uniqueDiffOn_Icc zero_lt_one _ x.property)
  simpa [intervalClamp_coe] using hder.symm

private theorem volterra_monomial_integral (n : ℕ) (x : ℝ) :
    (∫ t in (0 : ℝ)..x, t ^ n / (n.factorial : ℝ)) = x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const, integral_pow, zero_pow (Nat.succ_ne_zero n),
    sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, mul_inv_rev]
  ring

/-- Iterating the integral gives the sharp pointwise factorial estimate. -/
theorem volterraOperator_pow_bound (f : C(unitInterval, G)) (n : ℕ) (x : unitInterval) :
    ‖((volterraOperator (G := G)) ^ n) f x‖ ≤ (x : ℝ) ^ n / n.factorial * ‖f‖ := by
  induction n generalizing x with
  | zero => simpa using f.norm_coe_le_norm x
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, volterraOperator_apply]
    calc
      _ ≤ ∫ t in (0 : ℝ)..(x : ℝ), (t ^ n / (n.factorial : ℝ)) * ‖f‖ := by
        have hi : Continuous (fun t : ℝ => (t ^ n / (n.factorial : ℝ)) * ‖f‖) := by fun_prop
        apply intervalIntegral.norm_integral_le_of_norm_le x.property.1 _ (hi.intervalIntegrable _ _)
        apply Filter.Eventually.of_forall
        intro t ht
        have hI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.trans x.property.2⟩
        simpa [intervalClamp, Set.projIcc_of_mem, hI] using ih (⟨t, hI⟩ : unitInterval)
      _ = _ := by rw [intervalIntegral.integral_mul_const, volterra_monomial_integral]

/-- Integration of vectors constant in the interval variable gives the
monomial `x^n/n!` times the original vector. -/
theorem volterraOperator_pow_const (v : G) (n : ℕ) (x : unitInterval) :
    (volterraOperator ^ n) (ContinuousMap.const unitInterval v) x =
      ((x : ℝ) ^ n / n.factorial) • v := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, volterraOperator_apply]
    calc
      _ = ∫ t in (0 : ℝ)..(x : ℝ), (t ^ n / (n.factorial : ℝ)) • v := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le x.property.1] at ht
        have hI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans x.property.2⟩
        simpa only [intervalClamp, Set.projIcc_of_mem _ hI] using ih (⟨t, hI⟩ : unitInterval)
      _ = _ := by rw [intervalIntegral.integral_smul_const, volterra_monomial_integral]

/-- The factorial bound holds in the operator norm. -/
theorem norm_volterraOperator_pow_le (n : ℕ) :
    ‖(volterraOperator (G := G)) ^ n‖ ≤ 1 / n.factorial := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  apply ((volterraOperator ^ n) f).norm_le (by positivity) |>.mpr
  intro x
  apply (volterraOperator_pow_bound f n x).trans
  gcongr
  exact pow_le_one₀ x.property.1 x.property.2

/-- Every constant unit vector attains the upper estimate at the right endpoint. -/
theorem norm_volterraOperator_pow (v : G) (hv : ‖v‖ = 1) (n : ℕ) :
    ‖(volterraOperator (G := G)) ^ n‖ = 1 / n.factorial := by
  apply (norm_volterraOperator_pow_le n).antisymm
  let f := ContinuousMap.const unitInterval v
  have hf : ‖f‖ = 1 := by
    apply le_antisymm
    · apply (f.norm_le zero_le_one).mpr
      intro x
      exact hv.le
    · simpa only [f, ContinuousMap.const_apply, hv] using f.norm_coe_le_norm (1 : unitInterval)
  have he := (((volterraOperator ^ n) f).norm_coe_le_norm (1 : unitInterval)).trans
    ((volterraOperator ^ n).le_opNorm f)
  have ho : (((1 : unitInterval) : ℝ)) = 1 := rfl
  simpa only [f, volterraOperator_pow_const, ho, one_pow, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / n.factorial), hv, mul_one]
    using (show ‖(volterraOperator ^ n) (ContinuousMap.const unitInterval v) 1‖ ≤
      ‖(volterraOperator (G := G)) ^ n‖ from by simpa only [hf, mul_one] using he)

/-- Every eigenspace of the Volterra integral operator is zero. -/
theorem volterraOperator_eigenvector_eq_zero {c : ℂ} {f : C(unitInterval, G)}
    (hf : volterraOperator f = c • f) : f = 0 := by
  by_cases hc : c = 0
  · apply volterraOperator_injective
    simpa [hc] using hf
  · by_contra hne
    have hp (n : ℕ) : (volterraOperator ^ n) f = c ^ n • f := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hf, smul_smul, pow_succ]
    have hsmall := (Real.summable_pow_div_factorial ‖c‖⁻¹).tendsto_atTop_zero
    obtain ⟨n, hn⟩ := ((tendsto_order.mp hsmall).2 1 zero_lt_one).exists
    have ht := ((volterraOperator (G := G) ^ n).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (norm_volterraOperator_pow_le n) (norm_nonneg f))
    rw [hp, norm_smul, norm_pow] at ht
    have hle := (le_of_mul_le_mul_right ht (norm_pos_iff.mpr hne))
    have hpos : 0 < ‖c‖ ^ n := pow_pos (norm_pos_iff.mpr hc) _
    have hfac : 0 < (n.factorial : ℝ) := by positivity
    change ‖c‖⁻¹ ^ n / (n.factorial : ℝ) < 1 at hn
    rw [inv_pow, div_lt_iff₀ hfac, one_mul, inv_lt_iff_one_lt_mul₀ hpos] at hn
    rw [le_div_iff₀ hfac] at hle
    linarith

end CyclicityPalo
