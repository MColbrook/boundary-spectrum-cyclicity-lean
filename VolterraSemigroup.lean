module

public import VolterraExample
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # The generator of a product with a bounded exponential -/

@[expose] public section

set_option synthInstance.maxSize 512
set_option maxSynthPendingDepth 64
set_option synthInstance.maxHeartbeats 1000000

namespace CyclicityPalo

open Set NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E] [Nontrivial E]

noncomputable local instance : NormedAlgebra ℚ (E →L[ℂ] E) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

private theorem product_orbit_derivative (B : E →L[ℂ] E) {u : ℝ → E} {x y : E}
    (hzero : u 0 = x) (hder : HasDerivWithinAt u y (Ici 0) 0) :
    HasDerivWithinAt (fun t : ℝ => exp ((t:ℂ) • B) (u t)) (B x + y) (Ici 0) 0 := by
  have hb : HasDerivAt (fun t : ℝ => exp ((t:ℂ) • B)) B 0 := by
    have h := (hasDerivAt_exp_smul_const B (0:ℂ)).scomp (h:=fun t : ℝ => (t:ℂ))
      (0:ℝ) Complex.ofRealCLM.hasDerivAt
    first
    | simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul,
        zero_smul, exp_zero, one_mul] using! h
    | convert! h using 1 <;> simp [Function.comp_def]
  let L := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have hc := (L.hasFDerivAt.comp_hasDerivAt (0:ℝ) hb).hasDerivWithinAt (s:=Ici 0)
  have hh := hc.clm_apply hder
  have h0 : exp (((0:ℝ):ℂ) • B) y = y := by
    rw [Complex.ofReal_zero, zero_smul, exp_zero]
    rfl
  change HasDerivWithinAt (fun t : ℝ => exp ((t:ℂ) • B) (u t))
    (B (u 0) + exp (((0:ℝ):ℂ) • B) y) (Ici 0) 0 at hh
  rwa [hzero, h0] at hh

/-- Multiplication of an orbit family by `exp(tB)` adds `B` to its strong
generator, on the same domain. The reverse implication uses `exp(−tB)`. -/
theorem isGeneratorGraph_bounded_exponential {T : ℝ → E →L[ℂ] E}
    {D : Submodule ℂ (E × E)} (hT0 : T 0 = 1) (hD : IsGeneratorGraph T D) (B : E →L[ℂ] E) :
    IsGeneratorGraph (fun t => exp ((t:ℂ) • B) * T t) (addBoundedOperator D B) := by
  intro x y
  rw [mem_addBoundedOperator, hD]
  have hzero : T 0 x = x := by rw [hT0]; rfl
  constructor
  · intro h
    have hh := product_orbit_derivative B hzero h
    change HasDerivWithinAt (fun t : ℝ => exp ((t:ℂ) • B) (T t x)) y (Ici 0) 0
    simpa only [show B x + (y - B x) = y by abel] using hh
  · intro h
    have hzero' : (exp (((0:ℝ):ℂ) • B) * T 0) x = x := by simp [hT0]
    have hh := product_orbit_derivative (-B) hzero' h
    have he (t : ℝ) : exp ((t:ℂ) • -B) ((exp ((t:ℂ) • B) * T t) x) = T t x := by
      change (exp ((t:ℂ) • -B) * exp ((t:ℂ) • B)) (T t x) = _
      rw [smul_neg, ← exp_add_of_commute (Commute.refl ((t:ℂ) • B)).neg_left, neg_add_cancel, exp_zero]
      rfl
    simpa only [he, neg_apply, show -(B x) + y = y - B x by abel] using hh

open scoped unitInterval ComplexOrder

abbrev VolterraRealSpace := C(AngularCircle, C(unitInterval, ℝ))

instance : TopologicalLattice C(unitInterval, ℝ) where
  continuous_sup := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (C(unitInterval,ℝ) × C(unitInterval,ℝ)) × unitInterval =>
      p.1.1 p.2 ⊔ p.1.2 p.2)
    fun_prop
  continuous_inf := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : (C(unitInterval,ℝ) × C(unitInterval,ℝ)) × unitInterval =>
      p.1.1 p.2 ⊓ p.1.2 p.2)
    fun_prop

/-- The pointwise inclusion of the continuous real functions into the complex functions. -/
noncomputable def volterraRealEmbedding : VolterraRealSpace →ₗᵢ[ℝ] VolterraSpace where
  toLinearMap := ((Complex.ofRealCLM.compLeftContinuous ℝ unitInterval).compLeftContinuous
    ℝ AngularCircle).toLinearMap
  norm_map' f := by
    simp only [ContinuousMap.norm_eq_iSup_norm]
    congr 1
    funext θ
    congr 1
    funext x
    exact Complex.norm_real _

/-- Membership in the usual positive cone of complex continuous functions:
every value has zero imaginary part and nonnegative real part. -/
def volterraPointwiseNonneg (f : VolterraSpace) : Prop := ∀ θ x, 0 ≤ f θ x

private theorem scalar_nonneg_add {a b : ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a+b := by
  exact Complex.nonneg_iff.mpr ⟨add_nonneg ha.1 hb.1, by simp [← ha.2, ← hb.2]⟩

private theorem scalar_nonneg_mul {a b : ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a*b := by
  rw [Complex.eq_re_of_ofReal_le (r:=0) ha, Complex.eq_re_of_ofReal_le (r:=0) hb, ← Complex.ofReal_mul]
  exact Complex.zero_le_real.mpr (mul_nonneg ha.1 hb.1)

private theorem interval_nonneg {g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hg : ∀ t, 0 ≤ g t) :
    0 ≤ ∫ t in a..b, g t := by
  have he : g = fun t => ((g t).re : ℂ) := funext (fun t => Complex.eq_re_of_ofReal_le (r:=0) (hg t))
  calc
    (0:ℂ) ≤ ((∫ t in a..b, (g t).re : ℝ):ℂ) :=
      Complex.zero_le_real.mpr (intervalIntegral.integral_nonneg_of_forall hab (fun t => (hg t).1))
    _ = _ := (intervalIntegral.integral_ofReal.symm).trans (congrArg (fun u : ℝ → ℂ => ∫ t in a..b, u t) he.symm)

abbrev VolterraPositive (T : VolterraSpace →L[ℂ] VolterraSpace) :=
  ∀ f, volterraPointwiseNonneg f → volterraPointwiseNonneg (T f)

private theorem preservesRealCone_of_pointwise (T : VolterraSpace →L[ℂ] VolterraSpace) (hT : VolterraPositive T) :
    PreservesRealCone volterraRealEmbedding T := by
  intro u hu
  let g := T (volterraRealEmbedding u)
  have hg : volterraPointwiseNonneg g :=
    hT _ (fun θ x => Complex.zero_le_real.mpr (hu θ x))
  let v : VolterraRealSpace := ((Complex.reCLM.compLeftContinuous ℝ unitInterval).compLeftContinuous
    ℝ AngularCircle) g
  exact ⟨v,fun θ x => (hg θ x).1, by
    ext θ x
    exact Complex.eq_re_of_ofReal_le (r:=0) (hg θ x)⟩

private theorem positive_comp {T S : VolterraSpace →L[ℂ] VolterraSpace}
    (hT : VolterraPositive T) (hS : VolterraPositive S) : VolterraPositive (T*S) :=
  fun f hf => hT _ (hS f hf)

private theorem positive_powers {T : VolterraSpace →L[ℂ] VolterraSpace}
    (hT : VolterraPositive T) (n : ℕ) : VolterraPositive (T^n) := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih => rw [pow_succ]; exact positive_comp ih hT

private theorem positive_smul {T : VolterraSpace →L[ℂ] VolterraSpace}
    {a : ℂ} (ha : 0 ≤ a) (hT : VolterraPositive T) : VolterraPositive (a • T) :=
  fun f hf θ x => scalar_nonneg_mul ha (hT f hf θ x)

private theorem positive_series {P : ℕ → VolterraSpace →L[ℂ] VolterraSpace}
    (h : ∀ n, VolterraPositive (P n)) : VolterraPositive (∑' n, P n) := by
  classical
  by_cases hs : Summable P
  · intro f hf θ x
    let L := (ContinuousMap.evalCLM ℂ x).comp ((ContinuousMap.evalCLM ℂ θ).comp
      (ContinuousLinearMap.apply ℂ VolterraSpace f))
    apply (isClosed_Ici (a:=(0:ℂ))).mem_of_tendsto (L.continuous.continuousAt.tendsto.comp hs.hasSum)
    apply Filter.Eventually.of_forall
    intro s
    change 0 ≤ L (∑ n ∈ s, P n)
    rw [map_sum]
    induction s using Finset.induction_on with
    | empty => simp
    | insert n s hn ih => rw [Finset.sum_insert hn]; exact scalar_nonneg_add (h n f hf θ x) ih
  · rw [tsum_eq_zero_of_not_summable hs]
    exact fun _ _ _ _ => le_rfl

theorem fiberVolterra_positive : VolterraPositive (fiberVolterra (K:=AngularCircle)) := by
  intro f hf θ x
  change 0 ≤ volterraOperator (f θ) x
  rw [volterraOperator_apply]
  exact interval_nonneg x.property.1 (fun t => hf θ (intervalClamp t))

theorem rotationTime_volterraPositive (t : ℝ) : VolterraPositive (rotationTime t) :=
  fun _ hf θ x => hf (θ + (t : AngularCircle)) x

theorem rotationResolvent_volterraPositive {a : ℝ} (ha : 0 < a) :
    VolterraPositive (rotationResolvent (a:ℂ)) := by
  intro f hf θ x
  rw [rotationResolvent_eval]
  let g (t : ℝ) := Complex.exp (-(a:ℂ)*(t:ℂ)) • f (θ+(t:AngularCircle))
  have hg : Continuous g := by dsimp [g]; fun_prop
  change 0 ≤ (rotationDenominator (a:ℂ))⁻¹ * (ContinuousMap.evalCLM ℂ x) (∫ t in (0:ℝ)..(2*Real.pi), g t)
  rw [← (ContinuousMap.evalCLM ℂ x).intervalIntegral_comp_comm (hg.intervalIntegrable _ _)]
  have exp_real (t : ℝ) : Complex.exp (-(a:ℂ)*(t:ℂ)) = (Real.exp (-a*t):ℂ) := by
    rw [Complex.ofReal_exp]; push_cast; rfl
  have hd : rotationDenominator (a:ℂ) = ((1-Real.exp (-a*(2*Real.pi)):ℝ):ℂ) := by
    simp only [rotationDenominator, exp_real, Complex.ofReal_sub, Complex.ofReal_one]
  apply scalar_nonneg_mul
  · rw [hd, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, mul_pos ha Real.pi_pos]))))
  · apply interval_nonneg (by positivity)
    intro t
    change 0 ≤ Complex.exp (-(a:ℂ)*(t:ℂ)) * f (θ+(t:AngularCircle)) x
    rw [exp_real]
    exact scalar_nonneg_mul (Complex.zero_le_real.mpr (Real.exp_pos _).le) (hf _ _)

theorem volterraRotationResolvent_positive {a : ℝ} (ha : 0 < a) :
    VolterraPositive (volterraRotationResolvent (a:ℂ)) :=
  positive_series (fun n => positive_comp (positive_powers (rotationResolvent_volterraPositive ha) (n+1))
    (positive_powers fiberVolterra_positive n))

theorem volterraRotation_isResolventPositive : IsResolventPositive volterraRealEmbedding volterraRotationGenerator := by
  refine ⟨0,fun a ha => ⟨_,isResolvent_volterraRotationGenerator ?_,preservesRealCone_of_pointwise _ (volterraRotationResolvent_positive ha)⟩⟩
  rintro ⟨n,hn⟩
  have h := congrArg Complex.re hn
  simp at h
  linarith

/-- The concrete semigroup multiplies circle rotation by the exponential of interval integration. -/
noncomputable def volterraRotationTime (t : ℝ) : VolterraSpace →L[ℂ] VolterraSpace :=
  exp ((t:ℂ) • fiberVolterra) * rotationTime t

theorem volterraRotation_isGeneratorGraph : IsGeneratorGraph volterraRotationTime volterraRotationGenerator :=
  isGeneratorGraph_bounded_exponential (ContinuousLinearMap.ext rotationTime_zero)
    rotationGenerator_isGeneratorGraph _

theorem volterraRotationTime_positive {t : ℝ} (ht : 0 ≤ t) : VolterraPositive (volterraRotationTime t) := by
  apply positive_comp _ (rotationTime_volterraPositive t)
  rw [exp_eq_tsum ℂ]
  apply positive_series
  intro n
  apply positive_smul _ (positive_powers (positive_smul (Complex.zero_le_real.mpr ht) fiberVolterra_positive) n)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg n.factorial))

theorem volterraRotation_isPositiveC0Semigroup : IsPositiveC0Semigroup volterraRealEmbedding volterraRotationTime := by
  constructor
  · ext f θ x
    simp [volterraRotationTime, rotationTime_zero]
  · intro s t _ _
    have hc : Commute (rotationTime (G:=C(unitInterval,ℂ)) s) fiberVolterra := by
      apply ContinuousLinearMap.ext
      intro f
      rfl
    have hrot : rotationTime (G:=C(unitInterval,ℂ)) (s+t) = rotationTime s * rotationTime t :=
      ContinuousLinearMap.ext (fun f => (rotationTime_add s t f).symm)
    change exp (((s+t:ℝ):ℂ) • fiberVolterra) * rotationTime (s+t) =
      (exp ((s:ℂ) • fiberVolterra) * rotationTime s) * (exp ((t:ℂ) • fiberVolterra) * rotationTime t)
    rw [Complex.ofReal_add, add_smul, exp_add_of_commute (((Commute.refl _).smul_left (s:ℂ)).smul_right (t:ℂ)), hrot]
    rw [mul_assoc, ← mul_assoc (exp ((t:ℂ) • fiberVolterra)), ← (hc.smul_right (t:ℂ)).exp_right.eq, mul_assoc, mul_assoc]
  · intro f
    have he : Continuous (fun t : ℝ => exp ((t:ℂ) • (fiberVolterra (K:=AngularCircle)))) :=
      exp_continuous.comp (Complex.continuous_ofReal.smul continuous_const)
    exact (he.clm_apply (rotationTime_continuous f)).continuousOn
  · intro t ht
    exact preservesRealCone_of_pointwise _ (volterraRotationTime_positive ht)

end CyclicityPalo
