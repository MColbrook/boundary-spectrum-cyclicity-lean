module

public import VolterraResolvent
public import VolterraSingularity
public import Mathlib.Analysis.Complex.RealDeriv

/-! # The Volterra perturbation on separated angular modes -/

@[expose] public section

set_option synthInstance.maxSize 512
set_option maxSynthPendingDepth 64
set_option synthInstance.maxHeartbeats 1000000

namespace CyclicityPalo

open Set MeasureTheory
open scoped unitInterval Interval

/-- The profile of the resolvent applied to the constant interval function. -/
noncomputable def volterraProfile (a : ℂ) : C(unitInterval, ℂ) where
  toFun x := a⁻¹ * Complex.exp ((x : ℝ) / a)
  continuous_toFun := by fun_prop

theorem volterraOperator_profile (a : ℂ) (x : unitInterval) :
    volterraOperator (volterraProfile a) x = Complex.exp ((x : ℝ) / a) - 1 := by
  rw [volterraOperator_apply]
  let g (t : ℝ) : ℂ := a⁻¹ * Complex.exp (t / a)
  have hg : Continuous g := by dsimp [g]; fun_prop
  calc
    _ = ∫ t in (0 : ℝ)..(x : ℝ), g t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le x.property.1] at ht
      have hI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans x.property.2⟩
      simp [volterraProfile, g, intervalClamp, Set.projIcc_of_mem, hI]
    _ = _ := by
      have hder (t : ℝ) : HasDerivAt (fun s : ℝ => Complex.exp (s / a)) (g t) t := by
        have h := ((hasDerivAt_id (t : ℂ)).div_const a).cexp.comp_ofReal
        simpa [g, mul_comm] using h
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
        (hg.intervalIntegrable (0 : ℝ) (x : ℝ))

theorem volterraProfile_equation {a : ℂ} (ha : a ≠ 0) :
    a • volterraProfile a - volterraOperator (volterraProfile a) = 1 := by
  ext x
  change a * (a⁻¹ * _) - volterraOperator (volterraProfile a) x = 1
  rw [volterraOperator_profile, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  ring

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The interval integral acting on a continuously parameterized family. -/
noncomputable def fiberVolterra : C(K, C(unitInterval, ℂ)) →L[ℂ] C(K, C(unitInterval, ℂ)) :=
  (volterraOperator (G := ℂ)).compLeftContinuous ℂ K

theorem fiberVolterra_pow_apply (f : C(K, C(unitInterval, ℂ))) (n : ℕ) (k : K) :
    (fiberVolterra ^ n) f k = (volterraOperator ^ n) (f k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ' volterraOperator, mul_apply_eq_comp, mul_apply_eq_comp]
    exact congrArg volterraOperator ih

theorem norm_fiberVolterra_pow_le (n : ℕ) : ‖(fiberVolterra (K := K)) ^ n‖ ≤ 1 / n.factorial := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  apply ((fiberVolterra ^ n) f).norm_le (by positivity) |>.mpr
  intro k
  rw [fiberVolterra_pow_apply]
  exact ((volterraOperator (G := ℂ) ^ n).le_opNorm _).trans
    (mul_le_mul (norm_volterraOperator_pow_le n) (f.norm_coe_le_norm k) (norm_nonneg _) (by positivity))

theorem norm_fiberVolterra_pow [Nonempty K] (n : ℕ) :
    ‖(fiberVolterra (K := K)) ^ n‖ = 1 / n.factorial := by
  apply (norm_fiberVolterra_pow_le n).antisymm
  let k := Classical.arbitrary K
  let f : C(K, C(unitInterval, ℂ)) := 1
  let g := (fiberVolterra ^ n) f
  have h := ((g k).norm_coe_le_norm 1).trans ((g.norm_coe_le_norm k).trans
    ((fiberVolterra (K:=K) ^ n).le_opNorm f))
  have he : g k 1 = ((1 : ℝ) / n.factorial) • (1 : ℂ) := by
    change (fiberVolterra ^ n) f k 1 = _
    rw [fiberVolterra_pow_apply]
    change (volterraOperator ^ n) (ContinuousMap.const unitInterval (1:ℂ)) 1 = _
    simpa only [show ((1:unitInterval):ℝ) = 1 from rfl, one_pow] using
      volterraOperator_pow_const (1:ℂ) n (1:unitInterval)
  simpa only [he, norm_smul, norm_one, Real.norm_eq_abs, mul_one, f,
    abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / n.factorial)] using h

/-- Separate the angular and interval variables. -/
noncomputable def separatedMode (e : C(K, ℂ)) (g : C(unitInterval, ℂ)) : C(K, C(unitInterval, ℂ)) :=
  ⟨fun k => e k • g, e.continuous.smul continuous_const⟩

/-- Every angular eigenmode for the unperturbed generator gives the explicit
action of the perturbed resolvent on the interval-constant input. -/
theorem resolvent_separatedMode {e : C(K, ℂ)} {b z : ℂ} (hz : z ≠ b)
    {D : Submodule ℂ (C(K, C(unitInterval, ℂ)) × C(K, C(unitInterval, ℂ)))}
    (he : ∀ g, (separatedMode e g, b • separatedMode e g) ∈ D)
    {R : C(K, C(unitInterval, ℂ)) →L[ℂ] C(K, C(unitInterval, ℂ))}
    (hR : IsResolvent (E:=C(K, C(unitInterval, ℂ))) (addBoundedOperator D fiberVolterra) z R) :
    R (separatedMode e 1) = separatedMode e (volterraProfile (z - b)) := by
  let u := separatedMode e (volterraProfile (z - b))
  have hmem : (u, b • u + fiberVolterra u) ∈ addBoundedOperator D fiberVolterra := by
    rw [mem_addBoundedOperator, add_sub_cancel_right]
    exact he _
  have h := (hR _ _).mp hmem
  have hsub : z • u - (b • u + fiberVolterra u) = separatedMode e 1 := by
    ext k x
    have hmode := congrArg (fun f : C(unitInterval, ℂ) => f x) (volterraProfile_equation (sub_ne_zero.mpr hz))
    change (z - b) * (volterraProfile (z - b) x) - volterraOperator (volterraProfile (z - b)) x = 1 at hmode
    change z * (e k * _) - (b * (e k * _) + volterraOperator (e k • volterraProfile (z - b)) x) = e k * 1
    rw [map_smul]
    change z * (e k * _) - (b * (e k * _) + e k * _) = e k * 1
    rw [← hmode]
    ring
  rwa [hsub] at h

end CyclicityPalo
