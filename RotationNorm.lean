module

public import RotationSpectrum
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

namespace CyclicityPalo

open Set MeasureTheory

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
  [IsScalarTower ℝ ℂ G] [CompleteSpace G]

theorem norm_rotationResolvent_real_le {a : ℝ} (ha : 0 < a) :
    ‖rotationResolvent (G:=G) (a:ℂ)‖ ≤ a⁻¹ := by
  let p := 2*Real.pi
  let d := 1-Real.exp (-a*p)
  have hp : 0 < p := by dsimp [p]; positivity
  have hd : 0 < d := sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hp))
  have hd' : rotationDenominator (a:ℂ) = (d:ℂ) := by
    simp [rotationDenominator,d,p,Complex.ofReal_exp]
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr ha.le)
  intro f
  change ‖(rotationDenominator (a:ℂ))⁻¹ • (rotationIntegral (a:ℂ)) f‖ ≤ _
  rw [norm_smul, norm_inv, hd', Complex.norm_real, Real.norm_of_nonneg hd.le, rotationIntegral_apply]
  have hi : (∫ t in (0:ℝ)..p, Real.exp (-a*t)) = d/a := by
    rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr ha.ne'), integral_exp]
    simp only [mul_zero,Real.exp_zero,smul_eq_mul,inv_neg]
    dsimp [d]
    ring
  have hg : Continuous (fun t : ℝ => Real.exp (-a*t)*‖f‖) := by fun_prop
  have hbound : ‖∫ t in (0:ℝ)..p, rotationIntegrand (a:ℂ) f t‖ ≤ (d/a)*‖f‖ := by
    calc
      _ ≤ ∫ t in (0:ℝ)..p, ‖rotationIntegrand (a:ℂ) f t‖ := intervalIntegral.norm_integral_le_integral_norm hp.le
      _ ≤ ∫ t in (0:ℝ)..p, Real.exp (-a*t)*‖f‖ := by
        apply intervalIntegral.integral_mono_on hp.le ((rotationIntegrand_continuous (a:ℂ) f).norm.intervalIntegrable _ _)
          (hg.intervalIntegrable _ _)
        intro t _
        simp only [rotationIntegrand,norm_smul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,
          Complex.ofReal_re,Complex.neg_im,Complex.ofReal_im,neg_zero,mul_zero,sub_zero]
        exact mul_le_mul_of_nonneg_left (rotationTime_norm_le t f) (Real.exp_pos _).le
      _ = _ := by rw [intervalIntegral.integral_mul_const, hi]
  exact (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hd.le)).trans_eq (by field_simp)

/-- A factorial bound on the perturbation iterates gives the exponential upper bound
for its resolvent series on a positive real parameter. -/
theorem norm_resolvent_series_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {a : ℝ} (ha : 0 < a) (Q V : E →L[ℂ] E) (hQ : ‖Q‖ ≤ a⁻¹)
    (hV : ∀ n : ℕ, ‖V^n‖ ≤ 1/n.factorial) :
    ‖∑' n : ℕ, Q^(n+1)*V^n‖ ≤ a⁻¹ * Real.exp a⁻¹ := by
  have hs : HasSum (fun n : ℕ => a⁻¹ * ((a⁻¹)^n/n.factorial)) (a⁻¹ * Real.exp a⁻¹) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (a⁻¹)).mul_left _
  have hb (n : ℕ) : ‖Q^(n+1)*V^n‖ ≤ a⁻¹ * ((a⁻¹)^n/n.factorial) := by
    calc
      _ ≤ ‖Q^(n+1)‖ * ‖V^n‖ := norm_mul_le _ _
      _ ≤ (a⁻¹)^(n+1) * (1/n.factorial) :=
        mul_le_mul ((norm_pow_le' _ (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg _) hQ _))
          (hV n) (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  have hn := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hb hs.summable
  exact (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hb hs.summable).trans_eq hs.tsum_eq)

end CyclicityPalo
