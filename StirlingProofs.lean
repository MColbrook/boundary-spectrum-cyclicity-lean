module

public import BinomialProofs
public import Mathlib.Analysis.SpecialFunctions.Stirling

@[expose] public section

namespace CyclicityBinomial

open Filter Topology Asymptotics Real

/-- The central weight and the nth Wallis product satisfy an exact identity. -/
theorem wallis_mul_central_weight_sq (n : ℕ) :
    Wallis.W n * (weight n 0)^2 * (2 * (n:ℝ) + 1) = 1 := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := 2*n) (k := n) (by omega)
  rw [show 2*n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
  have hfac : ((2*n).factorial:ℝ) = (n.centralBinom:ℝ) * (n.factorial:ℝ)^2 := by
    rw [sq, ← mul_assoc]
    exact_mod_cast h.symm
  have hpow : (2:ℝ)^(4*n) = ((4:ℝ)^n)^2 := by
    calc
      _ = ((2:ℝ)^2)^(n*2) := by rw [← pow_mul]; congr 1; omega
      _ = _ := by norm_num [pow_mul]
  have hbin : (n.centralBinom:ℝ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos n).ne'
  have hf : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [Wallis.W_eq_factorial_ratio, weight_zero_eq, hpow, hfac]
  field_simp

/-- The central mass multiplied by the natural Stirling scale tends to one. -/
theorem central_weight_mul_sqrt_pi_tendsto :
    Tendsto (fun n : ℕ => weight n 0 * Real.sqrt (Real.pi * n)) atTop (𝓝 1) := by
  have hid (n : ℕ) : (weight n 0 * Real.sqrt (Real.pi * n))^2 =
      Real.pi * ((n:ℝ) / (2*n+1)) / Wallis.W n := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [(Wallis.W_pos n).ne']
    linear_combination (norm := ring) (n:ℝ) * wallis_mul_central_weight_sq n
  have hpi : Real.pi / 2 ≠ 0 := by positivity
  have h := (Stirling.tendsto_self_div_two_mul_self_add_one.const_mul Real.pi).div
    Wallis.tendsto_W_nhds_pi_div_two hpi
  have hsq : Tendsto (fun n : ℕ => (weight n 0 * Real.sqrt (Real.pi*n))^2) atTop (𝓝 1) := by
    simp only [hid]
    convert h using 1
    field_simp
  have ht := (Real.continuous_sqrt.tendsto 1).comp hsq
  have hn (n : ℕ) : 0 ≤ weight n 0 * Real.sqrt (Real.pi*n) :=
    mul_nonneg (weight_nonneg _ _) (Real.sqrt_nonneg _)
  simpa only [Function.comp_def, Real.sqrt_sq (hn _), Real.sqrt_one] using ht

/-- The exact asymptotic equivalent used for the central weight in Section 3.2. -/
theorem central_weight_isEquivalent :
    (fun n : ℕ => weight n 0) ~[atTop] (fun n => (Real.sqrt (Real.pi*n))⁻¹) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  change Tendsto (fun n : ℕ => weight n 0 / (Real.sqrt (Real.pi*n))⁻¹) atTop (𝓝 1)
  simpa only [div_inv_eq_mul] using central_weight_mul_sqrt_pi_tendsto

end CyclicityBinomial
