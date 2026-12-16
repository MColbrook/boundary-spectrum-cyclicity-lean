module

public import SemigroupProofs

@[expose] public section

/-! Exponential decay on the kernel of a commuting operator. -/

namespace CyclicityPalo

open scoped NNReal ENNReal

/-- A geometric weight larger than one still gives a convergent Neumann series,
so the powers admit a uniform exponential bound. -/
private theorem powers_exp_decay {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [Nontrivial B] {X : B} (h : ∀ z ∈ spectrum ℂ X, ‖z‖ < 1) :
    ∃ D ε : ℝ, 1 ≤ D ∧ 0 < ε ∧ ∀ n : ℕ, ‖X ^ n‖ ≤ D * Real.exp (-ε * n) := by
  have hr : spectralRadius ℂ X < 1 := by
    simpa using spectrum.spectralRadius_lt_of_forall_lt X (r := 1)
      (fun z hz => (show ‖z‖ < 1 from h z hz))
  have hi : 1 < (spectralRadius ℂ X)⁻¹ := by
    simpa using ENNReal.inv_lt_inv.mpr hr
  obtain ⟨b, hb, hb'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hi
  have hb1 : 1 < (b : ℝ) := by exact_mod_cast hb
  have hb0 : 0 < (b : ℝ) := zero_lt_one.trans hb1
  have hnorm : ‖(b : ℂ)‖ = (b : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb0]
  have hu : (‖(b : ℂ)‖₊ : ℝ≥0∞) < (spectralRadius ℂ X)⁻¹ := by
    have he : ‖(b : ℂ)‖₊ = b := NNReal.eq hnorm
    rwa [he]
  have hlim := (hasSum_inverse_one_sub_smul_of_lt_inverse_radius X hu).summable.tendsto_atTop_zero
  obtain ⟨D, hD⟩ := hlim.norm.bddAbove_range
  refine ⟨max D 1, Real.log b, le_max_right _ _, Real.log_pos hb1, fun n => ?_⟩
  have hn : ‖(b : ℂ) ^ n • X ^ n‖ ≤ D := hD (Set.mem_range_self n)
  rw [norm_smul, norm_pow, hnorm] at hn
  rw [neg_mul, Real.exp_neg, mul_comm (Real.log b), Real.exp_nat_mul, Real.exp_log hb0,
    ← div_eq_mul_inv, le_div_iff₀ (pow_pos hb0 n), mul_comm]
  exact hn.trans (le_max_left _ _)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [CompleteSpace E] {j : F →ₗᵢ[ℝ] E} {T : ℝ → E →L[ℂ] E} {P : E →L[ℂ] E}

/-- Discrete decay for the complementary action at time one implies continuous
exponential decay on the kernel, by boundedness on the remaining unit interval. -/
theorem IsPositiveC0Semigroup.decay_on_kernel (hT : IsPositiveC0Semigroup j T)
    (h : ∀ z ∈ spectrum ℂ (T 1 * (1 - P)), ‖z‖ < 1) (hcomm : Commute (T 1) P) :
    ∃ M ε : ℝ, 1 ≤ M ∧ 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : E, P x = 0 →
      ‖T t x‖ ≤ M * Real.exp (-ε * t) * ‖x‖ := by
  rcases subsingleton_or_nontrivial E with htriv | hnt
  · refine ⟨1, 1, le_rfl, one_pos, ?_⟩
    intro t _ x _
    rw [Subsingleton.elim (T t x) 0, Subsingleton.elim x 0, norm_zero, mul_zero]
  obtain ⟨C, hC, hbound⟩ := hT.uniform_bound_on_unit_interval
  obtain ⟨D, ε, hD, hε, hpow⟩ := powers_exp_decay h
  have hCD := one_le_mul_of_one_le_of_one_le hC hD
  refine ⟨C * D * Real.exp ε, ε, one_le_mul_of_one_le_of_one_le hCD (Real.one_le_exp hε.le),
    hε, ?_⟩
  intro t ht x hx
  let n := ⌊t⌋₊
  have hrest : t - n ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨sub_nonneg.mpr (Nat.floor_le ht), ?_⟩
    dsimp [n]
    linarith [Nat.lt_floor_add_one t]
  have hfix (k : ℕ) : ((1 - P) ^ k) x = x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      change x - P x = x
      rw [hx, sub_zero]
  have hid : T t x = (T (t - n) * (T 1 * (1 - P)) ^ n) x := by
    conv_lhs => rw [show t = (t - n) + n by abel, hT.add_time _ _ hrest.1 (by positivity)]
    rw [hT.natural_times, ((Commute.one_right _).sub_right hcomm).mul_pow,
      mul_apply_eq_comp, mul_apply_eq_comp, hfix]
    rfl
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hCD0 : 0 ≤ C * D := zero_le_one.trans hCD
  rw [hid]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ‖T (t - n)‖ * ‖(T 1 * (1 - P)) ^ n‖ := norm_mul_le _ _
    _ ≤ C * (D * Real.exp (-ε * n)) :=
      mul_le_mul (hbound _ hrest) (hpow _) (norm_nonneg _) hC0
    _ = C * D * Real.exp (-ε * n) := (mul_assoc _ _ _).symm
    _ ≤ C * D * Real.exp (ε + -ε * t) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCD0
      linarith [mul_le_mul_of_nonneg_left hrest.2 hε.le]
    _ = C * D * Real.exp ε * Real.exp (-ε * t) := by rw [Real.exp_add, ← mul_assoc]

end CyclicityPalo
