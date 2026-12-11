module

public import LatticeProofs
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-! Bounds on the semigroup needed for the Laplace representation of its generator resolvent. -/

open Set

namespace CyclicityPalo

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [CompleteSpace E] {j : F →ₗᵢ[ℝ] E} {T : ℝ → E →L[ℂ] E}

theorem IsPositiveC0Semigroup.uniform_bound_on_unit_interval (hT : IsPositiveC0Semigroup j T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖T t‖ ≤ C := by
  have hpt (x : E) : ∃ C : ℝ, ∀ t : Icc (0 : ℝ) 1, ‖T t x‖ ≤ C := by
    have hc := (hT.strong_continuity x).mono (show Icc (0 : ℝ) 1 ⊆ Ici 0 from fun _ ht => ht.1)
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hc.norm
    exact ⟨C, fun t => hC (mem_image_of_mem _ t.property)⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun t : Icc (0 : ℝ) 1 => T t) hpt
  exact ⟨max C 1, le_max_right _ _, fun t ht => (hC ⟨t, ht⟩).trans (le_max_left _ _)⟩

omit [CompleteSpace E] in
theorem IsPositiveC0Semigroup.natural_times (hT : IsPositiveC0Semigroup j T) (n : ℕ) :
    T (n : ℝ) = (T 1) ^ n := by
  induction n with
  | zero => simpa only [Nat.cast_zero, pow_zero, ContinuousLinearMap.one_def] using hT.zero_time
  | succ n ih =>
    rw [Nat.cast_succ, hT.add_time _ _ (by positivity) (by norm_num), ih, pow_succ]
    rfl

/-- Every strongly continuous semigroup occurring in the paper has an exponential
norm bound, with constants uniform over all nonnegative real times. -/
theorem IsPositiveC0Semigroup.exponential_bound (hT : IsPositiveC0Semigroup j T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ‖T t‖ ≤ C * Real.exp (C * t) := by
  obtain ⟨C, hC, hbound⟩ := hT.uniform_bound_on_unit_interval
  refine ⟨C, hC, ?_⟩
  intro t ht
  rcases subsingleton_or_nontrivial E with htriv | hnontriv
  · rw [show T t = 0 from Subsingleton.elim _ _, norm_zero]
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  let n := ⌊t⌋₊
  have hn : (n : ℝ) ≤ t := Nat.floor_le ht
  have hrest : t - n ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hn, by
    have h := Nat.lt_floor_add_one t
    dsimp [n]
    linarith⟩
  have hid : T t = (T (t-n)) * (T 1)^n := by
    conv_lhs => rw [show t = (t-n) + n by abel, hT.add_time _ _ hrest.1 (by positivity)]
    rw [hT.natural_times]
    rfl
  have hC0 : 0 ≤ C := by linarith
  have h1 := hbound 1 (by constructor <;> norm_num)
  have hCe : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
  rw [hid]
  calc
    _ ≤ ‖T (t-n)‖ * ‖(T 1)^n‖ := norm_mul_le _ _
    _ ≤ C * (Real.exp C)^n := by
      gcongr
      · exact hbound _ hrest
      · exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (h1.trans hCe) _)
    _ = C * Real.exp (C * n) := by rw [mul_comm C (n : ℝ), Real.exp_nat_mul]
    _ ≤ C * Real.exp (C * t) := by gcongr

/-- Absolute Bochner integrability of the Laplace transform for every orbit on
one common right half-line of real parameters. -/
theorem IsPositiveC0Semigroup.integrable_laplace_orbits (hT : IsPositiveC0Semigroup j T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : ℝ, C < a → ∀ x : E,
      MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-a*t) • T t x) (Ici 0) := by
  obtain ⟨C, hC, hbound⟩ := hT.exponential_bound
  refine ⟨C, hC, ?_⟩
  intro a ha x
  apply integrableOn_exp_neg_smul_of_isBigO_exp ((hT.strong_continuity x).locallyIntegrableOn measurableSet_Ici) _ ha
  apply Asymptotics.IsBigO.of_bound (C * ‖x‖)
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    ‖T t x‖ ≤ ‖T t‖ * ‖x‖ := (T t).le_opNorm x
    _ ≤ (C * Real.exp (C*t)) * ‖x‖ := mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)
    _ = _ := by ring

end CyclicityPalo
