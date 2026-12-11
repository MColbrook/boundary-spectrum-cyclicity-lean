module

public import BinomialProofs
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.Normed.Operator.Mul

@[expose] public section

/-! Norm estimates for weighted translates in Section 3.2. -/

open Filter Topology CyclicityBinomial

namespace CyclicityPalo

theorem weight_difference_summable (n : ℕ) (k : ℤ) :
    Summable (fun j : ℤ => |weight n (j + k) - weight n j|) := by
  have hg := (weights_hasSum_one n).summable
  have ht : Summable (fun j : ℤ => weight n (j+k)) :=
    (Equiv.addRight k).summable_iff.mpr hg
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ (ht.add hg)
  intro j
  change |weight n (j+k) - weight n j| ≤ weight n (j+k) + weight n j
  exact abs_sub_le_iff.mpr ⟨by linarith [weight_nonneg n j], by linarith [weight_nonneg n (j+k)]⟩

/-- This includes the operator-valued estimate, by taking V to be the operator Banach space. -/
theorem norm_translated_binomial_sum_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : ℤ → V) (M : ℝ) (hM : ∀ j, ‖v j‖ ≤ M) (n : ℕ) (k : ℤ) :
    ‖∑' j : ℤ, (weight n (j+k) - weight n j) • v j‖ ≤
      2 * (k.natAbs : ℝ) * weight n 0 * M := by
  have hsum := ((weight_difference_summable n k).hasSum).mul_right M
  apply (tsum_of_norm_bounded hsum _).trans
  · exact mul_le_mul_of_nonneg_right (translation_bound n k) ((norm_nonneg (v 0)).trans (hM 0))
  · intro j
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM j) (abs_nonneg _)

theorem translated_binomial_sum_tendsto_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (v : ℤ → V) (M : ℝ) (hM : ∀ j, ‖v j‖ ≤ M) (k : ℤ) :
    Tendsto (fun n : ℕ => ∑' j : ℤ, (weight n (j+k) - weight n j) • v j) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => norm_translated_binomial_sum_le v M hM n k)
  simpa using (central_weight_tendsto_zero.const_mul (2 * (k.natAbs : ℝ))).mul_const M

section Averages
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem summable_weighted (n : ℕ) (k : ℤ) (v : ℤ → V) :
    Summable (fun j : ℤ => weight n (j + k) • v j) := by
  let s := Finset.Icc (-(n : ℤ) - k) ((n : ℤ) - k)
  apply (hasSum_sum_of_ne_finset_zero (s := s) _).summable
  intro j hj
  have ho : n < (j + k).natAbs := by
    simp only [s, Finset.mem_Icc] at hj
    omega
  rw [weight_outside n _ ho, zero_smul]

/-- The resolvent family at the integer translates of a fixed base point,
averaged under a real-linear action (conjugation in the application). -/
noncomputable def translatedAverage (C : ℤ → V →L[ℝ] V) (R : ℤ → V) (n : ℕ) (k : ℤ) : V :=
  ∑' j : ℤ, weight n j • C (-j) (R (k + j))

theorem conjugate_average_sub_eq (C : ℤ → V →L[ℝ] V)
    (hC : ∀ i j x, C i (C j x) = C (i + j) x) (R : ℤ → V) (n : ℕ) (k : ℤ) :
    C k (translatedAverage C R n 0) - translatedAverage C R n k =
      ∑' j : ℤ, (weight n (j + k) - weight n j) • C (-j) (R (k+j)) := by
  have hs (f : ℤ → V) : Summable (fun j : ℤ => weight n j • f j) := by
    simpa only [add_zero] using summable_weighted n 0 f
  unfold translatedAverage
  rw [(C k).map_tsum (hs _)]
  simp only [map_smul, hC, zero_add]
  have heq : (∑' j : ℤ, weight n j • C (k + -j) (R j)) =
      ∑' j : ℤ, weight n (j+k) • C (-j) (R (k+j)) := by
    rw [← (Equiv.addRight k).tsum_eq (fun j : ℤ => weight n j • C (k + -j) (R j))]
    apply tsum_congr
    intro j
    change weight n (j + k) • C (k + -(j+k)) (R (j+k)) = _
    rw [show k + -(j+k) = -j by abel, add_comm k j]
  rw [heq, ← (summable_weighted n k _).tsum_sub (hs _)]
  exact tsum_congr fun j => (sub_smul _ _ _).symm

theorem conjugate_average_difference_tendsto (C : ℤ → V →L[ℝ] V)
    (hC : ∀ i j x, C i (C j x) = C (i + j) x) (R : ℤ → V) (k : ℤ) (M : ℝ)
    (hM : ∀ j, ‖C (-j) (R (k + j))‖ ≤ M) :
    Tendsto (fun n => C k (translatedAverage C R n 0) - translatedAverage C R n k) atTop (𝓝 0) := by
  simp_rw [conjugate_average_sub_eq C hC]
  exact translated_binomial_sum_tendsto_zero _ M hM k

end Averages

section Conjugation
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Conjugation by the kth power of an invertible element, as a bounded real-linear map. -/
noncomputable def conjugationPower (U : Aˣ) (k : ℤ) : A →L[ℝ] A :=
  ContinuousLinearMap.mulLeftRight ℝ A (↑(U ^ k)) (↑(U ^ (-k)))

theorem conjugationPower_add (U : Aˣ) (i j : ℤ) (x : A) :
    conjugationPower U i (conjugationPower U j x) = conjugationPower U (i+j) x := by
  have hr : -(i+j) = -j + -i := by omega
  simp only [conjugationPower, ContinuousLinearMap.mulLeftRight_apply, hr, zpow_add,
    Units.val_mul, mul_assoc]

/-- The final translated-average convergence of Section 3.2 for a bounded
operator family conjugated by isometries. -/
theorem conjugationPower_average_difference_tendsto (U : Aˣ)
    (hU : ∀ j : ℤ, ‖(↑(U ^ j) : A)‖ ≤ 1) (R : ℤ → A) (M : ℝ) (hR : ∀ j, ‖R j‖ ≤ M)
    (k : ℤ) : Tendsto (fun n => conjugationPower U k (translatedAverage (conjugationPower U) R n 0) -
        translatedAverage (conjugationPower U) R n k) atTop (𝓝 0) := by
  apply conjugate_average_difference_tendsto _ (conjugationPower_add U) _ _ M
  intro j
  simp only [conjugationPower, ContinuousLinearMap.mulLeftRight_apply]
  calc
    _ ≤ (‖(↑(U ^ (-j)) : A)‖ * ‖R (k+j)‖) * ‖(↑(U ^ (-(-j))) : A)‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (1 * ‖R (k+j)‖) * 1 := by gcongr <;> apply hU
    _ ≤ M := by simpa using hR (k+j)

end Conjugation

end CyclicityPalo
