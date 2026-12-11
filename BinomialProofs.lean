module

public import PaperDefinitions
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

/-! The symmetric binomial weights of the translated resolvent averages. -/

open Filter
open scoped Topology BigOperators

namespace CyclicityBinomial

theorem weight_nonneg (n : ℕ) (j : ℤ) : 0 ≤ weight n j := by
  unfold weight
  positivity

@[simp] theorem weight_neg (n : ℕ) (j : ℤ) : weight n (-j) = weight n j := by
  simp [weight]

theorem weight_outside (n : ℕ) (j : ℤ) (hj : n < j.natAbs) : weight n j = 0 := by
  simp [weight, Nat.choose_eq_zero_of_lt (show 2 * n < n + j.natAbs by omega)]

theorem weight_at_index (n i : ℕ) (hi : i ≤ 2 * n) :
    weight n ((i : ℤ) - n) = ((2 * n).choose i : ℝ) / 4 ^ n := by
  unfold weight
  by_cases h : n ≤ i
  · have heq : n + ((i : ℤ) - n).natAbs = i := by omega
    rw [heq]
  · have heq : n + ((i : ℤ) - n).natAbs = 2 * n - i := by omega
    rw [heq, Nat.choose_symm hi]

theorem sum_weights (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n + 1), weight n ((i : ℤ) - n) = 1 := by
  rw [Finset.sum_congr rfl (fun i hi ↦ weight_at_index n i (by simpa using hi))]
  rw [← Finset.sum_div, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
  norm_num [pow_mul]

theorem weights_hasSum_one (n : ℕ) : HasSum (weight n) 1 := by
  have hpos : HasSum (fun i : ℕ ↦ weight n ((i : ℤ) - n)) 1 := by
    rw [← sum_weights n]
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    simp only [Finset.mem_range, not_lt] at hi
    apply weight_outside
    omega
  have hneg : HasSum (fun i : ℕ ↦ weight n (-((i : ℤ) + 1) - n)) 0 := by
    have hzero (i : ℕ) : weight n (-((i : ℤ) + 1) - n) = 0 :=
      weight_outside _ _ (by omega)
    simp only [hzero, hasSum_zero]
  have hall : HasSum (fun i : ℤ ↦ weight n (i - n)) 1 := by
    simpa only [add_zero] using
      HasSum.of_nat_of_neg_add_one (f := fun i : ℤ ↦ weight n (i - n)) hpos hneg
  exact (Equiv.addRight (-(n : ℤ))).hasSum_iff.mp hall

theorem weight_zero_eq (n : ℕ) : weight n 0 = (n.centralBinom : ℝ) / 4 ^ n := by
  simp [weight, Nat.centralBinom]

private theorem right_step (n i : ℕ) :
    weight n ((i : ℤ) + 1) ≤ weight n i := by
  have hchoose : (2 * n).choose (n + i + 1) ≤ (2 * n).choose (n + i) := by
    have hrec := Nat.choose_succ_right_eq (2 * n) (n + i)
    have hfac : 2 * n - (n + i) ≤ n + i + 1 := by omega
    exact Nat.le_of_mul_le_mul_right (by
      calc
        _ = _ := hrec
        _ ≤ _ := Nat.mul_le_mul_left _ hfac) (by omega)
  have hcast : ((2 * n).choose (n + i + 1) : ℝ) ≤ ((2 * n).choose (n + i) : ℝ) := by
    exact_mod_cast hchoose
  have habs : ((i : ℤ) + 1).natAbs = i + 1 := by omega
  simpa only [weight, habs, Int.natAbs_natCast, Nat.add_assoc] using
    div_le_div_of_nonneg_right hcast (show 0 ≤ (4 : ℝ) ^ n by positivity)

theorem unit_translation_hasSum (n : ℕ) :
    HasSum (fun j : ℤ ↦ |weight n (j + 1) - weight n j|) (2 * weight n 0) := by
  let F (j : ℤ) := |weight n (j + 1) - weight n j|
  have hdiff (i : ℕ) : F i = weight n i - weight n (i + 1 : ℕ) := by
    simp [F, abs_of_nonpos (sub_nonpos.mpr (right_step n i))]
  have hs : HasSum (fun i : ℕ ↦ F i) (weight n 0) := by
    have ho (i : ℕ) (hi : n < i) : weight n (i : ℤ) = 0 :=
      weight_outside _ _ (by simpa)
    have heq : ∑ i ∈ Finset.range (n + 1), F i = weight n 0 := by
      simp_rw [hdiff]
      rw [Finset.sum_range_sub' (fun i : ℕ ↦ weight n i), ho (n + 1) (by omega)]
      simp
    rw [← heq]
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    have hni : n < i := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hi
    rw [hdiff, ho i hni, ho (i + 1) (by omega), sub_zero]
  have hneg (i : ℕ) : F (-((i : ℤ) + 1)) = F i := by
    have hidx : -((i : ℤ) + 1) + 1 = -(i : ℤ) := by omega
    simp only [F, hidx, weight_neg, abs_sub_comm]
  have hnegSum : HasSum (fun i : ℕ ↦ F (-((i : ℤ) + 1))) (weight n 0) := by
    simpa only [hneg] using hs
  simpa only [two_mul] using hs.of_nat_of_neg_add_one hnegSum

private noncomputable def difference (n : ℕ) (k j : ℤ) := |weight n (j + k) - weight n j|

private theorem nat_translation (n k : ℕ) :
    Summable (difference n k) ∧
      ∑' j : ℤ, difference n k j ≤ 2 * (k : ℝ) * weight n 0 := by
  induction k with
  | zero =>
    have hzero : difference n 0 = (fun _ : ℤ ↦ (0 : ℝ)) := by
      funext j
      simp [difference]
    simp [hzero, summable_zero]
  | succ k ih =>
    let e := Equiv.addRight (k : ℤ)
    have hunit : Summable ((difference n 1) ∘ e) :=
      e.summable_iff.mpr (unit_translation_hasSum n).summable
    have hsum := hunit.add ih.1
    have hpoint (j : ℤ) : difference n (k + 1 : ℕ) j ≤
        ((difference n 1) ∘ e) j + difference n k j := by
      change |weight n (j + ((k + 1 : ℕ) : ℤ)) - weight n j| ≤
        |weight n ((j + k) + 1) - weight n (j + k)| + |weight n (j + k) - weight n j|
      simpa only [Nat.cast_add_one, ← add_assoc] using
        abs_sub_le (weight n ((j + k) + 1)) (weight n (j + k)) (weight n j)
    have hnext : Summable (difference n (k + 1 : ℕ)) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpoint hsum
    refine ⟨hnext, ?_⟩
    calc
      _ ≤ ∑' j : ℤ, (((difference n 1) ∘ e) j + difference n k j) :=
        hnext.tsum_le_tsum hpoint hsum
      _ = 2 * weight n 0 + ∑' j : ℤ, difference n k j := by
        rw [hunit.tsum_add ih.1]
        exact congrArg (fun x ↦ x + ∑' j : ℤ, difference n k j)
          ((e.tsum_eq (difference n 1)).trans (unit_translation_hasSum n).tsum_eq)
      _ ≤ 2 * weight n 0 + 2 * (k : ℝ) * weight n 0 := add_le_add_right ih.2 _
      _ = _ := by push_cast; ring

theorem translation_bound (n : ℕ) (k : ℤ) :
    ∑' j : ℤ, |weight n (j + k) - weight n j| ≤
      2 * (k.natAbs : ℝ) * weight n 0 := by
  cases k with
  | ofNat k => exact (nat_translation n k).2
  | negSucc k =>
    have hneg : ∑' j : ℤ, difference n (Int.negSucc k) j =
        ∑' j : ℤ, difference n (k + 1 : ℕ) j := by
      rw [← (Equiv.neg ℤ).tsum_eq (difference n (Int.negSucc k))]
      apply tsum_congr
      intro j
      change |weight n (-j + -((k : ℤ) + 1)) - weight n (-j)| = _
      rw [← neg_add, weight_neg, weight_neg]
      rfl
    exact hneg.trans_le (nat_translation n (k + 1)).2

private theorem central_step (n : ℕ) :
    weight (n + 1) 0 = weight n 0 * ((2 * (n : ℝ) + 1) / (2 * (n + 1))) := by
  have hr : ((n : ℝ) + 1) * ((n + 1).centralBinom : ℝ) =
      2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  rw [weight_zero_eq, weight_zero_eq, pow_succ]
  field_simp
  nlinarith

theorem central_weight_sq_bound (n : ℕ) : weight n 0 ^ 2 * (n + 1 : ℝ) ≤ 1 := by
  induction n with
  | zero => norm_num [weight_zero_eq]
  | succ n ih =>
    have hratio : ((2 * (n : ℝ) + 1) / (2 * (n + 1))) ^ 2 * (n + 2) ≤ n + 1 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    calc
      weight (n + 1) 0 ^ 2 * ((n + 1 : ℕ) + 1 : ℝ) =
          weight n 0 ^ 2 * (((2 * (n : ℝ) + 1) / (2 * (n + 1))) ^ 2 * (n + 2)) := by
            rw [central_step]; push_cast; ring
      _ ≤ weight n 0 ^ 2 * (n + 1) :=
        mul_le_mul_of_nonneg_left hratio (sq_nonneg _)
      _ ≤ 1 := ih

theorem central_weight_tendsto_zero : Tendsto (fun n : ℕ ↦ weight n 0) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply squeeze_zero (fun n ↦ weight_nonneg n 0) _ hlim
  intro n
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀ (by positivity)).mpr (central_weight_sq_bound n))

theorem translation_tendsto_zero (k : ℤ) :
    Tendsto (fun n : ℕ ↦ ∑' j : ℤ, |weight n (j + k) - weight n j|) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ translation_bound n k)
  simpa using central_weight_tendsto_zero.const_mul (2 * (k.natAbs : ℝ))

end CyclicityBinomial
