module

public import TranslationProofs
public import Mathlib.Topology.Algebra.InfiniteSum.Module

@[expose] public section

namespace CyclicityFilter

open CyclicityBinomial

private theorem two_row_step (a d : ℕ) :
    (a+2).choose (d+2) = a.choose d + 2 * a.choose (d+1) + a.choose (d+2) := by
  simp only [Nat.choose_succ_succ, Nat.succ_eq_add_one, show d+1+1=d+2 by omega]
  omega

private theorem weight_step_right (n k : ℕ) :
    weight (n+1) ((k:ℤ)+1) =
      (weight n k + 2 * weight n ((k:ℤ)+1) + weight n ((k:ℤ)+2)) / 4 := by
  have h := two_row_step (2*n) (n+k)
  have he : 2 * (n+1) = 2*n+2 := by omega
  have h₁ : ((k:ℤ)+1).natAbs = k+1 := by omega
  have h₂ : ((k:ℤ)+2).natAbs = k+2 := by omega
  unfold weight
  rw [h₁, h₂, Int.natAbs_natCast, he, show n+1+(k+1)=n+k+2 by omega,
    show n+(k+1)=n+k+1 by omega, show n+(k+2)=n+k+2 by omega, h]
  push_cast
  rw [pow_succ]
  ring

private theorem weight_step_center (n : ℕ) :
    weight (n+1) 0 = (weight n (-1) + 2 * weight n 0 + weight n 1) / 4 := by
  cases n with
  | zero => norm_num [weight, Nat.choose]
  | succ n =>
    have h := two_row_step (2*(n+1)) n
    have hs := Nat.choose_symm (show n ≤ 2*(n+1) by omega)
    rw [show 2*(n+1)-n=n+2 by omega] at hs
    simp only [weight, Int.natAbs_zero, Int.natAbs_one, add_zero, pow_succ]
    rw [show 2*(n+1+1) = 2*(n+1)+2 by omega, h, ← hs]
    push_cast
    ring

/-- The row of order n+1 is the convolution of the nth row with (1,2,1)/4. -/
theorem weight_step (n : ℕ) (j : ℤ) :
    weight (n+1) j = (weight n (j-1) + 2 * weight n j + weight n (j+1)) / 4 := by
  cases j with
  | ofNat j =>
    cases j with
    | zero => simpa using weight_step_center n
    | succ k =>
      simpa only [Int.ofNat_eq_natCast, Nat.cast_add_one, add_sub_cancel_right,
        show ∀ a : ℤ, a + 1 + 1 = a + 2 by omega] using weight_step_right n k
  | negSucc k =>
    rw [show Int.negSucc k = -((k:ℤ)+1) by omega, weight_neg, weight_neg,
      show -((k:ℤ)+1)-1 = -((k:ℤ)+2) by omega,
      show -((k:ℤ)+1)+1 = -(k:ℤ) by omega, weight_neg, weight_neg]
    linarith [weight_step_right n k]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A finite binomial average expressed as a sum over all integer indices. -/
noncomputable def weightedRow (n : ℕ) (v : ℤ → V) : V :=
  ∑' j : ℤ, weight n j • v j

theorem weightedRow_eq_sum (n : ℕ) (v : ℤ → V) :
    weightedRow n v = ∑ j ∈ Finset.Icc (-(n : ℤ)) n, weight n j • v j := by
  apply (hasSum_sum_of_ne_finset_zero _).tsum_eq
  intro i hi
  simp only [Finset.mem_Icc] at hi
  rw [weight_outside n i (by omega), zero_smul]

theorem weightedRow_zero (v : ℤ → V) : weightedRow 0 v = v 0 := by
  simp [weightedRow_eq_sum, weight]

private theorem shiftedRow_hasSum (n : ℕ) (k : ℤ) (v : ℤ → V) :
    HasSum (fun j : ℤ => weight n (j+k) • v j) (weightedRow n (fun j => v (j-k))) := by
  have h : HasSum (fun j : ℤ => weight n j • v (j-k)) (weightedRow n (fun j => v (j-k))) := by
    rw [weightedRow_eq_sum]
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    simp only [Finset.mem_Icc] at hj
    rw [weight_outside n j (by omega), zero_smul]
  simpa only [Function.comp_def, Equiv.coe_addRight, add_sub_cancel_right] using
    (Equiv.addRight k).hasSum_iff.mpr h

theorem weightedRow_step (n : ℕ) (v : ℤ → V) :
    weightedRow (n+1) v = (4 : ℝ)⁻¹ • (weightedRow n (fun j => v (j+1)) +
      weightedRow n v + (weightedRow n v + weightedRow n (fun j => v (j-1)))) := by
  have hm := shiftedRow_hasSum n (-1) v
  have hz := shiftedRow_hasSum n 0 v
  have hp := shiftedRow_hasSum n 1 v
  simp only [sub_neg_eq_add, ← sub_eq_add_neg] at hm
  simp only [sub_zero, add_zero] at hz
  have h := (HasSum.const_smul (4:ℝ)⁻¹ ((hm.add hz).add (hz.add hp))).tsum_eq
  rw [← h]
  apply tsum_congr
  intro j
  rw [weight_step]
  simp only [← add_smul, smul_smul]
  congr 1
  ring

theorem weightedRow_map (n : ℕ) (L : V →L[ℝ] V) (v : ℤ → V) :
    weightedRow n (fun j => L (v j)) = L (weightedRow n v) := by
  simp only [weightedRow_eq_sum, map_sum, map_smul]

end CyclicityFilter
