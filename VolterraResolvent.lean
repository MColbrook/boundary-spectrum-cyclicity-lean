module

public import PaperDefinitions
public import VolterraProofs
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # The resolvent after a commuting Volterra perturbation -/

@[expose] public section

namespace CyclicityPalo

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Add a bounded operator to a relation without changing its domain. -/
def addBoundedOperator (A : Submodule ℂ (E × E)) (V : E →L[ℂ] E) : Submodule ℂ (E × E) :=
  A.comap ((LinearMap.fst ℂ E E).prod ((LinearMap.snd ℂ E E) -
    V.toLinearMap.comp (LinearMap.fst ℂ E E)))

@[simp] theorem mem_addBoundedOperator (A : Submodule ℂ (E × E)) (V : E →L[ℂ] E) (x y : E) :
    (x, y) ∈ addBoundedOperator A V ↔ (x, y - V x) ∈ A := Iff.rfl

/-- The two-sided inverse of `1 − VQ` produces the perturbed resolvent;
this calculation works for multivalued relations as well. -/
theorem isResolvent_addBoundedOperator {A : Submodule ℂ (E × E)} {z : ℂ}
    {Q V B : E →L[ℂ] E} (hQ : IsResolvent A z Q)
    (hleft : B * (1 - V * Q) = 1) (hright : (1 - V * Q) * B = 1) :
    IsResolvent (addBoundedOperator A V) z (Q * B) := by
  intro x y
  rw [mem_addBoundedOperator, hQ, sub_sub_eq_add_sub]
  let u := z • x - y
  have he : z • x + V x - y = u + V x := by dsimp [u]; abel
  rw [he]
  change Q (u + V x) = x ↔ Q (B u) = x
  constructor
  · intro hx
    have h := congrArg (fun T : E →L[ℂ] E => T (u + V x)) hleft
    change B ((u + V x) - V (Q (u + V x))) = u + V x at h
    rw [hx, add_sub_cancel_right] at h
    rwa [h]
  · intro hx
    have h := congrArg (fun T : E →L[ℂ] E => T u) hright
    change B u - V (Q (B u)) = u at h
    rw [hx, sub_eq_iff_eq_add] at h
    rwa [← h]

/-- Factorial decay gives summability of the Neumann series for every
commuting resolvent, irrespective of the norm of the resolvent. -/
theorem summable_pow_mul_of_factorial [CompleteSpace E] {V Q : E →L[ℂ] E}
    (hc : Commute V Q) (hV : ∀ n : ℕ, ‖V ^ n‖ ≤ 1 / n.factorial) :
    Summable (fun n : ℕ => (V * Q) ^ n) := by
  apply Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖Q‖)
  intro n
  rw [hc.mul_pow]
  have hp : ‖Q ^ n‖ ≤ ‖Q‖ ^ n := by
    cases n with
    | zero => simpa using hV 0
    | succ k => exact norm_pow_le' Q (Nat.succ_pos k)
  calc
    _ ≤ ‖V ^ n‖ * ‖Q ^ n‖ := norm_mul_le _ _
    _ ≤ (1 / (n.factorial : ℝ)) * ‖Q‖ ^ n :=
      mul_le_mul (hV n) hp (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem hasSum_commuting_factorial_series [CompleteSpace E] {Q V : E →L[ℂ] E}
    (hc : Commute V Q) (hV : ∀ n : ℕ, ‖V ^ n‖ ≤ 1 / n.factorial) :
    HasSum (fun n : ℕ => Q ^ (n + 1) * V ^ n) (Q * ∑' n : ℕ, (V * Q) ^ n) := by
  have hs := summable_pow_mul_of_factorial hc hV
  have he (n : ℕ) : Q * (V * Q) ^ n = Q ^ (n + 1) * V ^ n := by
    rw [hc.mul_pow, (hc.pow_pow n n).eq, ← mul_assoc, ← pow_succ']
  simpa only [he] using hs.hasSum.mul_left Q

/-- In the Banach algebra, the Neumann sum is the actual inverse of `1 − VQ`. -/
theorem inverse_one_sub_mul_of_factorial [CompleteSpace E] {Q V : E →L[ℂ] E}
    (hc : Commute V Q) (hV : ∀ n : ℕ, ‖V ^ n‖ ≤ 1 / n.factorial) :
    Ring.inverse (1 - V * Q) = ∑' n : ℕ, (V * Q) ^ n := by
  have hs := summable_pow_mul_of_factorial hc hV
  let u : (E →L[ℂ] E)ˣ := ⟨1 - V * Q, ∑' n : ℕ, (V * Q) ^ n,
    hs.one_sub_mul_tsum_pow, hs.tsum_pow_mul_one_sub⟩
  exact Ring.inverse_unit u

/-- The actual operator-norm series for the perturbed resolvent. -/
theorem isResolvent_addBoundedOperator_series [CompleteSpace E]
    {A : Submodule ℂ (E × E)} {z : ℂ} {Q V : E →L[ℂ] E} (hQ : IsResolvent A z Q)
    (hc : Commute V Q) (hV : ∀ n : ℕ, ‖V ^ n‖ ≤ 1 / n.factorial) :
    IsResolvent (addBoundedOperator A V) z
      (∑' n : ℕ, Q ^ (n + 1) * V ^ n) := by
  have hs := summable_pow_mul_of_factorial hc hV
  rw [(hasSum_commuting_factorial_series hc hV).tsum_eq]
  exact isResolvent_addBoundedOperator hQ hs.tsum_pow_mul_one_sub hs.one_sub_mul_tsum_pow

end CyclicityPalo
