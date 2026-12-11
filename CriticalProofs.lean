module

public import LatticeProofs
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! Order inequalities for the interpolating operator in Section 3.1. -/

open Filter Topology

namespace CyclicityPalo

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F]
  {j : F →ₗᵢ[ℝ] E} {S T : E →L[ℂ] E}

omit [IsScalarTower ℝ ℂ E] [IsOrderedModule ℝ F] [HasSolidNorm F] in
theorem PreservesRealCone.add_maps (hS : PreservesRealCone j S) (hT : PreservesRealCone j T) :
    PreservesRealCone j (S + T) := by
  intro x hx
  obtain ⟨y, hy, h₁⟩ := hS x hx
  obtain ⟨z, hz, h₂⟩ := hT x hx
  exact ⟨y + z, add_nonneg hy hz, by rw [add_apply, h₁, h₂, map_add]⟩

omit [IsScalarTower ℝ ℂ E] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F] in
theorem PreservesRealCone.mul_maps (hS : PreservesRealCone j S) (hT : PreservesRealCone j T) :
    PreservesRealCone j (S * T) := by
  intro x hx
  obtain ⟨y, hy, h₁⟩ := hT x hx
  obtain ⟨z, hz, h₂⟩ := hS y hy
  exact ⟨z, hz, by rw [mul_apply_eq_comp, h₁, h₂]⟩

omit [IsScalarTower ℝ ℂ E] [IsOrderedModule ℝ F] [HasSolidNorm F] in
/-- In the order of positive operators, powers preserve the comparison. -/
theorem positive_power_difference (hS : PreservesRealCone j S)
    (hT : PreservesRealCone j T) (hD : PreservesRealCone j (T - S)) (n : ℕ) :
    PreservesRealCone j (T ^ n - S ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero, sub_self]
    exact fun _ _ => ⟨0, le_rfl, (map_zero j).symm⟩
  | succ n ih =>
    have hid : T ^ (n + 1) - S ^ (n + 1) =
        (T ^ n - S ^ n) * S + T ^ n * (T - S) := by
      simp only [pow_succ, mul_sub, sub_mul]
      abel
    rw [hid]
    exact (ih.mul_maps hS).add_maps ((hT.pow n).mul_maps hD)

/-- The norm is monotone on positive operators for the complex Banach lattice norm. -/
theorem norm_le_of_positive_difference (hL : IsLatticeComplexification j)
    (hS : PreservesRealCone j S) (hD : PreservesRealCone j (T - S)) : ‖S‖ ≤ ‖T‖ := by
  let ops : Bool → E →L[ℂ] E := fun b => if b then T - S else S
  let c : Bool → ℂ := fun b => if b then -1 else 1
  have hop : ∀ b, PreservesRealCone j (ops b) := by
    intro b
    cases b
    · exact hS
    · exact hD
  have h := norm_sum_le_of_preservesRealCone Finset.univ hL c ops hop
  have hcoef (b : Bool) : (‖c b‖ : ℂ) = 1 := by cases b <;> norm_num [c]
  simp only [hcoef, one_smul] at h
  simp [c, ops, sub_eq_add_neg, add_comm] at h
  have hsum : (S + S - T) + T = (2 : ℝ) • S := by rw [two_smul]; abel
  have hb := norm_add_le (S + S - T) T
  rw [hsum, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hb
  have hx : ‖S + S - T‖ ≤ ‖T‖ := by
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h
  linarith

theorem spectralRadius_le_of_norm_powers {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {s t : B} (h : ∀ n : ℕ, ‖s ^ n‖ ≤ ‖t ^ n‖) :
    spectralRadius ℂ s ≤ spectralRadius ℂ t := by
  apply le_of_tendsto_of_tendsto' (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius s)
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius t)
  intro n
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (h n) (by positivity))

theorem spectralRadius_le_of_positive_difference [CompleteSpace E] (hL : IsLatticeComplexification j)
    (hS : PreservesRealCone j S) (hT : PreservesRealCone j T)
    (hD : PreservesRealCone j (T - S)) : spectralRadius ℂ S ≤ spectralRadius ℂ T := by
  exact spectralRadius_le_of_norm_powers fun n =>
    norm_le_of_positive_difference hL (hS.pow n) (positive_power_difference hS hT hD n)

omit [IsOrderedModule ℝ F] in
/-- A nonzero positive subfixed vector forces spectral radius at least one. -/
theorem one_le_spectralRadius_of_subfixed [CompleteSpace E] (hT : PreservesRealCone j T)
    (u : F) (hu : 0 ≤ u) (hne : u ≠ 0) (hfix : u ≤ realAction hT u) :
    1 ≤ spectralRadius ℂ T := by
  have hiter (n : ℕ) : u ≤ (realAction hT)^[n] u := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hfix.trans (realAction_mono hT ih)
  have hpow (n : ℕ) : (T ^ n) (j u) = j ((realAction hT)^[n] u) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply', realAction_spec]
  have hb (n : ℕ) : 1 ≤ ‖T ^ n‖ := by
    have hn : ‖u‖ ≤ ‖(realAction hT)^[n] u‖ :=
      norm_le_norm_of_abs_le_abs (by rw [abs_of_nonneg hu, abs_of_nonneg (hu.trans (hiter n))]; exact hiter n)
    have he := (T ^ n).le_opNorm (j u)
    rw [hpow, j.norm_map, j.norm_map] at he
    nlinarith [norm_pos_iff.mpr hne]
  apply le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := (1 : ENNReal)))
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T)
  intro n
  simpa using ENNReal.ofReal_le_ofReal (Real.one_le_rpow (hb n) (by positivity : 0 ≤ 1 / (n : ℝ)))

end CyclicityPalo
