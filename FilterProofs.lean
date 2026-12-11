module

public import ModulusProofs
public import FourierProofs

@[expose] public section

namespace CyclicityFilter

open CyclicityPalo

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [IsOrderedAddMonoid F] [IsOrderedModule ℝ F]

/-- Conjugation relative to the embedded real part. -/
noncomputable def conjE (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j) (x : E) : E :=
  j (parts j hL x).1 - Complex.I • j (parts j hL x).2

omit [IsScalarTower ℝ ℂ E] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] in
theorem conjE_of_parts {j : F →ₗᵢ[ℝ] E} (hL : IsLatticeComplexification j) {x : E} {u v : F}
    (hx : x = j u + Complex.I • j v) : conjE j hL x = j u - Complex.I • j v := by
  simp [conjE, parts_of_eq hL hx]

omit [IsScalarTower ℝ ℂ E] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] in
theorem conjE_real {j : F →ₗᵢ[ℝ] E} (hL : IsLatticeComplexification j) (u : F) :
    conjE j hL (j u) = j u := by
  simpa using conjE_of_parts hL (show j u = j u + Complex.I • j (0 : F) by simp)

omit [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] in
theorem conjE_smul {j : F →ₗᵢ[ℝ] E} (hL : IsLatticeComplexification j) (c : ℂ) (x : E) :
    conjE j hL (c • x) = (star c) • conjE j hL x := by
  obtain ⟨⟨u,v⟩, hx, _⟩ := hL.unique_parts x
  have hs := (congrArg (c • ·) hx).trans (scalar_times_parts c u v)
  rw [conjE_of_parts hL hs, conjE_of_parts hL hx]
  change _ = star c • (j u - Complex.I • j v)
  rw [show j u - Complex.I • j v = j u + Complex.I • j (-v) by simp [sub_eq_add_neg],
    scalar_times_parts]
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, neg_smul, smul_neg, neg_neg,
    sub_eq_add_neg, map_neg, map_add, smul_add, add_comm, smul_neg]
  abel

omit [IsOrderedModule ℝ F] in
theorem conjE_positive_apply {j : F →ₗᵢ[ℝ] E} (hL : IsLatticeComplexification j)
    {C : E →L[ℂ] E} (hC : PreservesRealCone j C) (x : E) :
    conjE j hL (C x) = C (conjE j hL x) := by
  obtain ⟨⟨u,v⟩, hx, _⟩ := hL.unique_parts x
  have hCx : C x = j (realAction hC u) + Complex.I • j (realAction hC v) := by
    rw [hx, map_add, map_smul, realAction_spec hC u, realAction_spec hC v]
  rw [conjE_of_parts hL hCx, conjE_of_parts hL hx, map_sub, map_smul,
    realAction_spec hC u, realAction_spec hC v]

/-- The two torsion identities used in the coefficient argument. -/
structure IsTorsion (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j) (U : (E →L[ℂ] E)ˣ) : Prop where
  preserves_abs : ∀ x : E, latticeAbs j hL ((U : E →L[ℂ] E) x) = latticeAbs j hL x
  conj_apply : ∀ x : E, conjE j hL ((U : E →L[ℂ] E) x) =
    (↑(U⁻¹) : E →L[ℂ] E) (conjE j hL x)

variable {j : F →ₗᵢ[ℝ] E} {hL : IsLatticeComplexification j} {U : (E →L[ℂ] E)ˣ}

omit [IsScalarTower ℝ ℂ E] [NormedSpace ℝ E] in
private theorem unit_cancel (U : (E →L[ℂ] E)ˣ) (x : E) :
    (U : E →L[ℂ] E) ((↑(U⁻¹) : E →L[ℂ] E) x) = x := by
  change ((U : E →L[ℂ] E) * (↑(U⁻¹) : E →L[ℂ] E)) x = x
  simp

omit [IsScalarTower ℝ ℂ E] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] in
theorem IsTorsion.inv_abs (hU : IsTorsion j hL U) (x : E) :
    latticeAbs j hL ((↑(U⁻¹) : E →L[ℂ] E) x) = latticeAbs j hL x := by
  simpa only [unit_cancel] using (hU.preserves_abs ((↑(U⁻¹) : E →L[ℂ] E) x)).symm

omit [IsScalarTower ℝ ℂ E] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] in
theorem IsTorsion.inv_conj (hU : IsTorsion j hL U) (x : E) :
    conjE j hL ((↑(U⁻¹) : E →L[ℂ] E) x) = (U : E →L[ℂ] E) (conjE j hL x) := by
  have h := congrArg (fun y : E => (U : E →L[ℂ] E) y)
    (hU.conj_apply ((↑(U⁻¹) : E →L[ℂ] E) x))
  simpa only [unit_cancel] using h.symm

/-- One coefficient step in the resolvent average. -/
noncomputable def filterStep (U : (E →L[ℂ] E)ˣ) (c : ℂ) (C : E →L[ℂ] E) : E →L[ℂ] E :=
  ((4 : ℝ)⁻¹) • (C + C + c • ((↑(U⁻¹) : E →L[ℂ] E) * C * (U : E →L[ℂ] E)) +
    star c • ((U : E →L[ℂ] E) * C * (↑(U⁻¹) : E →L[ℂ] E)))

theorem filterStep_order (hU : IsTorsion j hL U) {c : ℂ} (hc : ‖c‖ = 1)
    {C : E →L[ℂ] E} (hC : PreservesRealCone j C) :
    PreservesRealCone j (filterStep U c C) ∧ OperatorLE j (filterStep U c C) C := by
  have hpoint (u : F) (hu : 0 ≤ u) :
      ∃ s : F, 0 ≤ s ∧ s ≤ realAction hC u ∧ filterStep U c C (j u) = j s := by
    let x := c • (↑(U⁻¹) : E →L[ℂ] E) (C ((U : E →L[ℂ] E) (j u)))
    let b := realAction hC u
    obtain ⟨⟨p,q⟩, hx, _⟩ := hL.unique_parts x
    have hbar : conjE j hL x = star c • (U : E →L[ℂ] E) (C ((↑(U⁻¹) : E →L[ℂ] E) (j u))) := by
      rw [show x = _ from rfl, conjE_smul, hU.inv_conj, conjE_positive_apply hL hC,
        hU.conj_apply, conjE_real]
    obtain ⟨d, hd, hle⟩ := dominatedBy_self hL hC ((U : E →L[ℂ] E) (j u))
    have hd' : d = b := by
      apply j.injective
      rw [← hd, hU.preserves_abs, latticeAbs_of_nonneg hL hu, realAction_spec hC]
    have hbound : latticeAbs j hL x ≤ b := by
      rw [show x = _ from rfl, latticeAbs_smul, hc, one_smul, hU.inv_abs, ← hd']
      exact hle
    have hp : p ≤ b := (by simpa using (latticeAbs_isLUB hL hx).1 (Set.mem_range_self 0) :
      p ≤ latticeAbs j hL x) |>.trans hbound
    have hn : -p ≤ b := (by simpa using (latticeAbs_isLUB hL hx).1 (Set.mem_range_self Real.pi) :
      -p ≤ latticeAbs j hL x) |>.trans hbound
    have hab : 0 ≤ b + p := by simpa only [neg_le_iff_add_nonneg', add_comm] using hn
    have hdiff : 0 ≤ b - p := sub_nonneg.mpr hp
    refine ⟨(2 : ℝ)⁻¹ • (b+p), smul_nonneg (by norm_num) hab, ?_, ?_⟩
    · have hpos := smul_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹) hdiff
      apply sub_nonneg.mp
      convert hpos using 1
      module
    · have hxbar := conjE_of_parts hL hx
      change (4 : ℝ)⁻¹ • (C (j u) + C (j u) + x +
        star c • (U : E →L[ℂ] E) (C ((↑(U⁻¹) : E →L[ℂ] E) (j u)))) = _
      rw [← hbar, hxbar, hx, realAction_spec hC, j.map_smul, map_add]
      change (4 : ℝ)⁻¹ • (j b + j b + (j p + Complex.I • j q) + (j p - Complex.I • j q)) =
        (2 : ℝ)⁻¹ • (j b + j p)
      module
  constructor
  · intro u hu
    obtain ⟨s, hs, _, he⟩ := hpoint u hu
    exact ⟨s, hs, he⟩
  · intro u hu
    obtain ⟨s, _, hs, he⟩ := hpoint u hu
    exact ⟨_ - s, sub_nonneg.mpr hs, by simp [realAction_spec hC, he]⟩

omit [IsScalarTower ℝ ℂ E] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] in
theorem cone_zero : PreservesRealCone j (0 : E →L[ℂ] E) :=
  fun _ _ => ⟨0, le_rfl, by simp⟩

omit [IsScalarTower ℝ ℂ E] [IsOrderedModule ℝ F] in
theorem cone_add {S T : E →L[ℂ] E} (hS : PreservesRealCone j S) (hT : PreservesRealCone j T) :
    PreservesRealCone j (S+T) := by
  intro u hu
  obtain ⟨s, hs, he⟩ := hS u hu
  obtain ⟨t, ht, hf⟩ := hT u hu
  exact ⟨s+t, add_nonneg hs ht, by simp [he, hf]⟩

theorem operatorLE_trans {S T V : E →L[ℂ] E} (hst : OperatorLE j S T)
    (htv : OperatorLE j T V) : OperatorLE j S V := by
  have h := cone_add htv hst
  rwa [show V - T + (T-S) = V-S by abel] at h

theorem filterStep_sub (U : (E →L[ℂ] E)ˣ) (c : ℂ) (C D : E →L[ℂ] E) :
    filterStep U c (C-D) = filterStep U c C - filterStep U c D := by
  simp only [filterStep, mul_sub, sub_mul, smul_sub, smul_add]
  abel

/-- Positivity, consecutive and total decrease, and the telescoping bound for
the successive filtered coefficients. -/
theorem filterStep_iterate (hU : IsTorsion j hL U) {c : ℂ} (hc : ‖c‖ = 1)
    {C : E →L[ℂ] E} (hC : PreservesRealCone j C) (n : ℕ) :
    PreservesRealCone j ((filterStep U c)^[n] C) ∧
    OperatorLE j ((filterStep U c)^[n+1] C) ((filterStep U c)^[n] C) ∧
    OperatorLE j ((filterStep U c)^[n] C) C ∧
    OperatorLE j (C - (filterStep U c)^[n] C) (n • (C - filterStep U c C)) := by
  let P := filterStep U c
  have hiter (D : E →L[ℂ] E) (hd : PreservesRealCone j D) (k : ℕ) :
      PreservesRealCone j (P^[k] D) ∧ OperatorLE j (P^[k] D) D := by
    induction k with
    | zero => exact ⟨hd, by simpa [OperatorLE] using (cone_zero (j := j))⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h := filterStep_order hU hc ih.1
      exact ⟨h.1, operatorLE_trans h.2 ih.2⟩
  have hsub (k : ℕ) : P^[k] (C - P C) = P^[k] C - P^[k+1] C := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply' P k (C - P C), ih,
        show ∀ D D', P (D-D') = P D - P D' from filterStep_sub U c]
      simp only [Function.iterate_succ_apply']
  have hpc := (filterStep_order hU hc hC).2
  have ht (k : ℕ) : OperatorLE j (C - P^[k] C) (k • (C - P C)) := by
    induction k with
    | zero => simpa [OperatorLE] using (cone_zero (j := j))
    | succ k ih =>
      have hd := (hiter (C-P C) hpc k).2
      have h := cone_add ih hd
      unfold OperatorLE at *
      rw [hsub] at h
      convert h using 1
      rw [succ_nsmul]
      abel
  exact ⟨(hiter C hC n).1, by simpa [Function.iterate_succ_apply', P] using
    (filterStep_order hU hc (hiter C hC n).1).2, (hiter C hC n).2, ht n⟩

end CyclicityFilter
