module

public import FilterSeries
public import DominatedPencil

@[expose] public section

namespace CyclicityFilter

open CyclicityPalo CyclicityFourier

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F]
  {j : F →ₗᵢ[ℝ] E} {hL : IsLatticeComplexification j} {U : (E →L[ℂ] E)ˣ}

omit [HasSolidNorm F] in
/-- Alignment of the two eigenvectors gives a subfixed vector for the first average.
The same vector is subfixed for the unfiltered operator at 1. -/
theorem first_average_subfixed (hU : IsTorsion j hL U) (R : ℂ → E →L[ℂ] E) (β : ℝ)
    (hdom : DominatedBy j hL (R (1+(β:ℂ)*Complex.I)) (R 1)) (u : F) (hu : 0 ≤ u)
    (hplus : R (1+(β:ℂ)*Complex.I) ((U : E →L[ℂ] E) (j u)) = (U : E →L[ℂ] E) (j u))
    (hminus : R (1-(β:ℂ)*Complex.I) ((↑(U⁻¹) : E →L[ℂ] E) (j u)) =
      (↑(U⁻¹) : E →L[ℂ] E) (j u)) :
    (∃ v : F, u ≤ v ∧ R 1 (j u) = j v) ∧
      ∃ s : F, u ≤ s ∧ freqAverage U R 1 0 β 1 (j u) = j s := by
  obtain ⟨v,hv,hbound⟩ := hdom ((U : E →L[ℂ] E) (j u))
  rw [hplus, hU.preserves_abs, latticeAbs_of_nonneg hL hu] at hbound
  rw [hU.preserves_abs, latticeAbs_of_nonneg hL hu] at hv
  have hcancel (W : (E →L[ℂ] E)ˣ) : (W : E →L[ℂ] E) ((↑(W⁻¹) : E →L[ℂ] E) (j u)) = j u := by
    change ((W : E →L[ℂ] E) * (↑(W⁻¹) : E →L[ℂ] E)) (j u) = j u
    simp
  have hp : conjugationPower U (-1) (R (1+(β:ℂ)*Complex.I)) (j u) = j u := by
    simp only [conjugationPower, ContinuousLinearMap.mulLeftRight_apply, neg_neg, zpow_one,
      zpow_neg_one, mul_apply_eq_comp, hplus]
    simpa only [inv_inv] using hcancel U⁻¹
  have hm : conjugationPower U 1 (R (1-(β:ℂ)*Complex.I)) (j u) = j u := by
    simp only [conjugationPower, ContinuousLinearMap.mulLeftRight_apply, zpow_one, zpow_neg_one,
      mul_apply_eq_comp, hminus]
    exact hcancel U
  refine ⟨⟨v,hbound,hv⟩,(2:ℝ)⁻¹ • (u+v),?_,?_⟩
  · apply sub_nonneg.mp
    have h := smul_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹) (sub_nonneg.mpr hbound)
    convert h using 1
    module
  · rw [freqAverage_one]
    simp only [Complex.ofReal_one, smul_apply, add_apply, hp, hm, hv, j.map_smul, map_add]
    module

omit [HasSolidNorm F] in
/-- The first-average subfixed vector stays subfixed for the interpolating
operator at parameter 1−1/n, by the telescoping operator inequality. -/
theorem interpolation_subfixed {T S S₁ : E →L[ℂ] E} (n : ℕ) (hn : 0 < n)
    (htel : OperatorLE j (T-S) (n • (T-S₁))) (u : F) (hu : 0 ≤ u)
    (h₁ : ∃ v : F, u ≤ v ∧ S₁ (j u) = j v) :
    ∃ v : F, u ≤ v ∧ (S + (((1 - (n:ℝ)⁻¹ : ℝ):ℂ)) • (T-S)) (j u) = j v := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let M := S + (((1 - (n:ℝ)⁻¹ : ℝ):ℂ)) • (T-S)
  have he : M-S₁ = (((n:ℝ)⁻¹:ℝ):ℂ) • (n • (T-S₁) - (T-S)) := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_sub, smul_smul]
    simp only [M, Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_cancel₀ hn', one_smul,
      Complex.ofReal_sub, Complex.ofReal_one, sub_smul]
    abel
  have hpos : PreservesRealCone j (M-S₁) :=
    he ▸ (CyclicityPalo.PreservesRealCone.smul_real_nonneg htel _ (by positivity))
  obtain ⟨v,hv,h₁v⟩ := h₁
  obtain ⟨w,hw,hMw⟩ := hpos u hu
  refine ⟨w+v,hv.trans (le_add_of_nonneg_left hw),?_⟩
  change M (j u) = _
  rw [map_add, ← hMw, ← h₁v]
  simp

variable [CompleteSpace E] [CompleteSpace F] [Nontrivial E]

/-- The real resolvent averages all have spectral radius one and 1 is a spectral value. -/
theorem average_criticality (hU : IsTorsion j hL U) (R : ℂ → E →L[ℂ] E)
    (hr : HasResolventIdentity R) (β : ℝ)
    (hpos : ∀ a : ℝ, 0 < a → PreservesRealCone j (R (1+(a:ℂ))))
    (hrad : ∀ a : ℝ, 0 < a → spectralRadius ℂ ((a:ℂ) • R (1+(a:ℂ))) < 1)
    (hT : spectralRadius ℂ (R 1) ≤ 1) (u : F) (hu : 0 ≤ u) (hun : u ≠ 0)
    (hplus : R (1+(β:ℂ)*Complex.I) ((U : E →L[ℂ] E) (j u)) = (U : E →L[ℂ] E) (j u))
    (hminus : R (1-(β:ℂ)*Complex.I) ((↑(U⁻¹) : E →L[ℂ] E) (j u)) =
      (↑(U⁻¹) : E →L[ℂ] E) (j u)) (n : ℕ) :
    (1 : ℂ) ∈ spectrum ℂ (freqAverage U R 1 0 β n) ∧
      spectralRadius ℂ (freqAverage U R 1 0 β n) = 1 := by
  have h (t : ℝ) (k : ℕ) := resolvent_filter_estimates hU R hr 1 t β zero_lt_one k
    (by simpa using hpos) (by simpa using hrad)
  have hdom : DominatedBy j hL (R (1+(β:ℂ)*Complex.I)) (R 1) := by
    simpa only [freqAverage_zero, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero]
      using (h β 0).2.2.2.2.1
  obtain ⟨hfix₀,hfix₁⟩ := first_average_subfixed hU R β hdom u hu hplus hminus
  have hs := positive_majorant (h 0 n).2.2.2.2.1
  have hd : PreservesRealCone j (R 1 - freqAverage U R 1 0 β n) := by
    simpa [OperatorLE] using (h 0 n).2.2.1
  by_cases hn : n = 0
  · subst n
    apply criticality_by_interpolation hL hs hd hT 0 le_rfl zero_lt_one u hu hun
    simpa [freqAverage_zero] using hfix₀
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hnl : 1 ≤ (n:ℝ) := by exact_mod_cast hnpos
    have hinv : 0 < (n:ℝ)⁻¹ := by positivity
    apply criticality_by_interpolation hL hs hd hT (1-(n:ℝ)⁻¹)
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ hnl)) (sub_lt_self _ hinv) u hu hun
    apply interpolation_subfixed n hnpos _ u hu hfix₁
    simpa using (h 0 n).2.2.2.1

end CyclicityFilter
