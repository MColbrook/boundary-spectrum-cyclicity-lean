module

public import ModulusProofs
public import CriticalProofs
public import PencilProofs

@[expose] public section

namespace CyclicityPalo

open CyclicityFilter

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F]
  {j : F →ₗᵢ[ℝ] E} {hL : IsLatticeComplexification j} {B C S T : E →L[ℂ] E}

omit [HasSolidNorm F] in
theorem dominatedBy_smul_of_norm_le_one (h : DominatedBy j hL B T) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    DominatedBy j hL (c • B) T := by
  intro x
  obtain ⟨b, hb, hle⟩ := h x
  refine ⟨b, hb, ?_⟩
  rw [smul_apply, latticeAbs_smul]
  calc
    _ ≤ (1 : ℝ) • latticeAbs j hL (B x) :=
      smul_le_smul_of_nonneg_right hc (latticeAbs_nonneg _ _ _)
    _ ≤ b := by simpa using hle

omit [IsOrderedModule ℝ F] [HasSolidNorm F] in
theorem dominatedBy_powers (h : DominatedBy j hL B T) (hT : PreservesRealCone j T) (n : ℕ) :
    DominatedBy j hL (B^n) (T^n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact dominatedBy_self hL (by intro x hx; exact ⟨x, hx, rfl⟩)
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact dominatedBy_comp h ih hT

/-- The spectral pencil in Section 3, including parameters on the boundary.
Both operator modulus bounds are interpreted in the original complex Banach lattice. -/
theorem one_mem_spectrum_dominated_pencil [CompleteSpace E]
    (hT : PreservesRealCone j T) (hr : spectralRadius ℂ T ≤ 1)
    (hB : DominatedBy j hL B S) (hC : DominatedBy j hL C (T-S))
    {v : ℂ} (hv : ‖v‖ < 1) (hm : (1 : ℂ) ∈ spectrum ℂ (B + v • C)) :
    ∀ w : ℂ, ‖w‖ ≤ 1 → (1 : ℂ) ∈ spectrum ℂ (B + w • C) := by
  apply one_mem_spectrum_closed_pencil _ _ _ hv hm
  intro w hw
  have h := dominatedBy_add hB (dominatedBy_smul_of_norm_le_one hC hw.le)
  rw [add_sub_cancel] at h
  exact (spectralRadius_le_of_norm_powers fun n => dominatedBy_norm_le (dominatedBy_powers h hT n)).trans hr

omit [IsOrderedAddMonoid F] [HasSolidNorm F] in
theorem PreservesRealCone.smul_real_nonneg (h : PreservesRealCone j T) (c : ℝ) (hc : 0 ≤ c) :
    PreservesRealCone j ((c : ℂ) • T) := by
  intro x hx
  obtain ⟨y, hy, he⟩ := h x hx
  refine ⟨c • y, smul_nonneg hc hy, ?_⟩
  rw [smul_apply, he, j.map_smul]
  exact IsScalarTower.algebraMap_smul ℂ c (j y)

/-- Interpolation between a positive operator and its positive majorant.
A nonzero subfixed vector at one interior parameter propagates the spectral
value one to the endpoint, as in Section 3.1. -/
theorem criticality_by_interpolation [CompleteSpace E] [Nontrivial E]
    (hL : IsLatticeComplexification j) (hS : PreservesRealCone j S) (hD : PreservesRealCone j (T-S))
    (hr : spectralRadius ℂ T ≤ 1) (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1)
    (u : F) (hu : 0 ≤ u) (hun : u ≠ 0)
    (hfix : ∃ v : F, u ≤ v ∧ (S + (c : ℂ) • (T-S)) (j u) = j v) :
    (1 : ℂ) ∈ spectrum ℂ S ∧ spectralRadius ℂ S = 1 := by
  let M := S + (c : ℂ) • (T - S)
  have hM : PreservesRealCone j M := hS.add_maps (hD.smul_real_nonneg c hc)
  have hT : PreservesRealCone j T := by simpa only [add_sub_cancel] using hS.add_maps hD
  have heq : T - M = ((1 - c : ℝ) : ℂ) • (T-S) := by
    simp only [M, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    abel
  have hMD : PreservesRealCone j (T - M) := heq ▸ hD.smul_real_nonneg _ (sub_nonneg.mpr hc'.le)
  obtain ⟨v, hv, hev⟩ := hfix
  have hv' : u ≤ realAction hM u := by
    change M (j u) = j v at hev
    rwa [j.injective ((realAction_spec hM u).symm.trans hev)]
  have hrad : spectralRadius ℂ M = 1 :=
    le_antisymm ((spectralRadius_le_of_positive_difference hL hM hT hMD).trans hr)
      (one_le_spectralRadius_of_subfixed hM u hu hun hv')
  have hmem := real_spectralRadius_mem_of_preservesRealCone hL hM
  rw [hrad] at hmem
  have hstart : (1 : ℂ) ∈ spectrum ℂ M := by simpa using hmem
  have hzero := one_mem_spectrum_dominated_pencil hT hr (dominatedBy_self hL hS)
    (dominatedBy_self hL hD) (v := (c : ℂ))
    (by simpa [Complex.norm_real, Real.norm_of_nonneg hc] using hc') hstart 0 (by norm_num)
  have hs : (1 : ℂ) ∈ spectrum ℂ S := by simpa using hzero
  refine ⟨hs, le_antisymm ((spectralRadius_le_of_positive_difference hL hS hT hD).trans hr) ?_⟩
  rw [spectralRadius_eq_of_unital]
  exact le_iSup_of_le (1 : ℂ) (le_iSup_of_le hs (by simp))

end CyclicityPalo
