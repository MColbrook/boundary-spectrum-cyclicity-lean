module

public import MainProof
public import GeneratorProofs

@[expose] public section

/-! # The deduction from Glück's Markov semigroup example

Example 8.2 supplies the positive contraction semigroup, a nonzero eigenvector at
`i`, and the assertion that the eigenspace at `2i` is trivial. The theorem below
deduces the spectral bound and membership of `2i` in the spectrum from these data.
-/

namespace CyclicityPalo

open Set MeasureTheory Filter

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Lattice F] {j : F →ₗᵢ[ℝ] E} {T : ℝ → E →L[ℂ] E} {A : Submodule ℂ (E × E)}

omit [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
private theorem norm_laplaceOrbit_contraction {a : ℝ} (ha : 0 < a)
    (hc : ∀ t : ℝ, 0 ≤ t → ‖T t‖ ≤ 1) (x : E) :
    ‖laplaceOrbit T a x‖ ≤ a⁻¹ * ‖x‖ := by
  have hg := (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).mul_const ‖x‖
  have hle : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
      ‖Real.exp (-a*t) • T t x‖ ≤ Real.exp (-a*t) * ‖x‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (((T t).le_opNorm x).trans
      ((mul_le_mul_of_nonneg_right (hc t ht.le) (norm_nonneg x)).trans_eq (one_mul _))) (Real.exp_pos _).le
  refine (norm_integral_le_of_norm_le hg hle).trans_eq ?_
  rw [integral_mul_const, integral_exp_mul_Ioi (neg_neg_of_pos ha)]
  simp [one_div]

/-- Every positive real parameter is in the resolvent set of the generator of a contraction
semigroup. The Laplace bound at a larger parameter and a Neumann perturbation suffice. -/
theorem positive_real_resolvent_of_contraction (hT : IsPositiveC0Semigroup j T)
    (hc : ∀ t : ℝ, 0 ≤ t → ‖T t‖ ≤ 1) (hA : IsGeneratorGraph T A)
    {s : ℝ} (hs : 0 < s) : (s:ℂ) ∈ relationResolventSet A := by
  obtain ⟨C,_,hb⟩ := hT.exponential_bound
  obtain ⟨D,_,hd⟩ := hT.integrable_laplace_orbits
  let a := max s (max C D) + 1
  have hl : max s (max C D) < a := by dsimp [a]; linarith
  have hsa : s < a := (le_max_left _ _).trans_lt hl
  have hca : C < a := ((le_max_left C D).trans (le_max_right _ _)).trans_lt hl
  have hda : D < a := ((le_max_right C D).trans (le_max_right _ _)).trans_lt hl
  have ha := hs.trans hsa
  have hi (x : E) := (hd a hda x).mono_set Ioi_subset_Ici_self
  let R := laplaceOperator T hca hb hi
  have hR : IsResolvent A (a:ℂ) R := isResolvent_laplaceOperator hT hA hca hb hi
  have hnorm : ‖R‖ ≤ a⁻¹ :=
    R.opNorm_le_bound (inv_nonneg.mpr ha.le) (norm_laplaceOrbit_contraction ha hc)
  have hneumann : ‖((a:ℂ)-(s:ℂ)) • R‖ < 1 := by
    rw [norm_smul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hsa.le)]
    refine (mul_le_mul_of_nonneg_left hnorm (sub_nonneg.mpr hsa.le)).trans_lt ?_
    rw [← div_eq_mul_inv, div_lt_one ha]
    linarith
  apply (relation_resolvent_factorization hR).mpr
  convert (Units.oneSub (((a:ℂ)-(s:ℂ)) • R) hneumann).isUnit using 1
  rw [Units.val_oneSub, relationPencil, sub_eq_add_neg (1 : E →L[ℂ] E), ← neg_smul, neg_sub]

variable [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F] [CompleteSpace F]

/-- Conditional consequence of the example: a spectral point at `2i` with trivial eigenspace.
The exceptional eigenspace information and the eigenvector at `i` are cited inputs. -/
theorem gluck_markov_consequence (hL : IsLatticeComplexification j) (hT : IsPositiveC0Semigroup j T)
    (hc : ∀ t : ℝ, 0 ≤ t → ‖T t‖ ≤ 1) (hA : IsGeneratorGraph T A)
    (hi : ∃ x : E, x ≠ 0 ∧ (x, Complex.I • x) ∈ A)
    (htriv : ∀ x : E, (x, ((2:ℂ)*Complex.I) • x) ∈ A → x = 0) :
    IsLUB (Complex.re '' relationSpectrum A) 0 ∧
      ((2:ℂ)*Complex.I) ∈ relationSpectrum A ∧
      {x : E | (x, ((2:ℂ)*Complex.I) • x) ∈ A} = {0} := by
  obtain ⟨x,hx,hix⟩ := hi
  have his : Complex.I ∈ relationSpectrum A := by
    rintro ⟨R,hR⟩
    have he := (hR _ _).mp hix
    rw [sub_self,map_zero] at he
    exact hx he.symm
  obtain ⟨s,hbound,hs,hcyc⟩ := boundaryCyclicity_of_positive_graph j hL A
    (positiveC0Semigroup_resolventPositive hT hA) ⟨_,his⟩
  have hnonneg : 0 ≤ s := hbound.1 ⟨_,his,Complex.I_re⟩
  have hnonpos : s ≤ 0 := le_of_not_gt (fun h => hs (positive_real_resolvent_of_contraction hT hc hA h))
  obtain rfl := hnonpos.antisymm hnonneg
  refine ⟨hbound,?_,?_⟩
  · simpa using hcyc 1 (by simpa using his) 2
  · ext y
    constructor
    · exact fun hy => htriv y hy
    · rintro rfl
      change (0,((2:ℂ)*Complex.I) • (0:E)) ∈ A
      rw [smul_zero]
      exact A.zero_mem

end CyclicityPalo
