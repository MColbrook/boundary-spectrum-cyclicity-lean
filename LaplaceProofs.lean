module

public import SemigroupProofs
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Convex.Integral

@[expose] public section

/-! The vector-valued Laplace transform of a semigroup. All integrals are
Bochner integrals on the time half-line. -/

open Set MeasureTheory Filter TopologicalSpace

namespace CyclicityPalo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]

noncomputable def laplaceOrbit (T : ℝ → E →L[ℂ] E) (a : ℝ) (x : E) : E :=
  ∫ t : ℝ in Ioi 0, Real.exp (-a*t) • T t x

omit [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
theorem norm_laplaceOrbit_le (T : ℝ → E →L[ℂ] E) {a C : ℝ} (ha : C < a)
    (hbound : ∀ t : ℝ, 0 ≤ t → ‖T t‖ ≤ C * Real.exp (C*t)) (x : E) :
    ‖laplaceOrbit T a x‖ ≤ (C / (a - C)) * ‖x‖ := by
  have hg := (integrableOn_exp_mul_Ioi (sub_neg.mpr ha) 0).const_mul (C * ‖x‖)
  have hle : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0),
      ‖Real.exp (-a*t) • T t x‖ ≤ (C * ‖x‖) * Real.exp ((C-a)*t) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ Real.exp (-a*t) * ((C * Real.exp (C*t)) * ‖x‖) :=
        mul_le_mul_of_nonneg_left ((T t).le_opNorm x |>.trans
          (mul_le_mul_of_nonneg_right (hbound t (le_of_lt ht)) (norm_nonneg _))) (Real.exp_pos _).le
      _ = (C * ‖x‖) * (Real.exp (-a*t) * Real.exp (C*t)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  unfold laplaceOrbit
  refine (norm_integral_le_of_norm_le hg hle).trans_eq ?_
  rw [integral_const_mul, integral_exp_mul_Ioi (sub_neg.mpr ha)]
  simp only [mul_zero, Real.exp_zero]
  field_simp [sub_ne_zero.mpr ha.ne, sub_ne_zero.mpr ha.ne']
  ring

noncomputable def laplaceOperator (T : ℝ → E →L[ℂ] E) {a C : ℝ}
    (ha : C < a) (hbound : ∀ t : ℝ, 0 ≤ t → ‖T t‖ ≤ C * Real.exp (C*t))
    (hint : ∀ x : E, IntegrableOn (fun t : ℝ => Real.exp (-a*t) • T t x) (Ioi 0)) :
    E →L[ℂ] E :=
  (show E →ₗ[ℂ] E from
    { toFun := laplaceOrbit T a
      map_add' := fun x y => by
        simp only [laplaceOrbit, map_add, smul_add]
        exact integral_add (hint x) (hint y)
      map_smul' := fun c x => by
        simp only [laplaceOrbit, map_smul, RingHom.id_apply]
        simp_rw [smul_comm (Real.exp _) c]
        exact integral_smul c _ }).mkContinuous (C / (a-C)) (norm_laplaceOrbit_le T ha hbound)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- The simple-function approximation in Mathlib's proof of
`Convex.integral_mem`, applied to a closed cone with base point zero. -/
theorem integral_mem_closed_cone {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (P : AddSubmonoid E) (hclosed : IsClosed (P : Set E))
    (hsmul : ∀ (c : ℝ), 0 ≤ c → ∀ x ∈ P, c • x ∈ P)
    {f : α → E} (hi : Integrable f μ) (hf : ∀ᵐ t ∂μ, f t ∈ P) :
    (∫ t, f t ∂μ) ∈ P := by
  borelize E
  obtain ⟨g, hgm, heq⟩ := hi.aestronglyMeasurable
  let s : Set E := (range g ∪ {0}) ∩ P
  have : SeparableSpace s :=
    ((hgm.isSeparable_range.union (countable_singleton (0 : E)).isSeparable).mono inter_subset_left).separableSpace
  have hz : (0 : E) ∈ s := ⟨Or.inr rfl, P.zero_mem⟩
  have hg : ∀ᵐ x ∂μ, g x ∈ closure s := by
    filter_upwards [hf, heq] with t ht he
    exact subset_closure ⟨Or.inl (mem_range_self t), he ▸ ht⟩
  rw [integral_congr_ae heq]
  have hig := (integrable_congr heq).mp hi
  have ht := tendsto_integral_approxOn_of_measurable hig hgm.measurable hg hz (integrable_zero _ _ _)
  refine hclosed.mem_of_tendsto ht (Eventually.of_forall ?_)
  intro n
  rw [SimpleFunc.integral_eq]
  apply P.sum_mem
  intro x hx
  obtain ⟨t, rfl⟩ := SimpleFunc.mem_range.mp hx
  exact hsmul _ (ENNReal.toReal_nonneg) _ (SimpleFunc.approxOn_mem hgm.measurable hz n t).2

theorem laplaceOrbit_preserves_cone {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Lattice F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F] [CompleteSpace F]
    {j : F →ₗᵢ[ℝ] E} {T : ℝ → E →L[ℂ] E} (hT : IsPositiveC0Semigroup j T) (a : ℝ)
    (hint : ∀ x : E, IntegrableOn (fun t : ℝ => Real.exp (-a*t) • T t x) (Ioi 0))
    (x : F) (hx : 0 ≤ x) : laplaceOrbit T a (j x) ∈ embeddedPositiveCone j := by
  have hscalar (c : ℝ) (hc : 0 ≤ c) (y : E) (hy : y ∈ embeddedPositiveCone j) :
      c • y ∈ embeddedPositiveCone j := by
    rw [← IsScalarTower.algebraMap_smul ℂ c y]
    exact embeddedPositiveCone_smul hc hy
  unfold laplaceOrbit
  refine integral_mem_closed_cone _ (isClosed_embeddedPositiveCone (j := j)) hscalar (hint _) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  exact hscalar _ (Real.exp_pos _).le _
    ((mapsTo_embeddedPositiveCone_iff.mpr (hT.positive t ht.le)) (show j x ∈ embeddedPositiveCone j from ⟨x, hx, rfl⟩))

end CyclicityPalo
