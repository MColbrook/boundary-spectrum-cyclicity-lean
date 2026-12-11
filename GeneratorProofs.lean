module

public import LaplaceProofs
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-! Identification of the Laplace transform with the inverse of the strong generator graph. -/

open Set MeasureTheory Filter Topology

namespace CyclicityPalo

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  {j : F →ₗᵢ[ℝ] E} {T : ℝ → E →L[ℂ] E}

theorem laplaceOrbit_commutes (hT : IsPositiveC0Semigroup j T) (a : ℝ)
    (hi : ∀ x : E, IntegrableOn (fun t : ℝ => Real.exp (-a*t) • T t x) (Ioi 0))
    (s : ℝ) (hs : 0 ≤ s) (x : E) : T s (laplaceOrbit T a x) = laplaceOrbit T a (T s x) := by
  unfold laplaceOrbit
  change ((T s).restrictScalars ℝ) (∫ t : ℝ in Ioi 0, Real.exp (-a*t) • T t x) = _
  rw [← ((T s).restrictScalars ℝ).integral_comp_comm (hi x)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change ((T s).restrictScalars ℝ) (Real.exp (-a*t) • T t x) = Real.exp (-a*t) • T t (T s x)
  rw [((T s).restrictScalars ℝ).map_smul]
  congr 1
  change ((T s).comp (T t)) x = ((T t).comp (T s)) x
  rw [← hT.add_time s t hs ht.le, ← hT.add_time t s ht.le hs, add_comm]

/-- Translating the Laplace integral expresses the orbit of the transform as
a difference between the full integral and an integral over [0,s]. -/
theorem laplaceOrbit_semigroup_identity (hT : IsPositiveC0Semigroup j T) (a : ℝ)
    (hi : ∀ x : E, IntegrableOn (fun t : ℝ => Real.exp (-a*t) • T t x) (Ioi 0))
    (s : ℝ) (hs : 0 ≤ s) (x : E) :
    T s (laplaceOrbit T a x) = Real.exp (a*s) •
      (laplaceOrbit T a x - ∫ t : ℝ in (0:ℝ)..s, Real.exp (-a*t) • T t x) := by
  let f (t : ℝ) := Real.exp (-a*t) • T t x
  have hchange : (∫ t : ℝ in Ioi 0, f (t+s)) = ∫ t : ℝ in Ioi s, f t := by
    have h := (measurePreserving_add_right volume s).setIntegral_preimage_emb
      (Homeomorph.addRight s).isClosedEmbedding.measurableEmbedding f (Ioi s)
    have hpre : (fun t : ℝ => t+s) ⁻¹' Ioi s = Ioi 0 := by ext t; simp
    rwa [hpre] at h
  have htail := intervalIntegral.integral_Ioi_sub_Ioi (hi x) hs
  change laplaceOrbit T a x - (∫ t : ℝ in Ioi s, f t) = _ at htail
  have hshort : laplaceOrbit T a x - (∫ t : ℝ in (0:ℝ)..s, Real.exp (-a*t) • T t x) =
      ∫ t : ℝ in Ioi s, f t := by rw [← htail]; abel
  rw [laplaceOrbit_commutes hT a hi s hs, hshort]
  unfold laplaceOrbit
  rw [← hchange, ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [f, smul_smul, ← Real.exp_add, hT.add_time t s ht.le hs, ContinuousLinearMap.comp_apply]
  congr 2
  ring

theorem laplaceOrbit_generator_derivative (hT : IsPositiveC0Semigroup j T) (a : ℝ)
    (hi : ∀ x : E, IntegrableOn (fun t : ℝ => Real.exp (-a*t) • T t x) (Ioi 0)) (x : E) :
    HasDerivWithinAt (fun t => T t (laplaceOrbit T a x))
      (a • laplaceOrbit T a x - x) (Ici 0) 0 := by
  let g (t : ℝ) := Real.exp (-a * max t 0) • T (max t 0) x
  have hg : Continuous g := by
    have hc : Continuous (fun t : ℝ => T (max t 0) x) :=
      (hT.strong_continuity x).comp_continuous (continuous_id.max continuous_const) (fun t => le_max_right t 0)
    exact (Real.continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const))).smul hc
  have hprim := (hg.integral_hasStrictDerivAt 0 0).hasDerivAt
  have hg0 : g 0 = x := by simp [g, hT.zero_time]
  rw [hg0] at hprim
  have he : HasDerivAt (fun s : ℝ => Real.exp (a*s)) a 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul a).exp)
  have hg' := he.smul ((hasDerivAt_const (0 : ℝ) (laplaceOrbit T a x)).sub hprim)
  have hder : HasDerivWithinAt (fun s : ℝ => Real.exp (a*s) •
      (laplaceOrbit T a x - ∫ t in (0:ℝ)..s, g t)) (a • laplaceOrbit T a x - x) (Ici 0) 0 := by
    convert hg'.hasDerivWithinAt (s := Ici 0) using 1
    simp [sub_eq_add_neg, add_comm]
  apply hder.congr ?_ (by simp [hT.zero_time])
  intro s hs
  rw [laplaceOrbit_semigroup_identity hT a hi s hs]
  congr 2
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hs] at ht
  simp [g, max_eq_left ht.1]

/-- The Laplace transform is the inverse of the shifted generator relation.
The right derivative at zero is taken in the original Banach-space norm. -/
theorem isResolvent_laplaceOperator (hT : IsPositiveC0Semigroup j T)
    {A : Submodule ℂ (E × E)} (hA : IsGeneratorGraph T A)
    {a C : ℝ} (ha : C < a) (hb : ∀ t : ℝ, 0 ≤ t → ‖T t‖ ≤ C * Real.exp (C*t))
    (hi : ∀ x : E, IntegrableOn (fun t : ℝ => Real.exp (-a*t) • T t x) (Ioi 0)) :
    IsResolvent A (a:ℂ) (laplaceOperator T ha hb hi) := by
  let R := laplaceOperator T ha hb hi
  have hcast (v : E) : (a:ℂ) • v = a • v := IsScalarTower.algebraMap_smul ℂ a v
  have hr (v : E) : HasDerivWithinAt (fun t => T t (R v)) (a • R v - v) (Ici 0) 0 :=
    laplaceOrbit_generator_derivative hT a hi v
  intro x y
  rw [hA]
  change _ ↔ R ((a:ℂ) • x - y) = x
  constructor
  · intro hx
    have hcomp := (R.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 hx
    have hcomm : HasDerivWithinAt (fun t => T t (R x)) (R y) (Ici 0) 0 := by
      apply hcomp.congr
      · exact fun t ht => laplaceOrbit_commutes hT a hi t ht x
      · exact laplaceOrbit_commutes hT a hi 0 le_rfl x
    have huniq := (hcomm.derivWithin (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici)).symm.trans
      ((hr x).derivWithin (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici))
    rw [map_sub, map_smul, huniq, hcast]
    abel
  · intro h
    have hh := hr ((a:ℂ) • x - y)
    rwa [h, hcast, sub_sub_cancel] at hh

/-- Positivity of the generator resolvent on a real half-line for every
positive strongly continuous semigroup in the manuscript. -/
theorem positiveC0Semigroup_resolventPositive [IsOrderedAddMonoid F] [IsOrderedModule ℝ F]
    [HasSolidNorm F] [CompleteSpace F] (hT : IsPositiveC0Semigroup j T)
    {A : Submodule ℂ (E × E)} (hA : IsGeneratorGraph T A) : IsResolventPositive j A := by
  obtain ⟨C, hC, hb⟩ := hT.exponential_bound
  obtain ⟨D, _, hd⟩ := hT.integrable_laplace_orbits
  refine ⟨max C D, ?_⟩
  intro a ha
  have hac := (le_max_left C D).trans_lt ha
  have had := (le_max_right C D).trans_lt ha
  have hi (x : E) := (hd a had x).mono_set Ioi_subset_Ici_self
  refine ⟨laplaceOperator T hac hb hi, isResolvent_laplaceOperator hT hA hac hb hi, ?_⟩
  intro x hx
  obtain ⟨y, hy, he⟩ := laplaceOrbit_preserves_cone hT a hi x hx
  exact ⟨y, hy, he.symm⟩

end CyclicityPalo
