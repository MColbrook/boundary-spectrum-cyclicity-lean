module

public import SemigroupProofs
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! Commutation and norm differentiability of the semigroup composed with the resolvent. -/

open Set Filter Topology

namespace CyclicityPalo

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  {j : F →ₗᵢ[ℝ] E} {T : ℝ → E →L[ℂ] E} {A : Submodule ℂ (E × E)}
  {R : E →L[ℂ] E} {t₀ t : ℝ}

omit [IsScalarTower ℝ ℂ E] in
private theorem resolvent_orbit_right_zero (hA : IsGeneratorGraph T A)
    (hR : IsResolvent A 1 R) (x : E) :
    HasDerivWithinAt (fun s => T s (R x)) (R x - x) (Ici 0) 0 := by
  rw [← hA, hR, one_smul, sub_sub_cancel]

namespace IsPositiveC0Semigroup

/-- Every semigroup element commutes with the resolvent at one. -/
theorem commute_resolvent_one (hT : IsPositiveC0Semigroup j T)
    (hA : IsGeneratorGraph T A) (hR : IsResolvent A 1 R) (ht : 0 ≤ t) :
    Commute (T t) R := by
  apply ContinuousLinearMap.ext
  intro x
  have hcomp := ((T t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt 0
    (resolvent_orbit_right_zero hA hR x)
  have haux (s : ℝ) (hs : 0 ≤ s) : T s (T t (R x)) = T t (T s (R x)) := by
    change ((T s).comp (T t)) _ = ((T t).comp (T s)) _
    rw [← hT.add_time s t hs ht, ← hT.add_time t s ht hs, add_comm]
  have hd : HasDerivWithinAt (fun s => T s (T t (R x))) (T t (R x - x)) (Ici 0) 0 :=
    hcomp.congr haux (haux 0 le_rfl)
  rw [← hA, hR, one_smul, map_sub (T t), sub_sub_cancel] at hd
  exact hd.symm

private theorem resolvent_orbit_right (hT : IsPositiveC0Semigroup j T)
    (hA : IsGeneratorGraph T A) (hR : IsResolvent A 1 R) (ht : 0 ≤ t) (x : E) :
    HasDerivWithinAt (fun s => T s (R x)) ((T t * (R - 1)) x) (Ici t) t := by
  have hcomp := ((T t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt 0
    (resolvent_orbit_right_zero hA hR x)
  have hshift : HasDerivWithinAt (fun s => s - t) 1 (Ici t) t :=
    ((hasDerivAt_id t).sub_const t).hasDerivWithinAt
  have hd := hcomp.scomp_of_eq t hshift (fun _ hs => sub_nonneg.mpr hs) (sub_self t).symm
  rw [one_smul] at hd
  have haux (s : ℝ) (hs : t ≤ s) : T s (R x) = T t (T (s - t) (R x)) := by
    change _ = ((T t).comp (T (s - t))) (R x)
    rw [← hT.add_time t _ ht (sub_nonneg.mpr hs), add_sub_cancel]
  exact hd.congr haux (haux t le_rfl)

/-- The strong right derivatives give a uniform operator norm bound after
subtracting any fixed linear function of time. -/
private theorem norm_resolvent_increment (hT : IsPositiveC0Semigroup j T)
    (hA : IsGeneratorGraph T A) (hR : IsResolvent A 1 R)
    {a b C : ℝ} {D : E →L[ℂ] E} (ha : 0 ≤ a) (hab : a ≤ b) (hC : 0 ≤ C)
    (hbound : ∀ s ∈ Icc a b, ‖T s * (R - 1) - D‖ ≤ C) :
    ‖T b * R - T a * R - (b - a) • D‖ ≤ C * (b - a) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (sub_nonneg.mpr hab))
  intro x
  let f (s : ℝ) := T s (R x) - s • D x
  let g (s : ℝ) := (T s * (R - 1) - D) x
  have hf : ContinuousOn f (Icc a b) :=
    ((hT.strong_continuity (R x)).mono (fun _ hs => ha.trans hs.1)).sub
      (continuousOn_id.smul continuousOn_const)
  have hd (s : ℝ) (hs : s ∈ Ico a b) : HasDerivWithinAt f (g s) (Ici s) s := by
    have hl := ((hasDerivAt_id s).smul_const (D x)).hasDerivWithinAt (s := Ici s)
    rw [one_smul] at hl
    exact (hT.resolvent_orbit_right hA hR (ha.trans hs.1) x).sub hl
  have hb (s : ℝ) (hs : s ∈ Ico a b) : ‖g s‖ ≤ C * ‖x‖ :=
    ((T s * (R - 1) - D).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hbound s ⟨hs.1, hs.2.le⟩) (norm_nonneg _))
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment hf hd hb b ⟨hab, le_rfl⟩
  rw [mul_right_comm] at h
  rw [sub_apply, sub_apply,
    smul_apply, sub_smul, mul_apply_eq_comp,
    mul_apply_eq_comp, sub_sub_sub_comm]
  exact h

variable [CompleteSpace E]

/-- Composition with the resolvent gives norm continuity from the right at zero. -/
theorem tendsto_mul_resolvent_one (hT : IsPositiveC0Semigroup j T)
    (hA : IsGeneratorGraph T A) (hR : IsResolvent A 1 R) :
    Tendsto (fun h : ℝ => T h * R) (𝓝[>] 0) (𝓝 R) := by
  obtain ⟨C, hC, hb⟩ := hT.uniform_bound_on_unit_interval
  have hC' : 0 ≤ C := zero_le_one.trans hC
  have h0 : T 0 = 1 := hT.zero_time
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun s => C * ‖R - 1‖ * s) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, (eventually_le_nhds zero_lt_one).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with s hs hs'
    have hs0 : 0 ≤ s := le_of_lt hs
    have h := hT.norm_resolvent_increment hA hR (D := 0) (le_refl 0) hs0
      (mul_nonneg hC' (norm_nonneg (R - 1))) (by
        intro u hu
        rw [sub_zero]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          (hb u ⟨hu.1, hu.2.trans hs'⟩) (norm_nonneg _)))
    simpa only [h0, one_mul, sub_zero, smul_zero] using h
  · simpa using (tendsto_const_nhds (x := C * ‖R - 1‖)).mul
      (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)

omit [IsScalarTower ℝ ℂ E] in
/-- Right norm continuity at one positive time implies two-sided norm
continuity at every later time, by factoring out the earlier time. -/
theorem continuousAt_of_continuousWithinAt_Ici (hT : IsPositiveC0Semigroup j T)
    (ht₀ : 0 < t₀) (hc : ContinuousWithinAt T (Ici t₀) t₀) (ht : t₀ < t) :
    ContinuousAt T t := by
  obtain ⟨C, hC, hb⟩ := hT.exponential_bound
  have hC' : 0 ≤ C := zero_le_one.trans hC
  let K := C * Real.exp (C * (t - t₀))
  have hbound (a b : ℝ) (ha : t₀ ≤ a) (hat : a ≤ t) (hab : a ≤ b) :
      ‖T b - T a‖ ≤ K * ‖T (t₀ + |b - a|) - T t₀‖ := by
    have h1 : ‖T (a - t₀)‖ ≤ K := by
      refine (hb _ (sub_nonneg.mpr ha)).trans ?_
      unfold K
      gcongr
    have h2 : T b - T a = T (a - t₀) * (T (t₀ + |b - a|) - T t₀) := by
      rw [mul_sub]
      change _ = (T (a - t₀)).comp (T (t₀ + |b - a|)) - (T (a - t₀)).comp (T t₀)
      rw [← hT.add_time _ _ (sub_nonneg.mpr ha) (add_nonneg ht₀.le (abs_nonneg _)),
        ← hT.add_time _ _ (sub_nonneg.mpr ha) ht₀.le, abs_of_nonneg (sub_nonneg.mpr hab),
        sub_add_cancel, show a - t₀ + (t₀ + (b - a)) = b by abel]
    rw [h2]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have hlim : Tendsto (fun s : ℝ => t₀ + |s - t|) (𝓝 t) (𝓝[≥] t₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun _ =>
      le_add_of_nonneg_right (abs_nonneg _)⟩
    simpa using (tendsto_const_nhds (x := t₀)).add
      ((show Tendsto (fun s : ℝ => s) (𝓝 t) (𝓝 t) from tendsto_id).sub (tendsto_const_nhds (x := t))).abs
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun s => K * ‖T (t₀ + |s - t|) - T t₀‖) ?_ ?_
  · filter_upwards [eventually_ge_nhds ht] with s hs
    rcases le_total t s with h | h
    · exact hbound t s ht.le le_rfl h
    · rw [norm_sub_rev, abs_sub_comm]
      exact hbound s t hs h h
  · simpa only [mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := K)).mul (tendsto_iff_norm_sub_tendsto_zero.mp
        (hc.tendsto.comp hlim))

/-- Beyond a time of right norm continuity, the resolvent makes the
semigroup differentiable in operator norm. -/
theorem hasDerivAt_mul_resolvent_one (hT : IsPositiveC0Semigroup j T)
    (hA : IsGeneratorGraph T A) (hR : IsResolvent A 1 R) (ht₀ : 0 < t₀)
    (hc : ContinuousWithinAt T (Ici t₀) t₀) (ht : t₀ < t) :
    HasDerivAt (fun s : ℝ => T s * R) (T t * (R - 1)) t := by
  have hcont : ContinuousAt (fun s => T s * (R - 1)) t :=
    (hT.continuousAt_of_continuousWithinAt_Ici ht₀ hc ht).mul continuousAt_const
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont ε hε
  have ht' := ht₀.trans ht
  filter_upwards [eventually_ge_nhds ht', Metric.ball_mem_nhds t hδ] with s hs hst
  have hdist : |s - t| < δ := by simpa only [Metric.mem_ball, Real.dist_eq] using hst
  have hb (u : ℝ) (hu : u ∈ uIcc t s) : ‖T u * (R - 1) - T t * (R - 1)‖ ≤ ε := by
    rw [← dist_eq_norm_sub]
    apply le_of_lt (hclose _)
    rw [Real.dist_eq, abs_lt]
    rw [abs_lt] at hdist
    rcases mem_uIcc.mp hu with h | h <;> constructor <;> linarith
  rw [Real.norm_eq_abs]
  rcases le_total t s with h | h
  · rw [uIcc_of_le h] at hb
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hT.norm_resolvent_increment hA hR ht'.le h hε.le hb
  · rw [uIcc_of_ge h] at hb
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), ← norm_neg,
      neg_sub, ← neg_sub t s, neg_smul]
    convert hT.norm_resolvent_increment hA hR hs h hε.le hb using 2
    abel

end IsPositiveC0Semigroup

end CyclicityPalo
