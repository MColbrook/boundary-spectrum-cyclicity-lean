module

public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import MaximumPrinciple

@[expose] public section

/-! Circle mean inequalities for powers of a holomorphic Banach-algebra family. -/

open Filter Metric Real Set MeasureTheory MeromorphicOn
open scoped Topology ENNReal NNReal

namespace CyclicityVesentini

/-- Every zero in the Jensen formula contributes a nonnegative amount. -/
theorem scalar_log_submean {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c |R|)) (hc : f c ≠ 0) :
    Real.log ‖f c‖ ≤ circleAverage (fun z ↦ Real.log ‖f z‖) c R := by
  rw [hf.circleAverage_log_norm hR.ne' hc]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro u
  by_cases hu : u ∈ closedBall c |R|
  · apply mul_nonneg (mod_cast hf.divisor_nonneg ..)
    by_cases h : c = u
    · simp [h]
    have hdist : 0 < ‖c - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have hub : ‖c - u‖ ≤ R := by
      simpa only [mem_closedBall, dist_eq_norm', abs_of_pos hR] using hu
    exact Real.log_nonneg (by simpa only [← div_eq_mul_inv, one_le_div hdist] using hub)
  · simp [hu]

/-- Norming a single vector by a functional reduces the vector-valued
positive logarithm to the scalar Jensen inequality. -/
theorem vector_posLog_submean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c |R|)) :
    Real.posLog ‖f c‖ ≤ circleAverage (fun z ↦ Real.posLog ‖f z‖) c R := by
  by_cases hsmall : ‖f c‖ ≤ 1
  · rw [(Real.posLog_eq_zero_iff _).mpr (by simpa using hsmall)]
    exact circleAverage_nonneg_of_nonneg fun _ _ ↦ Real.posLog_nonneg
  obtain ⟨L, hL, hLc⟩ := exists_dual_vector'' ℂ (f c)
  let g (z : ℂ) := L (f z)
  have hg : AnalyticOnNhd ℂ g (closedBall c |R|) := fun z hz ↦
    (L.analyticAt _).comp (hf z hz)
  have hnorm : ‖g c‖ = ‖f c‖ := by simp [g, hLc]
  have hgc : g c ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; linarith)
  rw [Real.posLog_eq_log (by simpa using (le_of_not_ge hsmall : 1 ≤ ‖f c‖))]
  calc
    Real.log ‖f c‖ = Real.log ‖g c‖ := by rw [hnorm]
    _ ≤ _ := scalar_log_submean hR hg hgc
    _ ≤ _ := by
      apply circleAverage_mono (hg.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
        (Real.continuous_posLog.comp_continuousOn
          (hf.continuousOn.norm.mono sphere_subset_closedBall)).circleIntegrable'
      intro z _
      have hdom : ‖g z‖ ≤ ‖f z‖ :=
        (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans_eq (one_mul _))
      exact (le_max_right 0 (Real.log ‖g z‖)).trans
        (Real.posLog_le_posLog (by linarith [norm_nonneg (g z)]) hdom)

section Powers

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- The averaged positive logarithms of the positive nth roots are evaluated
on the actual operator powers; the algebra may be noncommutative. -/
theorem power_root_submean {F : ℂ → A} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hF : AnalyticOnNhd ℂ F (closedBall c |R|)) (n : ℕ) :
    Real.posLog (‖F c ^ (n + 1)‖ ^ (1 / (n + 1 : ℝ))) ≤
      circleAverage (fun z ↦ Real.posLog (‖F z ^ (n + 1)‖ ^ (1 / (n + 1 : ℝ)))) c R := by
  have h := vector_posLog_submean hR (hF.pow (n + 1))
  have he (z : ℂ) : Real.posLog (‖F z ^ (n + 1)‖ ^ (1 / (n + 1 : ℝ))) =
      (1 / (n + 1 : ℝ)) • Real.posLog ‖F z ^ (n + 1)‖ :=
    Real.posLog_rpow (by linarith [norm_nonneg (F z ^ (n + 1))]) (by positivity)
  simp_rw [he]
  rw [circleAverage_fun_smul]
  exact mul_le_mul_of_nonneg_left h (by positivity)

variable [CompleteSpace A]

private noncomputable def truncRoot (a : A) (n : ℕ) : ℝ :=
  Real.posLog (‖a ^ (n + 1)‖ ^ (1 / (n + 1 : ℝ)))

omit [CompleteSpace A] [NormedAlgebra ℂ A] in
private theorem truncRoot_le (a : A) (n : ℕ) : truncRoot a n ≤ Real.posLog ‖a‖ := by
  apply Real.posLog_le_posLog ((by norm_num : (-1 : ℝ) ≤ 0).trans
    (Real.rpow_nonneg (norm_nonneg _) _))
  calc
    _ ≤ (‖a‖ ^ (n + 1)) ^ (1 / ((n : ℝ) + 1)) :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_pow_le' a (Nat.succ_pos n)) (by positivity)
    _ = ‖a‖ := by
      simpa only [one_div, Nat.cast_add_one] using
        Real.pow_rpow_inv_natCast (norm_nonneg a) (Nat.succ_ne_zero n)

private theorem truncRoot_tendsto (a : A) :
    Tendsto (truncRoot a) atTop (𝓝 (Real.posLog (spectralRadius ℂ a).toReal)) := by
  have hfin : spectralRadius ℂ a ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnnorm a)
  have hh := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a).comp
    (tendsto_add_atTop_nat 1)
  have hreal := (ENNReal.tendsto_toReal_iff (fun _ ↦ ENNReal.ofReal_ne_top) hfin).mpr hh
  apply Real.continuous_posLog.continuousAt.tendsto.comp
  simpa only [Function.comp_apply, Nat.cast_add_one,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using hreal

/-- Vesentini's circle inequality for the truncated logarithm of the spectral
radius. The limit passes through the circle integral by dominated convergence. -/
theorem spectral_posLog_submean {F : ℂ → A} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hF : AnalyticOnNhd ℂ F (closedBall c |R|)) :
    Real.posLog (spectralRadius ℂ (F c)).toReal ≤
      circleAverage (fun z ↦ Real.posLog (spectralRadius ℂ (F z)).toReal) c R := by
  have hcircle : Continuous (fun t : ℝ ↦ F (circleMap c R t)) :=
    hF.continuousOn.comp_continuous (continuous_circleMap _ _)
      (fun t ↦ sphere_subset_closedBall (circleMap_mem_sphere' c R t))
  have hlim : Tendsto (fun n : ℕ ↦ circleAverage (fun z ↦ truncRoot (F z) n) c R) atTop
      (𝓝 (circleAverage (fun z ↦ Real.posLog (spectralRadius ℂ (F z)).toReal) c R)) := by
    apply Filter.Tendsto.smul tendsto_const_nhds
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ Real.posLog ‖F (circleMap c R t)‖)
    · apply Eventually.of_forall
      intro n
      have hcont : Continuous (fun t : ℝ ↦ truncRoot (F (circleMap c R t)) n) :=
        Real.continuous_posLog.comp
          ((hcircle.pow (n + 1)).norm.rpow_const (fun _ ↦ Or.inr (by positivity)))
      exact hcont.aestronglyMeasurable
    · exact Eventually.of_forall fun n ↦ ae_of_all _ fun t _ ↦ by
        have hn : 0 ≤ truncRoot (F (circleMap c R t)) n := Real.posLog_nonneg
        simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using truncRoot_le (F (circleMap c R t)) n
    · exact (Real.continuous_posLog.comp hcircle.norm).intervalIntegrable _ _
    · exact ae_of_all _ fun t _ ↦ truncRoot_tendsto (F (circleMap c R t))
  exact le_of_tendsto_of_tendsto' (truncRoot_tendsto (F c)) hlim
    (fun n ↦ power_root_submean hR hF n)

end Powers

private theorem eq_on_sphere_of_mean_ge {f : ℂ → ℝ} {M R : ℝ} {c : ℂ}
    (hM : 0 < M) (hbound : ∀ z ∈ sphere c |R|, f z ≤ M)
    (hopen : IsOpen {t : ℝ | f (circleMap c R t) < M})
    (hmean : M ≤ circleAverage f c R) :
    ∀ z ∈ sphere c |R|, f z = M := by
  intro z hz
  by_contra hne
  have hlt : f z < M := lt_of_le_of_ne (hbound z hz) hne
  obtain ⟨t, ht, htz⟩ : z ∈ circleMap c R '' Ioc 0 (2 * π) := by
    rwa [image_circleMap_Ioc]
  let U := {t : ℝ | f (circleMap c R t) < M}
  have htU : t ∈ U := by simpa [U, htz] using hlt
  have htcl : t ∈ closure (Ioo 0 (2 * π)) := by
    rw [closure_Ioo two_pi_pos.ne]
    exact ⟨ht.1.le, ht.2⟩
  have hint : (U ∩ Ioo 0 (2 * π)).Nonempty :=
    mem_closure_iff_nhds.mp htcl U (hopen.mem_nhds htU)
  have hvol : volume.restrict (Ioc 0 (2 * π)) U ≠ 0 := by
    rw [Measure.restrict_apply hopen.measurableSet]
    exact ne_of_gt (((hopen.inter isOpen_Ioo).measure_pos volume hint).trans_le
      (measure_mono (inter_subset_inter_right _ Ioo_subset_Ioc_self)))
  by_cases hfi : CircleIntegrable f c R
  · have hstrict := intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
      (f := fun t ↦ f (circleMap c R t)) (g := fun _ ↦ M)
      two_pi_pos.le hfi intervalIntegrable_const
      (Eventually.of_forall (fun t ↦ hbound _ (circleMap_mem_sphere' _ _ t))) hvol
    have hAvg : circleAverage f c R < circleAverage (fun _ : ℂ ↦ M) c R :=
      mul_lt_mul_of_pos_left hstrict (inv_pos.mpr two_pi_pos)
    rw [circleAverage_const] at hAvg
    exact hAvg.not_ge hmean
  · rw [circleAverage.integral_undef hfi] at hmean
    exact hM.not_ge hmean

/-- An upper bound attained at a point propagates on a connected domain if
the function satisfies the circle submean inequality and its strict sublevel
set is open there. -/
theorem maximum_of_submean {f : ℂ → ℝ} {Ω : Set ℂ} {M : ℝ}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) (hM : 0 < M)
    (hbound : ∀ z ∈ Ω, f z ≤ M) (hsub : IsOpen {z | z ∈ Ω ∧ f z < M})
    (hmean : ∀ c ∈ Ω, ∀ R : ℝ, 0 < R → closedBall c R ⊆ Ω →
      f c ≤ circleAverage f c R)
    {c₀ : ℂ} (hc₀ : c₀ ∈ Ω) (he₀ : f c₀ = M) : ∀ z ∈ Ω, f z = M := by
  let U := {z | z ∈ Ω ∧ f z = M}
  let V := {z | z ∈ Ω ∧ f z < M}
  have hU : IsOpen U := by
    apply Metric.isOpen_iff.mpr
    intro c hc
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ c hc.1
    refine ⟨δ, hδ, fun z hz ↦ ⟨hball hz, ?_⟩⟩
    by_cases hzc : z = c
    · exact hzc ▸ hc.2
    let r := dist z c
    have hr : 0 < r := dist_pos.mpr hzc
    have hrΩ : closedBall c r ⊆ Ω :=
      fun w hw ↦ hball (mem_ball.mpr ((mem_closedBall.mp hw).trans_lt (mem_ball.mp hz)))
    have hsΩ : sphere c |r| ⊆ Ω := by simpa [abs_of_pos hr] using
      (sphere_subset_closedBall.trans hrΩ)
    have hpre : {t : ℝ | f (circleMap c r t) < M} = (circleMap c r) ⁻¹' V := by
      ext t
      exact (and_iff_right (hsΩ (circleMap_mem_sphere' c r t))).symm
    apply eq_on_sphere_of_mean_ge hM (fun w hw ↦ hbound w (hsΩ hw))
      (hpre ▸ hsub.preimage (continuous_circleMap c r))
      (hc.2 ▸ hmean c hc.1 r hr hrΩ)
    simp [r, dist_eq_norm]
  have hd : Disjoint U V := Set.disjoint_left.mpr fun _ hu hv ↦ hv.2.ne hu.2
  have hc : Ω ⊆ U ∪ V := by
    intro z hz
    rcases (hbound z hz).eq_or_lt with he | hlt
    · exact Or.inl ⟨hz, he⟩
    · exact Or.inr ⟨hz, hlt⟩
  rcases hconn.subset_or_subset hU hsub hd hc with hu | hv
  · exact fun z hz ↦ (hu hz).2
  · exact False.elim ((hv hc₀).2.ne he₀)

section SpectralMaximum

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private theorem radius_finite (a : A) : spectralRadius ℂ a ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnnorm a)

private theorem posLog_radius_lt_log_two_iff (a : A) :
    Real.posLog (spectralRadius ℂ a).toReal < Real.log 2 ↔ spectralRadius ℂ a < 2 := by
  rw [Real.posLog_eq_log_max_one ENNReal.toReal_nonneg,
    Real.log_lt_log_iff (by positivity) (by norm_num), max_lt_iff]
  norm_num
  simpa using (ENNReal.toReal_lt_toReal (radius_finite a) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))

/-- A holomorphic Banach-algebra family of spectral radius at most two
attaining two at an interior point has spectral radius two throughout. -/
theorem spectral_radius_maximum {F : ℂ → A} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) (hF : DifferentiableOn ℂ F Ω)
    (hb : ∀ z ∈ Ω, spectralRadius ℂ (F z) ≤ 2)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (he₀ : spectralRadius ℂ (F z₀) = 2) :
    ∀ z ∈ Ω, spectralRadius ℂ (F z) = 2 := by
  let g (z : ℂ) := Real.posLog (spectralRadius ℂ (F z)).toReal
  have hg (z : ℂ) (hz : z ∈ Ω) : g z ≤ Real.log 2 := by
    change Real.posLog (spectralRadius ℂ (F z)).toReal ≤ Real.log 2
    rw [Real.posLog_eq_log_max_one ENNReal.toReal_nonneg]
    apply Real.log_le_log (by positivity)
    apply max_le (by norm_num)
    simpa using ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hb z hz)
  have hsub : IsOpen {z | z ∈ Ω ∧ g z < Real.log 2} := by
    have heq : {z | z ∈ Ω ∧ g z < Real.log 2} =
        Ω ∩ F ⁻¹' {a | spectralRadius ℂ a < 2} := by
      ext z
      exact and_congr_right (fun _ ↦ posLog_radius_lt_log_two_iff _)
    rw [heq]
    exact hF.continuousOn.isOpen_inter_preimage hΩ
      (CyclicityPalo.upperSemicontinuous_spectralRadius.isOpen_preimage _)
  have hmean (c : ℂ) (_hc : c ∈ Ω) (R : ℝ) (hR : 0 < R) (hd : closedBall c R ⊆ Ω) :
      g c ≤ circleAverage g c R :=
    spectral_posLog_submean hR ((hF.analyticOnNhd hΩ).mono (by simpa [abs_of_pos hR] using hd))
  have hg₀ : g z₀ = Real.log 2 := by
    simp [g, he₀, Real.posLog_eq_log_max_one]
  have hevery := maximum_of_submean hΩ hconn (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    hg hsub hmean hz₀ hg₀
  intro z hz
  exact (hb z hz).eq_of_not_lt (fun h ↦
    ((posLog_radius_lt_log_two_iff _).mpr h).ne (hevery z hz))

private theorem radius_two_smul (a : A) :
    (spectralRadius ℂ ((2 : ℂ) • a)).toReal = 2 * (spectralRadius ℂ a).toReal := by
  have root_lim (b : A) :
      Tendsto (fun n : ℕ ↦ ‖b ^ (n + 1)‖ ^ (1 / (n + 1 : ℝ))) atTop
        (𝓝 (spectralRadius ℂ b).toReal) := by
    have he := (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius b).comp
      (tendsto_add_atTop_nat 1)
    have hh := (ENNReal.tendsto_toReal_iff (fun _ ↦ ENNReal.ofReal_ne_top) (radius_finite b)).mpr he
    simpa only [Function.comp_apply, Nat.cast_add_one,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using hh
  apply tendsto_nhds_unique (root_lim ((2 : ℂ) • a))
  convert (root_lim a).const_mul 2 using 1
  funext n
  rw [smul_pow, norm_smul, norm_pow, Complex.norm_two, Real.mul_rpow (by positivity)
    (norm_nonneg _)]
  rw [one_div, ← Nat.cast_add_one, Real.pow_rpow_inv_natCast (by norm_num) (Nat.succ_ne_zero n)]

/-- Spectral maximum principle for general complex unital Banach algebras,
with no commutativity assumption (Lemma 3.1 of the manuscript). -/
theorem spectral_maximum_principle {H : ℂ → A} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) (hH : DifferentiableOn ℂ H Ω)
    (hbound : ∀ z ∈ Ω, spectralRadius ℂ (H z) ≤ 1) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Ω) (h₀ : (1 : ℂ) ∈ spectrum ℂ (H z₀)) :
    ∀ z ∈ Ω, (1 : ℂ) ∈ spectrum ℂ (H z) := by
  let G (z : ℂ) := CyclicityPalo.spectralMidpoint (H z)
  let F (z : ℂ) := (2 : ℂ) • G z
  have hF : DifferentiableOn ℂ F Ω := by
    change DifferentiableOn ℂ (fun z ↦ (2 : ℂ) • ((2 : ℂ)⁻¹ • ((1 : A) + H z))) Ω
    fun_prop (disch := assumption)
  have hG (z : ℂ) (hz : z ∈ Ω) : spectralRadius ℂ (G z) ≤ 1 :=
    CyclicityPalo.spectralRadius_spectralMidpoint_le_one (hbound z hz)
  have hFbound (z : ℂ) (hz : z ∈ Ω) : spectralRadius ℂ (F z) ≤ 2 := by
    apply (ENNReal.toReal_le_toReal (radius_finite _) (by norm_num)).mp
    have hh := ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) (hG z hz)
    simp only [F, radius_two_smul]
    norm_num at hh ⊢
    linarith
  have hG₀ := (CyclicityPalo.spectralRadius_spectralMidpoint_eq_one_iff (hbound z₀ hz₀)).mpr h₀
  have hF₀ : spectralRadius ℂ (F z₀) = 2 := by
    apply le_antisymm (hFbound z₀ hz₀)
    apply (ENNReal.toReal_le_toReal (by norm_num) (radius_finite _)).mp
    norm_num [F, radius_two_smul, G, hG₀]
  have hall := spectral_radius_maximum hΩ hconn hF hFbound hz₀ hF₀
  intro z hz
  apply (CyclicityPalo.spectralRadius_spectralMidpoint_eq_one_iff (hbound z hz)).mp
  apply le_antisymm (hG z hz)
  apply (ENNReal.toReal_le_toReal (by norm_num) (radius_finite _)).mp
  have he := congrArg ENNReal.toReal (hall z hz)
  simp only [F, radius_two_smul] at he
  change _ ≤ (spectralRadius ℂ (G z)).toReal
  norm_num at he ⊢
  linarith

end SpectralMaximum

end CyclicityVesentini
