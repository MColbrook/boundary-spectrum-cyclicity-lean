module

public import ResolventAnalytic
public import VolterraSpectrum

@[expose] public section

namespace CyclicityPalo

open Filter Set
open scoped unitInterval Topology

set_option synthInstance.maxSize 512
set_option maxSynthPendingDepth 64
set_option synthInstance.maxHeartbeats 1000000

/-- The perturbed resolvent is holomorphic away from the listed points and has an
essential singularity at each of them, in the operator norm. -/
theorem volterraRotationResolvent_essential (n : ℤ) :
    (∀ᶠ z : ℂ in 𝓝[≠] ((n:ℂ)*Complex.I), AnalyticAt ℂ volterraRotationResolvent z) ∧
    ¬ MeromorphicAt volterraRotationResolvent ((n:ℂ)*Complex.I) := by
  have hoff (z : ℂ) : z ∈ relationResolventSet volterraRotationGenerator ↔
      z ∉ range (fun m : ℤ => (m:ℂ)*Complex.I) := by
    rw [← volterraRotationGenerator_spectrum]
    simp [relationSpectrum]
  constructor
  · filter_upwards [eventually_avoids_imaginary_integers n] with z hz
    exact analyticAt_graph_resolvent volterraRotationResolvent
      (fun w hw => isResolvent_volterraRotationGenerator ((hoff w).mp hw)) ((hoff z).mpr hz)
  · let e := rotationMode n (1:C(unitInterval,ℂ))
    let L : (VolterraSpace →L[ℂ] VolterraSpace) →L[ℂ] ℂ :=
      (ContinuousMap.evalCLM ℂ (1:unitInterval)).comp
        ((ContinuousMap.evalCLM ℂ (0:AngularCircle)).comp (ContinuousLinearMap.apply ℂ VolterraSpace e))
    exact not_meromorphic_of_mode_evaluation volterraRotationResolvent L n
      (fun _ hz => volterraRotationResolvent_at_endpoint hz n)

/-- At every positive real parameter the scaled resolvent norm is exactly exp(1/a). -/
theorem norm_scaled_volterraRotationResolvent {a : ℝ} (ha : 0 < a) :
    ‖(a:ℂ) • volterraRotationResolvent (a:ℂ)‖ = Real.exp (1/a) := by
  have hreal : (a:ℂ) ∉ range (fun n : ℤ => (n:ℂ)*Complex.I) := by
    rintro ⟨n,hn⟩
    have := congrArg Complex.re hn
    simp at this
    linarith
  let R := volterraRotationResolvent (a:ℂ)
  have hupper : ‖R‖ ≤ a⁻¹ * Real.exp a⁻¹ :=
    norm_resolvent_series_le ha _ _ (norm_rotationResolvent_real_le ha) norm_fiberVolterra_pow_le
  let e := rotationMode 0 (1:C(unitInterval,ℂ))
  have he : e = (1:VolterraSpace) := by ext θ x; simp [e,rotationMode, -fourier_apply, fourier_zero]
  have hnorm : ‖e‖ = 1 := by rw [he]; exact norm_one
  have heval := volterraRotationResolvent_at_endpoint hreal 0
  have hval : ‖R e 0 1‖ = a⁻¹ * Real.exp a⁻¹ := by
    change ‖volterraRotationResolvent _ (rotationMode 0 _) 0 1‖ = _
    rw [heval]
    simp [volterraScalarPole, norm_mul, Complex.norm_real,Real.norm_of_nonneg ha.le,
      Complex.norm_exp, ← Complex.ofReal_inv]
  change ‖(a:ℂ) • R‖ = _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le, one_div]
  have hlower : a⁻¹ * Real.exp a⁻¹ ≤ ‖R‖ := by
    calc
      _ = ‖R e 0 1‖ := hval.symm
      _ ≤ ‖R e 0‖ := (R e 0).norm_coe_le_norm _
      _ ≤ ‖R e‖ := (R e).norm_coe_le_norm _
      _ ≤ ‖R‖ * ‖e‖ := R.le_opNorm e
      _ = ‖R‖ := by rw [hnorm, mul_one]
  rw [le_antisymm hupper hlower, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

theorem scaled_volterraRotationResolvent_tendsto :
    Tendsto (fun a : ℝ => ‖(a:ℂ) • volterraRotationResolvent (a:ℂ)‖) (𝓝[>] 0) atTop := by
  have h := Real.tendsto_exp_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  simpa [Function.comp_apply, one_div] using (norm_scaled_volterraRotationResolvent ha).symm

end CyclicityPalo
