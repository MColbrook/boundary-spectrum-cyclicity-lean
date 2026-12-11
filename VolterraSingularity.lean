module

public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

/-! # The scalar essential singularities detected by the Volterra modes -/

@[expose] public section

namespace CyclicityPalo

open Filter Set
open scoped Topology

/-- Evaluating the resolvent on the `n`th Fourier mode at `(0,1)`
produces this function with `a = in`. -/
noncomputable def volterraScalarPole (a z : ℂ) : ℂ :=
  (z - a)⁻¹ * Complex.exp (z - a)⁻¹

theorem analyticAt_volterraScalarPole {a z : ℂ} (hz : z ≠ a) :
    AnalyticAt ℂ (volterraScalarPole a) z := by
  have h : AnalyticAt ℂ (fun w : ℂ => (w - a)⁻¹) z :=
    (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hz)
  exact h.mul h.cexp'

/-- No finite power of the local parameter removes the singularity. Along
the positive real approach the exponential dominates every such power. -/
theorem not_meromorphicAt_volterraScalarPole (a : ℂ) : ¬ MeromorphicAt (volterraScalarPole a) a := by
  rintro ⟨n, hn⟩
  let g (z : ℂ) := (z - a) ^ n • volterraScalarPole a z
  let path (t : ℝ) : ℂ := a + ((t⁻¹ : ℝ) : ℂ)
  have hg0 : g a = 0 := by simp [g, volterraScalarPole]
  have hp : Tendsto path atTop (𝓝 a) := by
    simpa [path] using
      (tendsto_const_nhds (x := a)).add
        ((Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ)))
  have hlim : Tendsto (fun t : ℝ => ‖g (path t)‖) atTop (𝓝 0) := by
    have hcont : ContinuousAt g a := hn.continuousAt
    simpa only [Function.comp_def, hg0, norm_zero] using hcont.norm.tendsto.comp hp
  have hexp : Tendsto (fun t : ℝ => Real.exp t / t ^ n) atTop atTop := by
    simpa only [Real.rpow_natCast] using tendsto_exp_div_rpow_atTop (n : ℝ)
  have hsmall := (tendsto_order.mp hlim).2 1 zero_lt_one
  have hlarge := (tendsto_atTop.mp hexp) 2
  obtain ⟨t, hlt, hge, ht⟩ := (hsmall.and (hlarge.and (eventually_ge_atTop (1 : ℝ)))).exists
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have he : ‖g (path t)‖ = Real.exp t / t ^ n * t := by
    simp only [g, path, volterraScalarPole, add_sub_cancel_left, smul_eq_mul, norm_mul,
      norm_pow, Complex.norm_real, Complex.ofReal_inv, norm_inv, inv_inv,
      Complex.norm_exp, Complex.ofReal_re, Real.norm_eq_abs, abs_of_pos ht0]
    rw [inv_pow]
    ring
  rw [he] at hlt
  nlinarith

end CyclicityPalo
