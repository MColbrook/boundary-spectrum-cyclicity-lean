module

public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Fourier approximants for a resolvent family in a complex Banach algebra. -/

open Filter Topology
open scoped NNReal ENNReal BigOperators

namespace CyclicityFourier

noncomputable def phase (a η : ℝ) : ℂ := Complex.exp (((-η / a : ℝ) : ℂ) * Complex.I)

noncomputable def parameter (lam a η : ℝ) : ℂ :=
  (lam : ℂ) + (a : ℂ) * (1 - phase a η)

@[simp] theorem norm_phase (a η : ℝ) : ‖phase a η‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_add (a η δ : ℝ) : phase a (η + δ) = phase a η * phase a δ := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem parameter_re_ge (lam a η : ℝ) (ha : 0 ≤ a) : lam ≤ (parameter lam a η).re := by
  have hle : (phase a η).re ≤ 1 := (Complex.re_le_norm _).trans_eq (norm_phase _ _)
  simpa [parameter, Complex.mul_re] using
    (le_add_of_nonneg_right (a := lam) (mul_nonneg ha (sub_nonneg.mpr hle)))

theorem phase_power (a η : ℝ) (m : ℕ) :
    phase a η ^ m = Complex.exp (((-(η * m) / a : ℝ) : ℂ) * Complex.I) := by
  rw [phase, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem parameter_tendsto (lam η : ℝ) :
    Tendsto (fun a : ℝ ↦ parameter lam a η) atTop (𝓝 ((lam : ℂ) + (η : ℂ) * Complex.I)) := by
  let d : ℂ := -((η : ℂ) * Complex.I)
  have hder : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * d)) d 0 := by
    have h := (((hasDerivAt_id (0 : ℂ)).mul_const d).cexp).comp_ofReal (z := (0 : ℝ))
    simpa using h
  have hs := hder.tendsto_slope_zero_right.comp
    (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))
  have hderiv : Tendsto (fun a : ℝ ↦ (a : ℂ) * (phase a η - 1)) atTop (𝓝 d) := by
    convert hs using 1
    ext a
    simp only [Function.comp_apply, zero_add, inv_inv, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, Complex.real_smul, phase, d, Complex.ofReal_inv]
    congr 2
    push_cast
    ring_nf
  have h := (tendsto_const_nhds (x := (lam : ℂ))).sub hderiv
  simpa only [parameter, mul_sub, mul_one, sub_sub_eq_add_sub, d, sub_neg_eq_add,
    add_sub_assoc] using h

section BanachAlgebra

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- In the spectral-radius disc, the Taylor series of the inverse has coefficients
equal to powers even when the norm of the base element exceeds one. -/
theorem neumann_fourier (D : B) (hD : spectralRadius ℂ D < 1) (c : ℂ) (hc : ‖c‖ ≤ 1) :
    HasSum (fun m : ℕ ↦ c ^ m • D ^ m) (Ring.inverse (1 - c • D)) ∧
      Summable (fun m : ℕ ↦ ‖D ^ m‖) := by
  have hi : (1 : ℝ≥0∞) < (spectralRadius ℂ D)⁻¹ := by
    simpa using (ENNReal.inv_lt_inv.mpr hD)
  obtain ⟨r, hr, hri⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hi
  have hr₀ : 0 < r := by exact_mod_cast (lt_trans zero_lt_one hr)
  let p : FormalMultilinearSeries ℂ ℂ B :=
    fun m ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin m) (D ^ m)
  have hpower : HasFPowerSeriesOnBall (fun z : ℂ ↦ Ring.inverse (1 - z • D)) p 0 r :=
    (spectrum.hasFPowerSeriesOnBall_inverse_one_sub_smul ℂ D).exchange_radius
      ((spectrum.differentiableOn_inverse_one_sub_smul hri).hasFPowerSeriesOnBall hr₀)
  have hcr : c ∈ Metric.eball (0 : ℂ) (r : ℝ≥0∞) := by
    rw [mem_eball_zero_iff]
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (show ‖c‖₊ ≤ 1 from hc)) hr
  have hsum := hpower.hasSum hcr
  have habs := p.summable_norm_mul_pow (r := 1) (hr.trans_le hpower.r_le)
  constructor
  · simpa [p] using hsum
  · simpa [p] using habs

theorem coefficient_series (Q : B) (a η : ℝ)
    (hD : spectralRadius ℂ ((a : ℂ) • Q) < 1) :
    HasSum (fun m : ℕ ↦ phase a η ^ m • (Q * ((a : ℂ) • Q) ^ m))
      (Q * Ring.inverse (1 - phase a η • ((a : ℂ) • Q))) ∧
      Summable (fun m : ℕ ↦ ‖Q * ((a : ℂ) • Q) ^ m‖) := by
  obtain ⟨hs, hnorm⟩ := neumann_fourier ((a : ℂ) • Q) hD (phase a η) (norm_phase _ _).le
  constructor
  · simpa only [mul_smul_comm] using hs.mul_left Q
  · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ norm_mul_le _ _) (hnorm.mul_left ‖Q‖)

/-- The two-parameter resolvent identity on the open right half-plane. -/
def HasResolventIdentity (R : ℂ → B) : Prop :=
  ∀ z w : ℂ, 0 < z.re → 0 < w.re →
    R z - R w = (w - z) • (R z * R w)

omit [CompleteSpace B] in
private theorem inverse_pencil (R : ℂ → B) (hr : HasResolventIdentity R)
    {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re)
    (hu : IsUnit (1 - (w - z) • R w)) :
    R w * Ring.inverse (1 - (w - z) • R w) = R z := by
  have hp : R z * (1 - (w - z) • R w) = R w := by
    rw [mul_sub, mul_one, mul_smul_comm, ← hr z w hz hw]
    abel
  calc
    _ = (R z * (1 - (w - z) • R w)) * Ring.inverse (1 - (w - z) • R w) :=
      congrArg (· * Ring.inverse (1 - (w - z) • R w)) hp.symm
    _ = R z := by rw [mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

theorem continuousAt_resolvent (R : ℂ → B) (hr : HasResolventIdentity R)
    {w : ℂ} (hw : 0 < w.re) : ContinuousAt R w := by
  let P (z : ℂ) := 1 - (w - z) • R w
  have hP : Continuous P :=
    continuous_const.sub ((continuous_const.sub continuous_id).smul continuous_const)
  have hPw : IsUnit (P w) := by simp [P]
  have hI : ContinuousAt (fun z ↦ Ring.inverse (P z)) w :=
    ((differentiableAt_inverse (𝕜 := ℂ) hPw).continuousAt).comp hP.continuousAt
  have he : (fun z ↦ R w * Ring.inverse (P z)) =ᶠ[𝓝 w] R := by
    filter_upwards [((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw),
      (Units.isOpen.preimage hP).mem_nhds hPw] with z hz hu
    exact inverse_pencil R hr hz hw hu
  exact (continuousAt_congr he).mp (continuousAt_const.mul hI)

/-- The Fourier series of Lemma 2.2 at each finite discretization parameter. -/
theorem resolvent_fourier_series (R : ℂ → B) (hr : HasResolventIdentity R)
    (lam a η : ℝ) (hlam : 0 < lam) (ha : 0 < a)
    (hD : spectralRadius ℂ ((a : ℂ) • R ((lam : ℂ) + a)) < 1) :
    HasSum (fun m : ℕ ↦ phase a η ^ m •
      (R ((lam : ℂ) + a) * ((a : ℂ) • R ((lam : ℂ) + a)) ^ m))
      (R (parameter lam a η)) := by
  let Q := R ((lam : ℂ) + a)
  have hs := (coefficient_series Q a η hD).1
  have hi : (1 : ℝ≥0∞) < (spectralRadius ℂ ((a : ℂ) • Q))⁻¹ := by
    simpa using (ENNReal.inv_lt_inv.mpr hD)
  have hu : IsUnit (1 - phase a η • ((a : ℂ) • Q)) :=
    spectrum.isUnit_one_sub_smul_of_lt_inv_radius (by
      simpa only [phase, Complex.nnnorm_exp_ofReal_mul_I, ENNReal.coe_one] using hi)
  have hscale : ((lam : ℂ) + a - parameter lam a η) = phase a η * (a : ℂ) := by
    unfold parameter
    ring
  have hz : 0 < (parameter lam a η).re := hlam.trans_le (parameter_re_ge _ _ _ ha.le)
  have hw : 0 < ((lam : ℂ) + a).re := by simp; linarith
  have hinv := inverse_pencil R hr hz hw (by simpa only [hscale, ← smul_smul] using hu)
  have heq : Q * Ring.inverse (1 - phase a η • ((a : ℂ) • Q)) =
      R (parameter lam a η) := by simpa only [hscale, ← smul_smul] using hinv
  rw [← heq]
  exact hs

theorem resolvent_averages_tendsto (R : ℂ → B) (hr : HasResolventIdentity R)
    (lam η β : ℝ) (hlam : 0 < lam) (s : Finset ℤ) (p : ℤ → ℝ) (U : Bˣ) :
    Tendsto (fun a : ℝ ↦ ∑ j ∈ s, (p j : ℂ) •
      ((↑(U ^ (-j)) : B) * R (parameter lam a (η + j * β)) * (↑(U ^ j) : B)))
      atTop (𝓝 (∑ j ∈ s, (p j : ℂ) • ((↑(U ^ (-j)) : B) *
        R ((lam : ℂ) + ((η + j * β : ℝ) : ℂ) * Complex.I) * (↑(U ^ j) : B)))) := by
  apply tendsto_finsetSum
  intro j hj
  have hp : 0 < ((lam : ℂ) + ((η + j * β : ℝ) : ℂ) * Complex.I).re := by simpa
  have h := (continuousAt_resolvent R hr hp).tendsto.comp (parameter_tendsto lam (η + j * β))
  exact tendsto_const_nhds.smul ((tendsto_const_nhds.mul h).mul tendsto_const_nhds)

/-- In the translated average the phase depending on the frequency is common to
all terms of coefficient number `m`. The two factors of `U` retain their order. -/
theorem averaged_coefficient_series (R : ℂ → B) (hr : HasResolventIdentity R)
    (lam a η β : ℝ) (hlam : 0 < lam) (ha : 0 < a) (s : Finset ℤ)
    (p : ℤ → ℝ) (U : Bˣ)
    (hD : spectralRadius ℂ ((a : ℂ) • R ((lam : ℂ) + a)) < 1) :
    HasSum (fun m : ℕ ↦ phase a η ^ m • ∑ j ∈ s,
      ((p j : ℂ) * phase a (j * β) ^ m) •
        ((↑(U ^ (-j)) : B) * (R ((lam : ℂ) + a) *
          ((a : ℂ) • R ((lam : ℂ) + a)) ^ m) * (↑(U ^ j) : B)))
      (∑ j ∈ s, (p j : ℂ) • ((↑(U ^ (-j)) : B) *
        R (parameter lam a (η + j * β)) * (↑(U ^ j) : B))) := by
  have h (j : ℤ) := (((resolvent_fourier_series R hr lam a (η + j * β) hlam ha hD).mul_left
    (↑(U ^ (-j)) : B)).mul_right (↑(U ^ j) : B)).const_smul (p j : ℂ)
  convert hasSum_sum (s := s) (fun j _ ↦ h j) using 1
  funext m
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [phase_add, mul_pow, mul_smul_comm, smul_mul_assoc, smul_smul]
  congr 1
  ring

end BanachAlgebra

end CyclicityFourier
