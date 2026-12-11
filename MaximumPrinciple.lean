module

public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# The spectral maximum principle

For general complex Banach algebras this file proves the affine spectral
reduction in Lemma 3.1 of the manuscript, upper semicontinuity of the spectral
radius, and closedness of the spectral membership condition. For commutative
complex Banach algebras it proves
the whole propagation assertion using a character and the scalar maximum
modulus principle. The general noncommutative propagation is still open here.

The manuscript gives a different proof using E. Vesentini, *On the
subharmonicity of the spectral radius*, Boll. Un. Mat. Ital. (4) 1 (1968),
427–429, and cites B. Aupetit, *A Primer on Spectral Theory*, Thm. 3.4.11.

## Mathematical argument for the remaining propagation step

The following argument is given in prose. The declarations below formalize
its affine reduction and upper semicontinuity.

Let G be the midpoint of the holomorphic family, so r(G) ≤ 1. Fix c with
r(G(c)) = 1 and a circle about c whose closed disk lies in the domain.
For each positive integer n choose a complex functional of norm one
which takes G(c)^n to its norm. This norm is at least one by spectral
mapping. Composing the functional with z ↦ 2^n G(z)^n gives a scalar
holomorphic function nonzero at c. Scalar Jensen's inequality bounds the
logarithm of its modulus at c by its circle average on the boundary.
Majorizing the boundary integrand and dividing by n gives

    log 2 ≤ average of log⁺(2 ‖G(z)^n‖^(1/n)).

Here log⁺(t) = log(max(1,t)) for t ≥ 0. The integrands are bounded above
by log⁺(2M), where M is the maximum of ‖G‖ on this circle. Gelfand's
formula and dominated convergence give log 2 ≤ average of log⁺(2r(G(z))).
This last integrand is at most log 2, hence equals log 2 almost everywhere.
It is upper semicontinuous: if it were smaller at a point it would be
smaller by a fixed positive amount on a nonempty open arc. Thus r(G) = 1
on the entire circle. Varying its radius shows that the set where r(G) = 1
is open. Upper semicontinuity and the bound r(G) ≤ 1 also make it
relatively closed. Connectedness and the initial spectral point give the
claim on the whole domain.
-/

namespace CyclicityPalo

open Set
open Filter Topology
open scoped NNReal ENNReal

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- Every spectral value lies in the disk determined by a spectral-radius bound. -/
theorem norm_le_one_of_mem_spectrum {a : A} (ha : spectralRadius ℂ a ≤ 1)
    {z : ℂ} (hz : z ∈ spectrum ℂ a) : ‖z‖ ≤ 1 := by
  have h : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ a := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le z hz le_rfl
  have hn : ‖z‖₊ ≤ 1 := by exact_mod_cast h.trans ha
  exact hn

/-- The affine spectral map used to expose the point 1 of the closed unit disk. -/
noncomputable def spectralMidpoint (a : A) : A := (2 : ℂ)⁻¹ • (1 + a)

theorem mem_spectrum_spectralMidpoint_iff (a : A) (z : ℂ) :
    (2 : ℂ)⁻¹ * (1 + z) ∈ spectrum ℂ (spectralMidpoint a) ↔ z ∈ spectrum ℂ a := by
  let c : ℂˣ := Units.mk0 (2 : ℂ)⁻¹ (by norm_num)
  have h := spectrum.smul_mem_smul_iff (r := c) (a := 1 + a) (s := 1 + z)
  change (2 : ℂ)⁻¹ * (1 + z) ∈ spectrum ℂ (spectralMidpoint a) ↔
    1 + z ∈ spectrum ℂ (1 + a) at h
  rw [h, add_comm (1 : ℂ) z]
  simpa using (spectrum.add_mem_add_iff (a := a) (r := z) (s := (1 : ℂ)))

theorem spectralRadius_spectralMidpoint_le_one {a : A} (ha : spectralRadius ℂ a ≤ 1) :
    spectralRadius ℂ (spectralMidpoint a) ≤ 1 := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun w hw => ?_
  let z : ℂ := 2 * w - 1
  have hm : (2 : ℂ)⁻¹ * (1 + z) = w := by dsimp [z]; ring
  have hz := (mem_spectrum_spectralMidpoint_iff a z).mp (hm ▸ hw)
  have hsum : ‖1 + z‖ ≤ 2 := by
    have h := norm_add_le (1 : ℂ) z
    rw [norm_one] at h
    linarith [norm_le_one_of_mem_spectrum ha hz]
  have hnorm : ‖w‖ ≤ 1 := by
    rw [← hm, norm_mul, norm_inv]
    norm_num
    linarith
  exact_mod_cast (show ‖w‖₊ ≤ 1 from hnorm)

private theorem eq_one_of_norm_midpoint {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hm : ‖(2 : ℂ)⁻¹ * (1 + z)‖ = 1) : z = 1 := by
  rw [norm_mul, norm_inv] at hm
  norm_num at hm
  have hsum : ‖1 + z‖ = 2 := by linarith
  have hs := Complex.sq_norm (1 + z)
  rw [hsum] at hs
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, zero_add] at hs
  have hsq := Complex.sq_norm z
  rw [Complex.normSq_apply] at hsq
  have hr : z.re ≤ 1 := (Complex.re_le_norm z).trans hz
  have hre : z.re = 1 := by nlinarith [sq_nonneg ‖z‖, norm_nonneg z]
  have him : z.im = 0 := by nlinarith [sq_nonneg z.im, norm_nonneg z]
  exact Complex.ext (by simpa using hre) (by simpa using him)

/-- The midpoint has spectral radius one exactly when the original spectrum
contains 1. This reduction applies to noncommutative algebras. -/
theorem spectralRadius_spectralMidpoint_eq_one_iff [CompleteSpace A] {a : A}
    (ha : spectralRadius ℂ a ≤ 1) :
    spectralRadius ℂ (spectralMidpoint a) = 1 ↔ (1 : ℂ) ∈ spectrum ℂ a := by
  constructor
  · intro h
    have hne : (spectrum ℂ (spectralMidpoint a)).Nonempty := by
      by_contra! h₀
      simp [spectralRadius_eq_of_unital, h₀] at h
    obtain ⟨w, hw, hnorm⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty hne
    have hnn : ‖w‖₊ = 1 := by exact_mod_cast hnorm.trans h
    have hw1 : ‖w‖ = 1 := congrArg NNReal.toReal hnn
    let z : ℂ := 2 * w - 1
    have hm : (2 : ℂ)⁻¹ * (1 + z) = w := by dsimp [z]; ring
    have hz := (mem_spectrum_spectralMidpoint_iff a z).mp (hm ▸ hw)
    have h1 := eq_one_of_norm_midpoint (norm_le_one_of_mem_spectrum ha hz) (hm ▸ hw1)
    exact h1 ▸ hz
  · intro h
    have hmid := (mem_spectrum_spectralMidpoint_iff a 1).mpr h
    norm_num at hmid
    refine le_antisymm (spectralRadius_spectralMidpoint_le_one ha) ?_
    rw [spectralRadius_eq_of_unital]
    apply le_iSup₂_of_le (1 : ℂ) hmid
    simp

/-- Norm continuity extends spectral membership from a set to its closure. -/
theorem mem_spectrum_on_closure [CompleteSpace A] {X : Type*} [TopologicalSpace X]
    {H : X → A} {S : Set X} {mu : ℂ} (hH : ContinuousOn H (closure S))
    (hs : ∀ x ∈ S, mu ∈ spectrum ℂ (H x)) :
    ∀ x ∈ closure S, mu ∈ spectrum ℂ (H x) := by
  have hclosed : IsClosed {a : A | mu ∈ spectrum ℂ a} := by
    have hcont : Continuous (fun a : A => algebraMap ℂ A mu - a) :=
      continuous_const.sub continuous_id
    exact (Units.isOpen.preimage hcont).isClosed_compl
  have hmap : MapsTo H S {a : A | mu ∈ spectrum ℂ a} := fun x hx => hs x hx
  have hmap' := hmap.closure_of_continuousOn hH
  rw [hclosed.closure_eq] at hmap'
  exact fun x hx => hmap' hx

/-- Every fixed positive power gives a continuous upper bound on the spectral
radius; Gelfand's formula makes these bounds arbitrarily sharp at each point. -/
theorem upperSemicontinuous_spectralRadius [CompleteSpace A] :
    UpperSemicontinuous (spectralRadius ℂ : A → ℝ≥0∞) := by
  intro a r hr
  have hlim := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius a
  obtain ⟨n, hn, happrox⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (hlim.eventually (gt_mem_nhds hr))).exists
  let bound (b : A) : ℝ≥0∞ := (‖b ^ n‖₊ : ℝ≥0∞) ^ (1 / (n : ℝ))
  have hc : Continuous bound :=
    ENNReal.continuous_rpow_const.comp
      (ENNReal.continuous_coe.comp (continuous_nnnorm.comp (continuous_id.pow n)))
  have hevent : ∀ᶠ b in 𝓝 a, bound b < r := hc.continuousAt.eventually (gt_mem_nhds happrox)
  filter_upwards [hevent] with b hb
  apply lt_of_le_of_lt _ hb
  calc
    spectralRadius ℂ b = (spectralRadius ℂ b ^ n) ^ (1 / (n : ℝ)) := by
      rw [one_div, ENNReal.pow_rpow_inv_natCast hn.ne']
    _ ≤ bound b := ENNReal.rpow_le_rpow
      ((spectrum.spectralRadius_pow_le b n hn.ne').trans (spectralRadius_le_nnnorm (b ^ n)))
      (by positivity)

end Algebra

/-- The maximum principle for every commutative complex Banach algebra.
A character which attains the peripheral value at one point gives a
scalar holomorphic function bounded by one throughout the domain. -/
theorem spectralMaximumPrinciple_commutative {A : Type*}
    [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {Ω : Set ℂ} (hopen : IsOpen Ω) (hconn : IsPreconnected Ω)
    {H : ℂ → A} (hH : DifferentiableOn ℂ H Ω)
    (hr : ∀ w ∈ Ω, spectralRadius ℂ (H w) ≤ 1)
    {w₀ : ℂ} (hw₀ : w₀ ∈ Ω) (h₀ : (1 : ℂ) ∈ spectrum ℂ (H w₀)) :
    ∀ w ∈ Ω, (1 : ℂ) ∈ spectrum ℂ (H w) := by
  obtain ⟨φ, hφ⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp h₀
  let f : ℂ → ℂ := fun z => φ (H z)
  have hdiff : DifferentiableOn ℂ f Ω :=
    (φ.val : A →L[ℂ] ℂ).differentiable.comp_differentiableOn hH
  have hmax : IsMaxOn (norm ∘ f) Ω w₀ := by
    refine isMaxOn_iff.mpr fun w hw => ?_
    change ‖φ (H w)‖ ≤ ‖φ (H w₀)‖
    rw [hφ, norm_one]
    exact norm_le_one_of_mem_spectrum (hr w hw) (AlgHom.apply_mem_spectrum φ (H w))
  have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hconn hopen hdiff hw₀ hmax
  intro w hw
  exact WeakDual.CharacterSpace.mem_spectrum_iff_exists.mpr ⟨φ, (heq hw).trans hφ⟩

end CyclicityPalo
