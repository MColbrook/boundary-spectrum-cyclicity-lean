module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Analytic and order-theoretic steps from Sections 2 and 3. -/

open Filter Topology

namespace CyclicityPalo

/-- In a unital Banach algebra, spectral membership at a fixed scalar survives norm limits.
This is the last inference of Section 3.2 and the boundary step in (3.1). -/
theorem spectral_mem_of_tendsto {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] {ι : Type*} {l : Filter ι} [l.NeBot]
    {a : ι → B} {b : B} (μ : ℂ) (ha : Tendsto a l (𝓝 b))
    (hm : ∀ᶠ i in l, μ ∈ spectrum ℂ (a i)) : μ ∈ spectrum ℂ b := by
  have ho : IsOpen {v : B | IsUnit (algebraMap ℂ B μ - v)} :=
    Units.isOpen.preimage (continuous_const.sub continuous_id)
  exact ho.isClosed_compl.mem_of_tendsto ha hm

/-- The unit disc meets the circle of radius two about -1 only at 1.
This is the scalar equality case in the proof of the spectral maximum principle. -/
theorem midpoint_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    ‖(1 + ζ) / 2‖ = 1 ↔ ζ = 1 := by
  constructor
  · intro hm
    rw [norm_div, Complex.norm_two] at hm
    have h₂ : ‖1 + ζ‖ = 2 := by linarith
    have hs := Complex.sq_norm ζ
    have ht := Complex.sq_norm (1 + ζ)
    rw [h₂] at ht
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, zero_add] at hs ht
    apply Complex.ext
    · simp only [Complex.one_re]
      nlinarith [sq_nonneg ζ.im, sq_nonneg (ζ.re - 1), norm_nonneg ζ,
        mul_self_le_mul_self (norm_nonneg ζ) hζ]
    · simp only [Complex.one_im]
      have hre : ζ.re = 1 := by
        nlinarith [sq_nonneg ζ.im, sq_nonneg (ζ.re - 1), norm_nonneg ζ,
          mul_self_le_mul_self (norm_nonneg ζ) hζ]
      rw [hre] at hs
      nlinarith [sq_nonneg ζ.im, mul_self_le_mul_self (norm_nonneg ζ) hζ]
  · rintro rfl
    norm_num

/-- Iterating the positive linear map on Fourier coefficients gives the telescoping
bound preceding (2.15). Only the ordered additive structure is needed here. -/
theorem iterate_defect_le {V : Type*} [AddCommGroup V] [PartialOrder V]
    [IsOrderedAddMonoid V] (P : V →+ V)
    (hmono : Monotone P) (hcontr : ∀ v, 0 ≤ v → P v ≤ v)
    (v : V) (hv : 0 ≤ v) (n : ℕ) :
    v - (P^[n]) v ≤ n • (v - P v) := by
  have hd : 0 ≤ v - P v := sub_nonneg.mpr (hcontr v hv)
  have hiter (m : ℕ) : (P^[m]) (v - P v) ≤ v - P v := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact (hmono ih).trans (hcontr _ hd)
  induction n with
  | zero => simp
  | succ n ih =>
    have hmap (m : ℕ) (x y : V) : (P^[m]) (x - y) = (P^[m]) x - (P^[m]) y := by
      induction m with
      | zero => rfl
      | succ m hm => simp only [Function.iterate_succ_apply', hm, map_sub]
    have step := hiter n
    rw [hmap] at step
    rw [Function.iterate_succ_apply, succ_nsmul]
    exact (by simpa only [sub_add_sub_cancel] using add_le_add ih step)

end CyclicityPalo
