module

public import VesentiniProofs
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.RCLike.Real

@[expose] public section

namespace CyclicityPalo

open Metric Set

/-- Continuation of the spectral point one from an interior parameter to the
entire closed unit disc, as used in the pencil argument of Section 3. -/
theorem one_mem_spectrum_closed_pencil {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (B C : A)
    (hr : ∀ w : ℂ, ‖w‖ < 1 → spectralRadius ℂ (B + w • C) ≤ 1)
    {v : ℂ} (hv : ‖v‖ < 1) (hm : (1 : ℂ) ∈ spectrum ℂ (B + v • C)) :
    ∀ w : ℂ, ‖w‖ ≤ 1 → (1 : ℂ) ∈ spectrum ℂ (B + w • C) := by
  let H : ℂ → A := fun w => B + w • C
  have hH : Differentiable ℂ H := (differentiable_const B).add (differentiable_id.smul_const C)
  have hi : ∀ w ∈ ball (0 : ℂ) 1, (1 : ℂ) ∈ spectrum ℂ (H w) :=
    CyclicityVesentini.spectral_maximum_principle isOpen_ball isPreconnected_ball hH.differentiableOn
      (fun w hw => hr w (by simpa using hw)) (by simpa using hv : v ∈ ball (0 : ℂ) 1) hm
  have hc := mem_spectrum_on_closure hH.continuous.continuousOn hi
  rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)] at hc
  exact fun w hw => hc w (by simpa using hw)

end CyclicityPalo
