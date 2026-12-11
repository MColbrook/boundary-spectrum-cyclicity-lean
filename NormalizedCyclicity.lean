module

public import AlignmentProofs
public import IntegerLimit
public import AverageCriticality

@[expose] public section

namespace CyclicityPalo

open CyclicityFilter CyclicityFourier

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
  [IsScalarTower ℝ ℂ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y]
  [IsOrderedAddMonoid Y] [IsOrderedModule ℝ Y] [HasSolidNorm Y] [CompleteSpace Y]

/-- The common unit eigenvector and its lattice phase give all the integer
translates of the initial resolvent frequency. -/
theorem integer_spectrum_of_common_eigenvector {j : Y →ₗᵢ[ℝ] X} (hL : IsLatticeComplexification j)
    {U : (X →L[ℂ] X)ˣ} (hU : IsTorsion j hL U) (R : ℂ → X →L[ℂ] X) (hr : HasResolventIdentity R)
    (hpos : ∀ t : ℝ, 0 < t → PreservesRealCone j (R t))
    (hshift : ∀ a : ℝ, 0 < a → spectralRadius ℂ ((a:ℂ) • R (1+(a:ℂ))) < 1)
    (hT : spectralRadius ℂ (R 1) ≤ 1) (β : ℝ) (x : X) (hn : ‖x‖ = 1)
    (hx : ∀ z : ℂ, 0 < z.re → R z x = (z - (β:ℂ)*Complex.I)⁻¹ • x)
    (hphase : (U : X →L[ℂ] X) (j (latticeAbs j hL x)) = x) (k : ℤ) :
    (1 : ℂ) ∈ spectrum ℂ (R (1 + ((k*β : ℝ):ℂ)*Complex.I)) := by
  let u := latticeAbs j hL x
  have hu : 0 ≤ u := latticeAbs_nonneg _ _ _
  have hun : u ≠ 0 := by
    intro h
    have he := norm_latticeAbs j hL x
    change ‖u‖ = ‖x‖ at he
    simp [h,hn] at he
  have : Nontrivial X := ⟨⟨x,0,fun h => by simp [h] at hn⟩⟩
  have h1 : PreservesRealCone j (R 1) := by simpa using hpos 1 zero_lt_one
  have hp (a : ℝ) (ha : 0 < a) : PreservesRealCone j (R (1 + (a:ℂ))) := by
    simpa using hpos (1+a) (by linarith)
  have hplus : R (1 + (β:ℂ)*Complex.I) x = x := by
    simpa using hx (1+(β:ℂ)*Complex.I) (by simp)
  have hinv : conjE j hL x = (↑(U⁻¹) : X →L[ℂ] X) (j u) := by
    rw [← hphase]
    exact (hU.conj_apply _).trans (by rw [conjE_real])
  have hm := conjugate_aligned hL R hr h1 β x (hx 1 (by simp))
  rw [hinv] at hm
  have hc (n : ℕ) := (average_criticality hU R hr β hp hshift hT u hu hun
    (by simpa only [hphase, u] using hplus) hm n).1
  simpa using one_mem_integer_translate hU R hr 1 β zero_lt_one (by simpa using h1)
    (by simpa using hT) (by simpa using hp) (by simpa using hshift) hc k

end CyclicityPalo
