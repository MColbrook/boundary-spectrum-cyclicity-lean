module

public import PartSpectrum
public import DecayPowers

@[expose] public section

/-! The invariant decomposition supplied by a commuting projection. -/

namespace CyclicityPalo

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  {j : F →ₗᵢ[ℝ] E} {T : ℝ → E →L[ℂ] E} {A : Submodule ℂ (E × E)}
  {R P : E →L[ℂ] E}

/-- Split into the kernel and the fixed space of a commuting projection. The
semigroup decays exponentially on the kernel, and the part of the generator
on the fixed space has spectrum exactly the singleton zero. -/
theorem split_of_projection (hT : IsPositiveC0Semigroup j T) (hA : IsGeneratorGraph T A)
    (hR : IsResolvent A 1 R) (hp : P * P = P) (hP : P ≠ 0) (hpr : Commute P R)
    (hpt : ∀ t, 0 ≤ t → Commute P (T t))
    (hspec : ∀ z ∈ spectrum ℂ ((R - 1) * P), z = 0)
    (hdec : ∀ z ∈ spectrum ℂ (T 1 * (1 - P)), ‖z‖ < 1) :
    ∃ E₁ E₂ : Submodule ℂ E, IsClosed (E₁ : Set E) ∧ IsClosed (E₂ : Set E) ∧
      IsCompl E₁ E₂ ∧
      (∀ t : ℝ, 0 ≤ t → Set.MapsTo (T t) E₁ E₁ ∧ Set.MapsTo (T t) E₂ E₂) ∧
      (∃ M ε : ℝ, 1 ≤ M ∧ 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → ∀ x ∈ E₁,
        ‖T t x‖ ≤ M * Real.exp (-ε * t) * ‖x‖) ∧
      ∃ (U : ℝ → E₂ →L[ℂ] E₂) (A₂ : Submodule ℂ (E₂ × E₂)),
        (∀ t : ℝ, 0 ≤ t → ∀ x : E₂, (U t x : E) = T t x) ∧
        IsGeneratorGraph U A₂ ∧ relationSpectrum A₂ = {0} := by
  let E₂ := (1 - P).ker
  refine ⟨P.ker, E₂, P.isClosed_ker, (1 - P).isClosed_ker, ?_, ?_,
    hT.decay_on_kernel hdec (hpt 1 zero_le_one).symm, ?_⟩
  · refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (top_unique ?_)⟩
    · intro x hx hy
      change x - P x = 0 at hy
      exact (sub_eq_zero.mp hy).trans hx
    · intro x _
      have hid : P (P x) = P x := congrArg (fun L : E →L[ℂ] E => L x) hp
      refine Submodule.mem_sup.mpr ⟨x - P x, ?_, P x, ?_, sub_add_cancel _ _⟩
      · change P (x - P x) = 0
        rw [map_sub, hid, sub_self]
      · change P x - P (P x) = 0
        rw [hid, sub_self]
  · intro t ht
    refine ⟨?_, fun _ hx => mapsTo_ker_one_sub_of_commute (hpt t ht) _ hx⟩
    intro x hx
    change P x = 0 at hx
    change P (T t x) = 0
    have hc : P (T t x) = T t (P x) :=
      congrArg (fun L : E →L[ℂ] E => L x) (hpt t ht).eq
    rw [hc, hx, map_zero]
  · let U : ℝ → E₂ →L[ℂ] E₂ := fun t =>
      (T (max t 0)).restrict (mapsTo_ker_one_sub_of_commute (hpt _ (le_max_right _ _)))
    have hU : ∀ t : ℝ, 0 ≤ t → ∀ x : E₂, (U t x : E) = T t x := by
      intro t ht x
      change T (max t 0) x = T t x
      rw [max_eq_left ht]
    exact ⟨U, partGraph A E₂, hU, hA.partGraph hU,
      relationSpectrum_partGraph_eq_zero hR hp hpr hP hspec⟩

end CyclicityPalo
