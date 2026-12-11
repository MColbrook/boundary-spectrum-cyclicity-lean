module

public import RelationProofs

@[expose] public section

/-! The two-dimensional linear relation of Section 2.1, with nonzero
nilpotent resolvent. The order cone consists of pairs of nonnegative reals. -/

namespace CyclicityPalo

abbrev Plane := ℂ × ℂ

/-- In coordinates this is the relation (Nv,-v) for N(a,b)=(b,0). -/
def nilRelation : Submodule ℂ (Plane × Plane) where
  carrier := {p | p.1.1 = -p.2.2 ∧ p.1.2 = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    change a.1.1 + b.1.1 = -(a.2.2 + b.2.2) ∧ a.1.2 + b.1.2 = 0
    simp [ha, hb, ha', hb', add_comm]
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    change c * a.1.1 = -(c * a.2.2) ∧ c * a.1.2 = 0
    simp [ha, ha']

noncomputable def nilShift : Plane →L[ℂ] Plane :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).prod 0

theorem nilRelation_resolvent (z : ℂ) : IsResolvent nilRelation z nilShift := by
  intro x y
  change (x.1 = -y.2 ∧ x.2 = 0) ↔ (z * x.2 - y.2, (0 : ℂ)) = x
  constructor
  · rintro ⟨hx, hx'⟩
    exact Prod.ext (by simp [hx', hx]) hx'.symm
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ : (0 : ℂ) = x.2 := congrArg Prod.snd h
    exact ⟨by simpa [← h₂] using h₁.symm, h₂.symm⟩

theorem nilRelation_empty : relationSpectrum nilRelation = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  exact fun z hz => hz ⟨nilShift, nilRelation_resolvent z⟩

/-- Positivity of each of the resolvents, in the coordinate cone. -/
theorem nilShift_positive (u v : ℝ) (_hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ nilShift ((u : ℂ), (v : ℂ)) = ((a : ℂ), (b : ℂ)) := by
  exact ⟨v, 0, hv, le_rfl, by simp [nilShift]⟩

end CyclicityPalo
