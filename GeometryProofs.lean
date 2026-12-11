module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Geometry of subsets of the real line closed under multiplication by integers. -/

namespace CyclicityGeometry

theorem isClosed_boundaryOrdinates (σ : Set ℂ) (s : ℝ) (hσ : IsClosed σ) :
    IsClosed {β : ℝ | (s : ℂ) + (β : ℂ) * Complex.I ∈ σ} :=
  hσ.preimage (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))

theorem zero_mem (Γ : Set ℝ) (hne : Γ.Nonempty)
    (hmul : ∀ x ∈ Γ, ∀ k : ℤ, (k : ℝ) * x ∈ Γ) : 0 ∈ Γ := by
  obtain ⟨x, hx⟩ := hne
  simpa using hmul x hx 0

theorem bounded_iff_eq_singleton (Γ : Set ℝ) (hne : Γ.Nonempty)
    (hmul : ∀ x ∈ Γ, ∀ k : ℤ, (k : ℝ) * x ∈ Γ) :
    Bornology.IsBounded Γ ↔ Γ = {0} := by
  constructor
  · intro hbounded
    obtain ⟨b, hb⟩ := hbounded.bddAbove
    have nonpos (x : ℝ) (hx : x ∈ Γ) : x ≤ 0 := by
      by_contra! hpos
      obtain ⟨n, hn⟩ := exists_nat_gt (b / x)
      have hnx : (n : ℝ) * x ∈ Γ := by simpa using hmul x hx (n : ℤ)
      exact (not_lt_of_ge (hb hnx)) ((div_lt_iff₀ hpos).mp hn)
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.singleton_subset_iff.mpr (zero_mem Γ hne hmul))
    have hneg : -x ∈ Γ := by simpa using hmul x hx (-1)
    have hx₀ := nonpos x hx
    have hneg₀ := nonpos (-x) hneg
    exact Set.mem_singleton_iff.mpr (by linarith)
  · rintro rfl
    exact Bornology.isBounded_singleton

theorem eq_univ_of_zero_accPt (Γ : Set ℝ) (hclosed : IsClosed Γ)
    (hmul : ∀ x ∈ Γ, ∀ k : ℤ, (k : ℝ) * x ∈ Γ)
    (hacc : AccPt (0 : ℝ) (Filter.principal Γ)) : Γ = Set.univ := by
  have hpunctured : (0 : ℝ) ∈ closure (Γ \ {0}) :=
    (accPt_principal_iff_clusterPt.mp hacc).mem_closure
  refine Set.eq_univ_of_forall (fun x ↦ ?_)
  rw [← hclosed.closure_eq, Real.mem_closure_iff]
  intro ε hε
  obtain ⟨β, hβ, hsmall⟩ := Real.mem_closure_iff.mp hpunctured ε hε
  have hβ₀ : β ≠ 0 := hβ.2
  have hβsmall : |β| < ε := by simpa using hsmall
  let k := round (x / β)
  refine ⟨(k : ℝ) * β, hmul β hβ.1 k, ?_⟩
  have hround : |x / β - (k : ℝ)| ≤ 1 / 2 := abs_sub_round (x / β)
  calc
    |(k : ℝ) * β - x| = |(x / β - (k : ℝ)) * β| := by
      rw [sub_mul, div_mul_cancel₀ _ hβ₀, abs_sub_comm]
    _ = |x / β - (k : ℝ)| * |β| := abs_mul _ _
    _ ≤ (1 / 2) * |β| := mul_le_mul_of_nonneg_right hround (abs_nonneg _)
    _ < ε := by linarith [abs_nonneg β]

end CyclicityGeometry
