module

public import RelationProofs

@[expose] public section

/-! Parts of linear relations on invariant subspaces. -/

namespace CyclicityPalo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A : Submodule ℂ (E × E)} {S : Submodule ℂ E} {R P : E →L[ℂ] E}

/-- The part of a relation on a subspace requires both coordinates to lie there. -/
def partGraph (A : Submodule ℂ (E × E)) (S : Submodule ℂ E) : Submodule ℂ (S × S) :=
  A.comap (S.subtype.prodMap S.subtype)

@[simp] theorem mem_partGraph {x y : S} :
    (x, y) ∈ partGraph A S ↔ ((x : E), (y : E)) ∈ A := Iff.rfl

/-- Membership in the generator graph is unchanged by computing the strong right
derivative of an invariant orbit in the subspace norm. -/
theorem IsGeneratorGraph.partGraph [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {T : ℝ → E →L[ℂ] E} {U : ℝ → S →L[ℂ] S} (hA : IsGeneratorGraph T A)
    (hU : ∀ t : ℝ, 0 ≤ t → ∀ x : S, (U t x : E) = T t x) :
    IsGeneratorGraph U (partGraph A S) := by
  intro x y
  have heq : Filter.EventuallyEq (nhdsWithin (0 : ℝ) (Set.Ici 0))
      (fun t => T t x) (fun t => (U t x : E)) :=
    Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t ht => (hU t ht x).symm
  rw [mem_partGraph, hA, heq.hasDerivWithinAt_iff_of_mem Set.self_mem_Ici,
    hasDerivWithinAt_iff_tendsto, hasDerivWithinAt_iff_tendsto]
  rfl

/-- A resolvent leaving a subspace invariant restricts to a resolvent of the part. -/
theorem IsResolvent.partGraph {z : ℂ} (hR : IsResolvent A z R)
    (hS : ∀ x ∈ S, R x ∈ S) :
    IsResolvent (partGraph A S) z (R.restrict hS) := by
  intro x y
  rw [mem_partGraph, hR]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- An operator commuting with a projection preserves its fixed space. -/
theorem mapsTo_ker_one_sub_of_commute (hc : Commute P R) :
    ∀ x ∈ (1 - P).ker, R x ∈ (1 - P).ker := by
  intro x hx
  change x - P x = 0 at hx
  change R x - P (R x) = 0
  have he : P (R x) = R (P x) := congrArg (fun B : E →L[ℂ] E => B x) hc.eq
  rw [he, ← sub_eq_zero.mp hx, sub_self]

/-- Invertibility descends to the fixed space because the inverse also commutes. -/
private theorem isUnit_on_fixed_space (hc : Commute P R) (hu : IsUnit R)
    {B : (1 - P).ker →L[ℂ] (1 - P).ker} (heq : ∀ x, (B x : E) = R x) :
    IsUnit B := by
  obtain ⟨u, rfl⟩ := hu
  let C := (↑(u⁻¹) : E →L[ℂ] E)
  have hc' : Commute P C := hc.units_inv_right
  let D := C.restrict (mapsTo_ker_one_sub_of_commute hc')
  refine ⟨⟨B, D, ?_, ?_⟩, rfl⟩
  · apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change (B (D x) : E) = (x : E)
    rw [heq]
    exact congrArg (fun L : E →L[ℂ] E => L x) u.val_inv
  · apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change C (B x : E) = (x : E)
    rw [heq]
    exact congrArg (fun L : E →L[ℂ] E => L x) u.inv_val

/-- A spectral value of the restricted resolvent, translated by minus one,
belongs to the spectrum of the corresponding operator on the full space. -/
theorem sub_one_mem_spectrum_of_mem_restrict (hpr : Commute P R) {z : ℂ}
    (hz : z ∈ spectrum ℂ (R.restrict (mapsTo_ker_one_sub_of_commute hpr))) :
    z - 1 ∈ spectrum ℂ ((R - 1) * P) := by
  rw [spectrum.mem_iff] at hz ⊢
  intro hu
  apply hz
  have hc : Commute P (algebraMap ℂ (E →L[ℂ] E) (z - 1)) := (Algebra.commutes _ P).symm
  have hd : Commute P ((R - 1) * P) :=
    (hpr.sub_right (Commute.one_right P)).mul_right (Commute.refl P)
  apply isUnit_on_fixed_space (hc.sub_right hd) hu
  intro x
  have hx : (x : E) - P x = 0 := x.property
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  change z • (x : E) - R x = (z - 1) • (x : E) - (R (P x) - P x)
  rw [← sub_eq_zero.mp hx]
  module

/-- The part cut out by a nonzero projection has spectrum exactly the singleton
zero when the projected difference of the resolvent from the identity is
quasinilpotent. -/
theorem relationSpectrum_partGraph_eq_zero [CompleteSpace E]
    (hR : IsResolvent A 1 R) (hp : P * P = P) (hpr : Commute P R) (hP : P ≠ 0)
    (hspec : ∀ z ∈ spectrum ℂ ((R - 1) * P), z = 0) :
    relationSpectrum (partGraph A (1 - P).ker) = {0} := by
  let S := (1 - P).ker
  let B := R.restrict (mapsTo_ker_one_sub_of_commute hpr)
  have hb : IsResolvent (partGraph A S) 1 B :=
    hR.partGraph (mapsTo_ker_one_sub_of_commute hpr)
  have he (z : ℂ) (hz : z ∈ spectrum ℂ B) : z = 1 :=
    sub_eq_zero.mp (hspec _ (sub_one_mem_spectrum_of_mem_restrict hpr hz))
  have : CompleteSpace S := (1 - P).isClosed_ker.isComplete.completeSpace_coe
  have : Nontrivial S := by
    by_contra! h
    apply hP
    apply ContinuousLinearMap.ext
    intro x
    have hmem : P x ∈ S := by
      change P x - (P * P) x = 0
      rw [hp, sub_self]
    exact congrArg Subtype.val (Subsingleton.elim (⟨P x, hmem⟩ : S) 0)
  change relationSpectrum (partGraph A S) = {0}
  ext z
  rw [Set.mem_singleton_iff]
  constructor
  · intro hz
    have hne : 1 - z ≠ 0 := by
      intro h
      exact hz (sub_eq_zero.mp h ▸ (show 1 ∈ relationResolventSet (partGraph A S) from ⟨B, hb⟩))
    have h := he _ ((relation_resolvent_spectral_mapping hb (inv_ne_zero hne)).mpr
      (by simpa using hz))
    simpa using inv_eq_one.mp h
  · rintro rfl
    obtain ⟨p, hp⟩ := spectrum.nonempty B
    rw [he p hp] at hp
    simpa using (relation_resolvent_spectral_mapping hb (μ := 1) one_ne_zero).mp hp

end CyclicityPalo
