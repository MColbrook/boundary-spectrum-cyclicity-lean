module

public import PhaseIdeal
public import PhasePrincipal
public import BanLatPort.Substructures.Band.BandProjection.PPP

/-! # The phase in a Dedekind complete real lattice

The band projection splits the complex modulus across the initial direct
sum. The real-coordinate dominated extensions then inherit the pointwise
identities of the represented phase on the whole lattice.
-/

@[expose] public section

namespace CyclicityPalo

open VectorLattice

variable {F : Type*} [AddCommGroup F] [ConditionallyCompleteLattice F]
  [IsOrderedAddMonoid F] [VectorLattice F] [IsUniformlyCompleteVectorLattice F]

/-- The complex modulus splits into the contributions of a projection band
and its disjoint complement. -/
theorem complexModulus_add_of_projectionBand (P : ProjectionBand F) {a b c d : F}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ disjointComplement (P : Set F))
    (hd : d ∈ disjointComplement (P : Set F)) :
    complexModulus (a + c) (b + d) = complexModulus a b + complexModulus c d := by
  let T := VecLatHom.ofIsVecLatHom P.bandProjection P.bandProjection_isVecLatHom
  let S := VecLatHom.ofIsVecLatHom (Pᶜ : ProjectionBand F).bandProjection
    (Pᶜ : ProjectionBand F).bandProjection_isVecLatHom
  have hs (x : F) : S x = x - T x := by
    change (Pᶜ : ProjectionBand F).bandProjection x = x - P.bandProjection x
    rw [ProjectionBand.bandProjection_compl]
    rfl
  have htac : T (a + c) = a := by
    change P.bandProjection (a + c) = a
    rw [map_add, P.bandProjection_eq_of_mem ha, P.bandProjection_eq_zero_of_mem_dc hc, add_zero]
  have htbd : T (b + d) = b := by
    change P.bandProjection (b + d) = b
    rw [map_add, P.bandProjection_eq_of_mem hb, P.bandProjection_eq_zero_of_mem_dc hd, add_zero]
  have hsac : S (a + c) = c := by rw [hs, htac, add_sub_cancel_left]
  have hsbd : S (b + d) = d := by rw [hs, htbd, add_sub_cancel_left]
  let m := complexModulus (a + c) (b + d)
  calc
    m = T m + S m := by rw [hs]; abel
    _ = _ := by
      dsimp only [m]
      rw [T.map_complexModulus, S.map_complexModulus, htac, htbd, hsac, hsbd]

/-- Disjoint splitting for the two summands in the initial phase domain. -/
theorem complexModulus_phaseDomain_sum (u : F)
    (i k : ↥(OrderIdeal.principal u).toSubmodule) (j l : ↥(phaseComplement u)) :
    complexModulus ((i : F) + j) ((k : F) + l) =
      complexModulus (i : F) (k : F) + complexModulus (j : F) (l : F) := by
  obtain ⟨P, hP⟩ := HasProjectionProperty.exists_projectionBand
    (Band.disjointComplement ({u} : Set F))
  have hJ (q : ↥(phaseComplement u)) : (q : F) ∈ P := by
    change (q : F) ∈ (P : Set F)
    rw [hP]
    exact q.property
  have hI (p : ↥(OrderIdeal.principal u).toSubmodule) :
      (p : F) ∈ disjointComplement (P : Set F) := by
    intro a ha
    have h' : a ∈ phaseComplement u := by
      change a ∈ (Band.disjointComplement ({u} : Set F) : Set F)
      rw [← hP]
      exact ha
    exact isVLDisjoint_comm.mp (disjoint_of_mem_principal_complement p.property h')
  simpa only [add_comm (j : F) (i : F), add_comm (l : F) (k : F),
    add_comm (complexModulus (j : F) (l : F))] using
    complexModulus_add_of_projectionBand P (hJ j) (hJ l) (hI i) (hI k)

/-- In a Dedekind complete uniformly complete real lattice, each nonzero
complex modulus carries a phase on the entire lattice. -/
theorem exists_global_phase_coordinates (x y u : F) (hu : 0 < u)
    (hm : complexModulus x y = u) : Nonempty (PhaseCoordinates x y u) := by
  let : IsVLArchimedean F := IsVLArchimedean_of_sigmaConditionallyCompleteLattice
  let C := principalPhaseOfModulus x y u hu hm
  let D := phaseDomain u
  have hd : ∀ ⦃v : F⦄, 0 < v → ∃ w ∈ D, 0 < w ∧ w ≤ v :=
    fun {_} hv => phaseDomain_orderDense hu.le hv
  obtain ⟨A, hAe, hA⟩ := exists_abs_dominated_extension D
    (phaseCoordinateOnDomain u C.re 1) (phaseCoordinateOnDomain_abs_le u C.re C.re_abs (by norm_num))
  obtain ⟨B, hBe, hB⟩ := exists_abs_dominated_extension D
    (phaseCoordinateOnDomain u C.im 0) (phaseCoordinateOnDomain_abs_le u C.im C.im_abs (by norm_num))
  have onA (i : ↥(OrderIdeal.principal u).toSubmodule) (j : ↥(phaseComplement u)) :
      A ((i : F) + j) = (C.re i : F) + j := by
    exact (hAe (phaseDomainEquiv u (i, j))).trans
      ((phaseCoordinateOnDomain_add u C.re 1 i j).trans (by rw [one_smul]))
  have onB (i : ↥(OrderIdeal.principal u).toSubmodule) (j : ↥(phaseComplement u)) :
      B ((i : F) + j) = (C.im i : F) := by
    exact (hBe (phaseDomainEquiv u (i, j))).trans
      ((phaseCoordinateOnDomain_add u C.im 0 i j).trans (by rw [zero_smul, add_zero]))
  have onAI (i : ↥(OrderIdeal.principal u).toSubmodule) : A (i : F) = C.re i := by
    simpa using onA i 0
  have onBI (i : ↥(OrderIdeal.principal u).toSubmodule) : B (i : F) = C.im i := by
    simpa using onB i 0
  have decomp (p : F) (hp : p ∈ D) :
      ∃ (i : ↥(OrderIdeal.principal u).toSubmodule) (j : ↥(phaseComplement u)), (i : F) + j = p := by
    obtain ⟨⟨i, j⟩, h⟩ := (phaseDomainEquiv u).surjective ⟨p, hp⟩
    exact ⟨i, j, congrArg Subtype.val h⟩
  have hC (p : F) (hp : p ∈ D) : A (B p) = B (A p) := by
    obtain ⟨i, j, rfl⟩ := decomp p hp
    rw [onB, onAI, onA, onB]
    exact congrArg Subtype.val (C.commute i)
  have hS (p : F) (hp : p ∈ D) : A (A p) + B (B p) = p := by
    obtain ⟨i, j, rfl⟩ := decomp p hp
    rw [onA, onA, onB, onBI]
    have h : (C.re (C.re i) : F) + C.im (C.im i) = i := congrArg Subtype.val (C.sum_sq i)
    rw [add_right_comm, h]
  obtain ⟨commute, squares⟩ := phase_inverse_identities_of_orderDense D hd A B hA hB hC hS
  have hM (p : F) (hp : p ∈ D) (q : F) (hq : q ∈ D) :
      complexModulus (A p - B q) (B p + A q) = complexModulus p q := by
    obtain ⟨i, j, rfl⟩ := decomp p hp
    obtain ⟨k, l, rfl⟩ := decomp q hq
    rw [onA, onB, onB, onA]
    have hr : (C.re i : F) + j - C.im k = ((C.re i - C.im k : _) : F) + j := by
      change (C.re i : F) + j - C.im k = (C.re i : F) - C.im k + j
      abel
    rw [hr, ← add_assoc]
    change complexModulus (((C.re i - C.im k : ↥(OrderIdeal.principal u).toSubmodule) : F) + j)
      (((C.im i + C.re k : ↥(OrderIdeal.principal u).toSubmodule) : F) + l) = _
    rw [complexModulus_phaseDomain_sum u (C.re i - C.im k) (C.im i + C.re k) j l,
      complexModulus_phaseDomain_sum u i k j l]
    exact congrArg (· + complexModulus (j : F) (l : F)) (C.preserve i k)
  refine ⟨⟨A, B, hA, hB, ?_, ?_, commute, squares,
    modulus_preserved_of_orderDense D hd A B hA hB complexModulus
      (fun p q a b => (abs_complexModulus_sub_complexModulus_le p q a b).trans
        (complexModulus_le_abs_add_abs _ _)) hM⟩⟩
  · exact (onAI ⟨u, OrderIdeal.self_mem_principal u⟩).trans C.re_unit
  · exact (onBI ⟨u, OrderIdeal.self_mem_principal u⟩).trans C.im_unit

end CyclicityPalo
