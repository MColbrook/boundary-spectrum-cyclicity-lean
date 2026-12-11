module

public import OrderLiftProofs
public import BanLatPort.Quotient
public import BanLatPort.Bidual.Basic
public import BanLatPort.ComplexBanachLattice.Modulus.FunctionalCalculus

@[expose] public section

namespace CyclicityPalo

noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction

/-- Package the real Banach lattice hypotheses in the form used by the lattice library. -/
@[reducible] def banachLatticeOfStandard (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Lattice F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F] [CompleteSpace F] :
    BanachLattice F where

variable {F : Type*} [NormedAddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [BanachLattice F]

/-- Real bounded sequences in a Banach lattice carry the pointwise Banach lattice structure. -/
instance boundedSequenceBanachLattice : BanachLattice (ℕ →ᵇ F) where
  smul_le_smul_of_nonneg_left := fun _ hc _ _ h n => smul_le_smul_of_nonneg_left (h n) hc

/-- The real null sequences form a solid ideal of the pointwise Banach lattice. -/
@[reducible] def realNullOrderIdeal (F : Type*) [NormedAddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
    [BanachLattice F] : OrderIdeal (ℕ →ᵇ F) :=
  OrderIdeal.ofSolid (realNullBoundedSequences F) fun x y hx hle => by
    change Tendsto (fun n => y n) atTop (𝓝 0)
    have hlim : Tendsto (fun n => x n) atTop (𝓝 0) := hx
    exact squeeze_zero_norm (fun n => norm_le_norm_of_abs_le_abs (hle n))
      (by simpa only [norm_zero] using hlim.norm)

instance realSequenceQuotientLattice : Lattice (RealSequenceQuotient F) :=
  OrderIdeal.instQuotientLattice (realNullOrderIdeal F)

instance realSequenceQuotientOrderedAdd : IsOrderedAddMonoid (RealSequenceQuotient F) :=
  OrderIdeal.instQuotientIsOrderedAddMonoid (realNullOrderIdeal F)

instance realSequenceQuotientBanachLattice : BanachLattice (RealSequenceQuotient F) :=
  (realNullOrderIdeal F).quotientBanachLattice (realNullBoundedSequences_isClosed F)

theorem realSequenceQuotient_nonneg_iff (x : RealSequenceQuotient F) :
    0 ≤ x ↔ ∃ f : ℕ →ᵇ F, (∀ n, 0 ≤ f n) ∧ (realNullBoundedSequences F).mkQ f = x := by
  constructor
  · exact (realNullOrderIdeal F).lift_pos
  · rintro ⟨f, hf, rfl⟩
    have h : (realNullOrderIdeal F).mkQVecLatHom 0 ≤ (realNullOrderIdeal F).mkQVecLatHom f :=
      (realNullOrderIdeal F).mkQVecLatHom.monotone hf
    change (realNullOrderIdeal F).mkQVecLatHom 0 ≤ (realNullOrderIdeal F).mkQVecLatHom f
    exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- On the complex sequence quotient, the classes with positive representatives are precisely
the embedded positive elements of the real Banach lattice quotient. -/
theorem sequenceQuotientCone_eq_embedded (j : F →ₗᵢ[ℝ] E) :
    sequenceQuotientCone (embeddedPositiveCone j : Set E) =
      (embeddedPositiveCone (sequenceRealEmbedding j) : Set (SequenceQuotient E)) := by
  ext x
  constructor
  · rintro ⟨f, hf, rfl⟩
    choose u hu he using hf
    have hbound (n : ℕ) : ‖u n‖ ≤ ‖f‖ := by
      rw [← j.norm_map, he n]
      exact f.norm_coe_le_norm n
    let g := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete u ‖f‖ hbound
    refine ⟨(realNullBoundedSequences F).mkQ g,
      (realSequenceQuotient_nonneg_iff _).mpr ⟨g, hu, rfl⟩, ?_⟩
    change (nullBoundedSequences E).mkQ (j.toContinuousLinearMap.compLeftContinuousBounded ℕ g) =
      (nullBoundedSequences E).mkQ f
    apply congrArg (nullBoundedSequences E).mkQ
    ext n
    exact he n
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨f, hf, rfl⟩ := (realSequenceQuotient_nonneg_iff v).mp hv
    exact ⟨j.toContinuousLinearMap.compLeftContinuousBounded ℕ f,
      fun n => ⟨f n, hf n, rfl⟩, rfl⟩

theorem sequenceQuotientAction_preservesRealCone {j : F →ₗᵢ[ℝ] E} {T : E →L[ℂ] E}
    (hT : PreservesRealCone j T) : PreservesRealCone (sequenceRealEmbedding j) (sequenceQuotientAction T) := by
  apply mapsTo_embeddedPositiveCone_iff.mp
  rw [← sequenceQuotientCone_eq_embedded j]
  exact sequenceQuotientAction_mapsTo_cone (mapsTo_embeddedPositiveCone_iff.mpr hT)

/-- The vector-lattice evaluation maps on bounded sequences preserve the complex modulus. -/
def sequenceEvaluation (n : ℕ) : VecLatHom (ℕ →ᵇ F) F where
  toFun f := f n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl

/-- The original quotient norm agrees with its lattice modulus norm, and its real part
is the quotient of the real parts by the null sequences. -/
theorem sequenceRealEmbedding_isLatticeComplexification (j : F →ₗᵢ[ℝ] E)
    (hL : IsLatticeComplexification j) : IsLatticeComplexification (sequenceRealEmbedding j) := by
  let : IsUniformlyCompleteVectorLattice F := isUniformlyCompleteVectorLattice_of_banachLattice F
  let : IsUniformlyCompleteVectorLattice (ℕ →ᵇ F) := isUniformlyCompleteVectorLattice_of_banachLattice _
  let : IsUniformlyCompleteVectorLattice (RealSequenceQuotient F) := isUniformlyCompleteVectorLattice_of_banachLattice _
  constructor
  · intro x
    refine ⟨(sequenceRe j hL x, sequenceIm j hL x), sequenceReIm_spec j hL x, ?_⟩
    rintro ⟨u,v⟩ h
    obtain ⟨hr, hi⟩ := sequenceReIm_mk j hL u v
    exact Prod.ext (hr.symm.trans (congrArg (sequenceRe j hL) h.symm))
      (hi.symm.trans (congrArg (sequenceIm j hL) h.symm))
  · intro u v
    refine ⟨VectorLattice.complexModulus u v, VectorLattice.complexModulus_isLUB u v, ?_⟩
    obtain ⟨f, rfl⟩ := (realNullBoundedSequences F).mkQ_surjective u
    obtain ⟨g, rfl⟩ := (realNullBoundedSequences F).mkQ_surjective v
    let m := VectorLattice.complexModulus f g
    let q : VecLatHom (ℕ →ᵇ F) (RealSequenceQuotient F) := (realNullOrderIdeal F).mkQVecLatHom
    have hmap : (realNullBoundedSequences F).mkQ m =
        VectorLattice.complexModulus ((realNullBoundedSequences F).mkQ f) ((realNullBoundedSequences F).mkQ g) :=
      q.map_complexModulus f g
    let H : ℕ →ᵇ E := j.toContinuousLinearMap.compLeftContinuousBounded ℕ f +
      Complex.I • j.toContinuousLinearMap.compLeftContinuousBounded ℕ g
    have hnorm (n : ℕ) : ‖H n‖ = ‖m n‖ := by
      obtain ⟨a, ha, he⟩ := hL.modulus_norm (f n) (g n)
      have hval : m n = VectorLattice.complexModulus (f n) (g n) :=
        (sequenceEvaluation n).map_complexModulus f g
      exact he.trans (congrArg norm ((ha.unique (VectorLattice.complexModulus_isLUB _ _)).trans hval.symm))
    calc
      _ = ‖(nullBoundedSequences E).mkQ H‖ := rfl
      _ = ‖(realNullBoundedSequences F).mkQ m‖ := norm_sequence_class_eq_of_norm_eq
        _ _ (fun _ => Iff.rfl) (fun _ => Iff.rfl) hnorm
      _ = _ := congrArg norm hmap

/-- The real second adjoint, using the canonical Banach lattice instances on the bidual. -/
def realBidualAction : (F →L[ℝ] F) →ₐ[ℝ] (BidualSpace F →L[ℝ] BidualSpace F) :=
  secondAdjointAction

theorem realBidualAction_inclusion (T : F →L[ℝ] F) (x : F) :
    realBidualAction T (BidualSpace.inclusion x) = BidualSpace.inclusion (T x) :=
  secondAdjointAction_inclusion T x

theorem realBidualAction_nonneg {T : F →L[ℝ] F} (hT : ∀ x, 0 ≤ x → 0 ≤ T x)
    {h : BidualSpace F} (hh : 0 ≤ h) : 0 ≤ realBidualAction T h := by
  change StrongDual.toOrderDualSpace 0 ≤ StrongDual.toOrderDualSpace (realBidualAction T h)
  change StrongDual.toOrderDualSpace 0 ≤ StrongDual.toOrderDualSpace h at hh
  intro f hf
  apply hh (dualAction T f)
  change StrongDual.toOrderDualSpace 0 ≤ StrongDual.toOrderDualSpace (dualAction T f)
  change StrongDual.toOrderDualSpace 0 ≤ StrongDual.toOrderDualSpace f at hf
  intro x hx
  exact hf (T x) (hT x hx)

/-- The real bidual, with all scalar and order structures inferred through its Banach lattice. -/
def OrderedBidual (F : Type*) [NormedAddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [BanachLattice F] :=
  BidualSpace F

instance : NormedAddCommGroup (OrderedBidual F) := inferInstanceAs (NormedAddCommGroup (BidualSpace F))
instance : ConditionallyCompleteLattice (OrderedBidual F) :=
  inferInstanceAs (ConditionallyCompleteLattice (BidualSpace F))
instance : IsOrderedAddMonoid (OrderedBidual F) := inferInstanceAs (IsOrderedAddMonoid (BidualSpace F))
instance : BanachLattice (OrderedBidual F) := inferInstanceAs (BanachLattice (BidualSpace F))

def orderedInclusion : F →L[ℝ] OrderedBidual F := BidualSpace.inclusion

def orderedInclusionVecLatHom : VecLatHom F (OrderedBidual F) := BidualSpace.inclusionVecLatHom

theorem orderedInclusion_norm (u : F) : ‖orderedInclusion u‖ = ‖u‖ := BidualSpace.norm_inclusion u

def orderedBidualAction : (F →L[ℝ] F) →ₐ[ℝ] (OrderedBidual F →L[ℝ] OrderedBidual F) :=
  realBidualAction

theorem orderedBidualAction_norm_le (T : F →L[ℝ] F) : ‖orderedBidualAction T‖ ≤ ‖T‖ := by
  change ‖secondAdjointAction (𝕜 := ℝ) (E := F) T‖ ≤ ‖T‖
  exact secondAdjointAction_norm_le T

theorem orderedBidualAction_inclusion (T : F →L[ℝ] F) (x : F) :
    orderedBidualAction T (orderedInclusion x) = orderedInclusion (T x) := realBidualAction_inclusion T x

theorem orderedBidualAction_nonneg {T : F →L[ℝ] F} (hT : ∀ x, 0 ≤ x → 0 ≤ T x)
    {h : OrderedBidual F} (hh : 0 ≤ h) : 0 ≤ orderedBidualAction T h := realBidualAction_nonneg hT hh

end
end CyclicityPalo
