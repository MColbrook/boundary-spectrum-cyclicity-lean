module

public import OrderBidualExtension
public import ComplexPairDuality

/-! # The ordered lift preserves the complex operator norm -/

@[expose] public section

namespace CyclicityPalo

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [BanachLattice F]
variable (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j)

/-- The original space embeds isometrically and intertwines every lifted operator. -/
theorem norm_le_orderBidualAction (T : E →L[ℂ] E) :
    ‖T‖ ≤ ‖orderBidualAction j hL T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have h := (orderBidualAction j hL T).le_opNorm (complexRealBidualEmbedding j hL x)
  rwa [orderBidualAction_inclusion, (complexRealBidualEmbedding j hL).norm_map,
    (complexRealBidualEmbedding j hL).norm_map] at h

section ConstantSequences

open Filter Topology

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
/-- The constant sequence embeds the original Banach space isometrically in the quotient. -/
theorem norm_const_sequence_class (x : E) :
    ‖(nullBoundedSequences E).mkQ (BoundedContinuousFunction.const ℕ x)‖ = ‖x‖ := by
  let f := BoundedContinuousFunction.const ℕ x
  apply le_antisymm
  · exact (Submodule.Quotient.norm_mk_le (nullBoundedSequences E) f).trans
      (BoundedContinuousFunction.norm_const_le x)
  · by_contra! hsmall
    obtain ⟨g, hg, hgsmall⟩ := Submodule.Quotient.norm_mk_lt ((nullBoundedSequences E).mkQ f)
      (sub_pos.mpr hsmall)
    have hdiff : Tendsto (fun n => g n - x) atTop (𝓝 0) :=
      (Submodule.Quotient.eq (nullBoundedSequences E)).mp hg
    have hlim : Tendsto (fun n => g n) atTop (𝓝 x) := by simpa using hdiff.add_const x
    have hgx := le_of_tendsto hlim.norm (Filter.Eventually.of_forall g.norm_coe_le_norm)
    dsimp [f] at hgsmall
    linarith

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem norm_sequenceQuotientAction (T : E →L[ℂ] E) : ‖sequenceQuotientAction T‖ = ‖T‖ := by
  apply (sequenceQuotientAction_norm_le T).antisymm
  apply T.opNorm_le_bound (norm_nonneg (sequenceQuotientAction T))
  intro x
  let f := BoundedContinuousFunction.const ℕ x
  have h := (sequenceQuotientAction T).le_opNorm ((nullBoundedSequences E).mkQ f)
  change ‖(nullBoundedSequences E).mkQ (BoundedContinuousFunction.const ℕ (T x))‖ ≤
    ‖sequenceQuotientAction T‖ * ‖(nullBoundedSequences E).mkQ (BoundedContinuousFunction.const ℕ x)‖ at h
  simpa only [norm_const_sequence_class] using h

end ConstantSequences

section FullNorm

local instance : IsUniformlyCompleteVectorLattice F := isUniformlyCompleteVectorLattice_of_banachLattice _
local instance : IsUniformlyCompleteVectorLattice (StrongDual ℝ F) := isUniformlyCompleteVectorLattice_of_banachLattice _
local instance : IsUniformlyCompleteVectorLattice (OrderedBidual F) := isUniformlyCompleteVectorLattice_of_banachLattice _

private theorem base_pair_bound (T : E →L[ℂ] E) (u v : F) :
    ‖VectorLattice.complexModulus
      (operatorRe j hL T u - operatorIm j hL T v)
      (operatorIm j hL T u + operatorRe j hL T v)‖ ≤ ‖T‖ * ‖VectorLattice.complexModulus u v‖ := by
  have hn (a b : F) : ‖j a + Complex.I • j b‖ = ‖VectorLattice.complexModulus a b‖ := by
    obtain ⟨m, hm, he⟩ := hL.modulus_norm a b
    exact he.trans (congrArg norm (hm.unique (VectorLattice.complexModulus_isLUB a b)))
  have h := T.le_opNorm (j u + Complex.I • j v)
  rwa [operatorBlocks_apply, hn, hn] at h

/-- Transpose the two-by-two real block matrix through the finite-family dual norm. -/
private theorem adjoint_pair_bound (T : E →L[ℂ] E) (f g : StrongDual ℝ F) :
    ‖VectorLattice.complexModulus (f.comp (operatorRe j hL T) + g.comp (operatorIm j hL T))
      (g.comp (operatorRe j hL T) - f.comp (operatorIm j hL T))‖ ≤
      ‖T‖ * ‖VectorLattice.complexModulus f g‖ := by
  apply dual_pair_norm_le _ _ (by positivity)
  intro u v
  let P := operatorRe j hL T
  let Q := operatorIm j hL T
  have hpair := real_pairing_le_product (P u - Q v) (Q u + P v) f g
  calc
    _ = f (P u - Q v) + g (Q u + P v) := by
      change (f (P u) + g (Q u)) + (g (P v) - f (Q v)) = _
      rw [map_sub, map_add]
      abel
    _ ≤ _ := hpair
    _ ≤ (‖T‖ * ‖VectorLattice.complexModulus u v‖) * ‖VectorLattice.complexModulus f g‖ :=
      mul_le_mul_of_nonneg_right (base_pair_bound j hL T u v) (norm_nonneg _)
    _ = _ := by ring

/-- The coordinatewise real second adjoints preserve the complex operator norm.
The first application of two-component lattice duality bounds the adjoint
blocks; the second bounds their transposes on the bidual. -/
theorem norm_orderBidualAction (T : E →L[ℂ] E) : ‖orderBidualAction j hL T‖ = ‖T‖ := by
  apply le_antisymm _ (norm_le_orderBidualAction j hL T)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  let P := operatorRe j hL T
  let Q := operatorIm j hL T
  let H : StrongDual ℝ (StrongDual ℝ F) := z.re
  let K : StrongDual ℝ (StrongDual ℝ F) := z.im
  change ‖VectorLattice.complexModulus (orderedBidualAction P H - orderedBidualAction Q K)
      (orderedBidualAction Q H + orderedBidualAction P K)‖ ≤ ‖T‖ * ‖VectorLattice.complexModulus H K‖
  apply dual_pair_norm_le (X:=StrongDual ℝ F) _ _ (by positivity)
  intro f g
  let p := f.comp P + g.comp Q
  let q := g.comp P - f.comp Q
  calc
    _ = H p + K q := by
      change (H (f.comp P) - K (f.comp Q)) + (H (g.comp Q) + K (g.comp P)) =
        H (f.comp P + g.comp Q) + K (g.comp P - f.comp Q)
      rw [map_add, map_sub]
      abel
    _ ≤ ‖VectorLattice.complexModulus p q‖ * ‖VectorLattice.complexModulus H K‖ :=
      real_pairing_le_product p q H K
    _ ≤ (‖T‖ * ‖VectorLattice.complexModulus f g‖) * ‖VectorLattice.complexModulus H K‖ :=
      mul_le_mul_of_nonneg_right (adjoint_pair_bound j hL T f g)
        (norm_nonneg (VectorLattice.complexModulus H K))
    _ = _ := by ring

/-- The ordered enlargement used in the proof is an isometric unital algebra action. -/
theorem norm_orderedSequenceExtension (T : E →L[ℂ] E) : ‖orderedSequenceExtension j hL T‖ = ‖T‖ := by
  change ‖orderBidualAction (sequenceRealEmbedding j) (sequenceRealEmbedding_isLatticeComplexification j hL)
    (sequenceQuotientAction T)‖ = ‖T‖
  exact (norm_orderBidualAction (E:=SequenceQuotient E) (F:=RealSequenceQuotient F)
    (sequenceRealEmbedding j) (sequenceRealEmbedding_isLatticeComplexification j hL)
    (sequenceQuotientAction T)).trans (norm_sequenceQuotientAction T)

end FullNorm

end
end CyclicityPalo
