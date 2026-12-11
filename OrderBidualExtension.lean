module

public import BlockLiftProofs
public import QuotientLatticeProofs

@[expose] public section

set_option maxHeartbeats 800000

namespace CyclicityPalo

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [BanachLattice F]

variable (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j)

/-- Canonical evaluation of both real coordinates into the complexified real bidual. -/
def complexRealBidualEmbedding : E →ₗᵢ[ℂ] Complexification (OrderedBidual F) where
  toFun x := ⟨orderedInclusion (latticeParts j hL x).1, orderedInclusion (latticeParts j hL x).2⟩
  map_add' x y := by apply Complexification.ext <;> simp
  map_smul' c x := by
    let u := (latticeParts j hL x).1
    let v := (latticeParts j hL x).2
    have h : c • x = j (c.re • u - c.im • v) + Complex.I • j (c.im • u + c.re • v) :=
      (congrArg (c • ·) (latticeParts_spec j hL x)).trans (scalar_times_parts c u v)
    rw [h, latticeParts_mk]
    apply Complexification.ext <;> simp [u, v]
  norm_map' x := by
    let : IsUniformlyCompleteVectorLattice F := isUniformlyCompleteVectorLattice_of_banachLattice F
    let : IsUniformlyCompleteVectorLattice (OrderedBidual F) := isUniformlyCompleteVectorLattice_of_banachLattice (OrderedBidual F)
    let u := (latticeParts j hL x).1
    let v := (latticeParts j hL x).2
    obtain ⟨m, hm, he⟩ := hL.modulus_norm u v
    have h : x = j u + Complex.I • j v := latticeParts_spec j hL x
    change ‖VectorLattice.complexModulus (orderedInclusion u) (orderedInclusion v)‖ = ‖x‖
    calc
      _ = ‖orderedInclusion (VectorLattice.complexModulus u v)‖ := congrArg norm
        ((orderedInclusionVecLatHom (F := F)).map_complexModulus u v).symm
      _ = ‖VectorLattice.complexModulus u v‖ := orderedInclusion_norm _
      _ = ‖m‖ := congrArg norm ((VectorLattice.complexModulus_isLUB u v).unique hm)
      _ = ‖x‖ := he.symm.trans (congrArg norm h.symm)

theorem complexRealBidualEmbedding_mk (u v : F) :
    complexRealBidualEmbedding j hL (j u + Complex.I • j v) =
      (⟨orderedInclusion u, orderedInclusion v⟩ : Complexification (OrderedBidual F)) := by
  change (⟨_,_⟩ : Complexification (OrderedBidual F)) = _
  rw [latticeParts_mk]

/-- Extension of all complex operators by taking real second adjoints of their two blocks. -/
def orderBidualAction : (E →L[ℂ] E) →ₐ[ℂ]
    (Complexification (OrderedBidual F) →L[ℂ] Complexification (OrderedBidual F)) :=
  blockExtension j hL orderedBidualAction

theorem orderBidualAction_inclusion (T : E →L[ℂ] E) (x : E) :
    orderBidualAction j hL T (complexRealBidualEmbedding j hL x) =
      complexRealBidualEmbedding j hL (T x) := by
  obtain ⟨⟨u,v⟩, hx, _⟩ := hL.unique_parts x
  rw [hx, complexRealBidualEmbedding_mk, operatorBlocks_apply j hL T u v, complexRealBidualEmbedding_mk]
  apply Complexification.ext
  · change orderedBidualAction (operatorRe j hL T) (orderedInclusion u) -
        orderedBidualAction (operatorIm j hL T) (orderedInclusion v) = _
    rw [orderedBidualAction_inclusion, orderedBidualAction_inclusion, map_sub]
  · change orderedBidualAction (operatorIm j hL T) (orderedInclusion u) +
        orderedBidualAction (operatorRe j hL T) (orderedInclusion v) = _
    rw [orderedBidualAction_inclusion, orderedBidualAction_inclusion, map_add]

theorem orderBidualAction_positive {T : E →L[ℂ] E} (hT : PreservesRealCone j T) :
    PreservesRealCone (complexRealAxis (X := OrderedBidual F)) (orderBidualAction j hL T) := by
  have hi : operatorIm j hL T = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    obtain ⟨v, hv⟩ := real_image_of_preservesCone hT u
    have h : T (j u) = j v + Complex.I • j (0:F) := by simpa using hv
    change (latticeParts j hL (T (j u))).2 = 0
    rw [h, latticeParts_mk]
  have hr (u : F) (hu : 0 ≤ u) : 0 ≤ operatorRe j hL T u := by
    obtain ⟨v, hv, he⟩ := hT u hu
    have h : T (j u) = j v + Complex.I • j (0:F) := by simpa using he
    change 0 ≤ (latticeParts j hL (T (j u))).1
    rw [h, latticeParts_mk]
    exact hv
  intro u hu
  refine ⟨orderedBidualAction (operatorRe j hL T) u, orderedBidualAction_nonneg hr hu, ?_⟩
  change complexBlock (orderedBidualAction (operatorRe j hL T)) (orderedBidualAction (operatorIm j hL T))
    (⟨u,0⟩ : Complexification (OrderedBidual F)) = ⟨_,0⟩
  rw [hi, map_zero]
  apply Complexification.ext <;> simp

theorem orderBidualAction_norm_le (T : E →L[ℂ] E) : ‖orderBidualAction j hL T‖ ≤ 4 * ‖T‖ :=
  blockExtension_norm_le j hL (orderedBidualAction (F := F)) orderedBidualAction_norm_le T

/-- The whole algebra action on the complexification of the real sequence-quotient bidual. -/
def orderedSequenceExtension : (E →L[ℂ] E) →ₐ[ℂ]
    (Complexification (OrderedBidual (RealSequenceQuotient F)) →L[ℂ]
      Complexification (OrderedBidual (RealSequenceQuotient F))) :=
  (orderBidualAction (E := SequenceQuotient E) (F := RealSequenceQuotient F)
    (sequenceRealEmbedding j) (sequenceRealEmbedding_isLatticeComplexification j hL)).comp
    (sequenceQuotientAction (E := E))

theorem orderedSequenceExtension_norm_le (T : E →L[ℂ] E) : ‖orderedSequenceExtension j hL T‖ ≤ 4 * ‖T‖ :=
  (orderBidualAction_norm_le (E := SequenceQuotient E) (F := RealSequenceQuotient F)
    (sequenceRealEmbedding j) (sequenceRealEmbedding_isLatticeComplexification j hL) (sequenceQuotientAction T)).trans
      (mul_le_mul_of_nonneg_left (sequenceQuotientAction_norm_le T) (by norm_num))

theorem orderedSequenceExtension_continuous : Continuous (orderedSequenceExtension j hL) :=
  AddMonoidHomClass.continuous_of_bound _ 4 (orderedSequenceExtension_norm_le j hL)

theorem orderedSequenceExtension_positive {T : E →L[ℂ] E} (hT : PreservesRealCone j T) :
    PreservesRealCone (complexRealAxis (X := OrderedBidual (RealSequenceQuotient F))) (orderedSequenceExtension j hL T) :=
  orderBidualAction_positive (E := SequenceQuotient E) (F := RealSequenceQuotient F)
    (sequenceRealEmbedding j) (sequenceRealEmbedding_isLatticeComplexification j hL)
    (sequenceQuotientAction_preservesRealCone hT)

theorem normalized_common_ordered_eigenvector [CompleteSpace E] {A : Submodule ℂ (E × E)}
    {T : E →L[ℂ] E} {ξ : ℂ} (hξ : ξ.re = 0) (hσ : ξ ∈ relationSpectrum A)
    (hR : IsResolvent A (1 + ξ) T)
    (hhalf : ∀ z : ℂ, 0 < z.re → z ∈ relationResolventSet A) :
    ∃ h : Complexification (OrderedBidual (RealSequenceQuotient F)), ‖h‖ = 1 ∧
      ∀ (z : ℂ) (S : E →L[ℂ] E), 0 < z.re → IsResolvent A z S →
        orderedSequenceExtension j hL S h = (z - ξ)⁻¹ • h := by
  obtain ⟨x, hx, hcommon⟩ := normalized_common_quotient_eigenvector hξ hσ hR hhalf
  let k : RealSequenceQuotient F →ₗᵢ[ℝ] SequenceQuotient E := sequenceRealEmbedding j
  let hk := sequenceRealEmbedding_isLatticeComplexification j hL
  refine ⟨complexRealBidualEmbedding k hk x, ((complexRealBidualEmbedding k hk).norm_map x).trans hx, ?_⟩
  intro z S hz hS
  change orderBidualAction k hk (sequenceQuotientAction S) _ = _
  exact (orderBidualAction_inclusion k hk (sequenceQuotientAction S) x).trans
    ((congrArg (complexRealBidualEmbedding k hk) (hcommon z S hz hS)).trans
      ((complexRealBidualEmbedding k hk).map_smul (z-ξ)⁻¹ x))

end
end CyclicityPalo
