module

public import ApproximateProofs
public import LatticeProofs

@[expose] public section

namespace CyclicityPalo

noncomputable section

open scoped BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The cone of classes having a representative in the cone at every coordinate. -/
def sequenceQuotientCone (C : Set E) : Set (SequenceQuotient E) :=
  (nullBoundedSequences E).mkQ '' {f : ℕ →ᵇ E | ∀ n, f n ∈ C}

theorem sequenceQuotientAction_mapsTo_cone {T : E →L[ℂ] E} {C : Set E}
    (hT : Set.MapsTo T C C) : Set.MapsTo (sequenceQuotientAction T)
      (sequenceQuotientCone C) (sequenceQuotientCone C) := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨T.compLeftContinuousBounded ℕ f, fun n => hT (hf n), rfl⟩

/-- A positive complex functional takes nonnegative real values on the cone. -/
def positiveDualCone (C : Set E) : Set (StrongDual ℂ E) :=
  {f | ∀ x ∈ C, ∃ t : ℝ, 0 ≤ t ∧ f x = (t : ℂ)}

/-- The bidual cone, tested against all continuous positive complex functionals. -/
def positiveBidualCone (C : Set E) : Set (OperatorBidual ℂ E) :=
  {h | ∀ f ∈ positiveDualCone C, ∃ t : ℝ, 0 ≤ t ∧
    (show StrongDual ℂ (StrongDual ℂ E) from h) f = (t : ℂ)}

theorem dualAction_mapsTo_positiveDualCone {T : E →L[ℂ] E} {C : Set E}
    (hT : Set.MapsTo T C C) :
    Set.MapsTo (dualAction T) (positiveDualCone C) (positiveDualCone C) :=
  fun _ hf x hx => hf (T x) (hT hx)

theorem canonicalBidualEmbedding_mapsTo_positiveBidualCone (C : Set E) :
    Set.MapsTo canonicalBidualEmbedding C (positiveBidualCone C) :=
  fun x hx _ hf => hf x hx

theorem secondAdjointAction_mapsTo_positiveBidualCone {T : E →L[ℂ] E} {C : Set E}
    (hT : Set.MapsTo T C C) :
    Set.MapsTo (secondAdjointAction T) (positiveBidualCone C) (positiveBidualCone C) :=
  fun _ hh f hf => hh (dualAction T f) (dualAction_mapsTo_positiveDualCone hT hf)

theorem liftedBidualAction_mapsTo_positiveBidualCone {T : E →L[ℂ] E} {C : Set E}
    (hT : Set.MapsTo T C C) : Set.MapsTo (liftedBidualAction T)
      (positiveBidualCone (sequenceQuotientCone C)) (positiveBidualCone (sequenceQuotientCone C)) :=
  secondAdjointAction_mapsTo_positiveBidualCone (sequenceQuotientAction_mapsTo_cone hT)

theorem liftedBidualAction_preserves_lattice_cone [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    {j : F →ₗᵢ[ℝ] E} {T : E →L[ℂ] E} (hT : PreservesRealCone j T) :
    Set.MapsTo (liftedBidualAction T)
      (positiveBidualCone (sequenceQuotientCone (embeddedPositiveCone j)))
      (positiveBidualCone (sequenceQuotientCone (embeddedPositiveCone j))) :=
  liftedBidualAction_mapsTo_positiveBidualCone (mapsTo_embeddedPositiveCone_iff.mpr hT)

end

noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- In the quotient by null sequences, the norm is the infimum of the eventual
uniform bounds on a representative. This description is independent of the scalar field. -/
theorem norm_sequence_class_lt_iff (S : Submodule 𝕜 (ℕ →ᵇ V))
    (hS : ∀ f : ℕ →ᵇ V, f ∈ S ↔ Tendsto f atTop (𝓝 0))
    (f : ℕ →ᵇ V) (b : ℝ) :
    ‖S.mkQ f‖ < b ↔ ∃ a : ℝ, a < b ∧ ∀ᶠ n in atTop, ‖f n‖ ≤ a := by
  constructor
  · intro hb
    obtain ⟨g, hg, hgsmall⟩ := Submodule.Quotient.norm_mk_lt (S.mkQ f) (sub_pos.mpr hb)
    have hgb : ‖g‖ < b := by linarith
    obtain ⟨a, hga, hab⟩ := exists_between hgb
    refine ⟨a, hab, ?_⟩
    have hdiff : Tendsto (fun n => f n - g n) atTop (𝓝 0) :=
      (hS (f-g)).mp ((Submodule.Quotient.eq S).mp hg.symm)
    have hevent : ∀ᶠ n in atTop, ‖f n - g n‖ < a - ‖g‖ :=
      hdiff.norm.eventually_lt_const (by simpa using sub_pos.mpr hga)
    filter_upwards [hevent] with n hn
    calc
      ‖f n‖ = ‖(f n - g n) + g n‖ := by rw [sub_add_cancel]
      _ ≤ ‖f n - g n‖ + ‖g n‖ := norm_add_le _ _
      _ ≤ a := by linarith [g.norm_coe_le_norm n]
  · rintro ⟨a, hab, he⟩
    obtain ⟨n, hn⟩ := he.exists
    have ha : 0 ≤ a := (norm_nonneg _).trans hn
    let tail (n : ℕ) := if ‖f n‖ ≤ a then f n else 0
    have htail (n : ℕ) : ‖tail n‖ ≤ a := by
      by_cases h : ‖f n‖ ≤ a
      · simp [tail, h]
      · simpa [tail, h] using ha
    let g := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete tail a htail
    have hgf : S.mkQ f = S.mkQ g := by
      apply (Submodule.Quotient.eq S).mpr
      apply (hS (f-g)).mpr
      apply tendsto_const_nhds.congr'
      filter_upwards [he] with n hn
      change (0 : V) = f n - tail n
      simp [tail, hn]
    rw [hgf]
    exact ((Submodule.Quotient.norm_mk_le S g).trans
      (BoundedContinuousFunction.norm_le_of_nonempty.mpr htail)).trans_lt hab

/-- Classes of two bounded sequences with identical coordinate norms have identical
quotient norms, even when the underlying vector spaces and scalar fields differ. -/
theorem norm_sequence_class_eq_of_norm_eq
    {𝕜' W : Type*} [RCLike 𝕜'] [NormedAddCommGroup W] [NormedSpace 𝕜' W]
    (S : Submodule 𝕜 (ℕ →ᵇ V)) (U : Submodule 𝕜' (ℕ →ᵇ W))
    (hS : ∀ f : ℕ →ᵇ V, f ∈ S ↔ Tendsto f atTop (𝓝 0))
    (hU : ∀ g : ℕ →ᵇ W, g ∈ U ↔ Tendsto g atTop (𝓝 0))
    {f : ℕ →ᵇ V} {g : ℕ →ᵇ W} (h : ∀ n, ‖f n‖ = ‖g n‖) :
    ‖S.mkQ f‖ = ‖U.mkQ g‖ := by
  apply eq_of_forall_gt_iff
  intro b
  rw [norm_sequence_class_lt_iff S hS, norm_sequence_class_lt_iff U hU]
  simp_rw [h]

end

noncomputable section

open Filter Topology
open scoped BoundedContinuousFunction ZeroAtInfty

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The real null sequences in the real part of a complex Banach lattice. -/
def realNullBoundedSequences : Submodule ℝ (ℕ →ᵇ F) where
  carrier := {f | Tendsto f atTop (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' {f g} hf hg := by
    change Tendsto (fun n => f n + g n) atTop (𝓝 0)
    simpa only [add_zero] using hf.add hg
  smul_mem' c f hf := by simpa using hf.const_smul c

instance realNullBoundedSequences_isClosed : IsClosed (realNullBoundedSequences F : Set (ℕ →ᵇ F)) := by
  have heq : (realNullBoundedSequences F : Set (ℕ →ᵇ F)) =
      Set.range (ZeroAtInftyContinuousMap.toBCF : C₀(ℕ, F) → (ℕ →ᵇ F)) := by
    ext f
    constructor
    · intro h
      refine ⟨⟨f.toContinuousMap, ?_⟩, rfl⟩
      change Tendsto (fun n => f n) (Filter.cocompact ℕ) (𝓝 0)
      rwa [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    · rintro ⟨g, rfl⟩
      change Tendsto g atTop (𝓝 0)
      simpa only [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using zero_at_infty g
  rw [heq]
  exact ZeroAtInftyContinuousMap.isClosed_range_toBCF

abbrev RealSequenceQuotient := (ℕ →ᵇ F) ⧸ realNullBoundedSequences F

variable {F} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

/-- The given real part embeds isometrically in the complex sequence quotient. -/
def sequenceRealEmbedding (j : F →ₗᵢ[ℝ] E) : RealSequenceQuotient F →ₗᵢ[ℝ] SequenceQuotient E where
  toLinearMap := (realNullBoundedSequences F).liftQ
    (((nullBoundedSequences E).mkQ.restrictScalars ℝ).comp
      (j.toContinuousLinearMap.compLeftContinuousBounded ℕ).toLinearMap) (by
        intro f hf
        apply (Submodule.Quotient.mk_eq_zero (nullBoundedSequences E)).mpr
        have h : Tendsto (fun n => f n) atTop (𝓝 0) := hf
        change Tendsto (fun n => j (f n)) atTop (𝓝 0)
        simpa only [Function.comp_def, map_zero] using (j.continuous.tendsto 0).comp h)
  norm_map' x := by
    obtain ⟨f, rfl⟩ := (realNullBoundedSequences F).mkQ_surjective x
    exact norm_sequence_class_eq_of_norm_eq (nullBoundedSequences E) (realNullBoundedSequences F)
      (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      (f := j.toContinuousLinearMap.compLeftContinuousBounded ℕ f) (g := f) (fun n => j.norm_map (f n))

@[simp] theorem sequenceRealEmbedding_mk (j : F →ₗᵢ[ℝ] E) (f : ℕ →ᵇ F) :
    sequenceRealEmbedding j ((realNullBoundedSequences F).mkQ f) =
      (nullBoundedSequences E).mkQ (j.toContinuousLinearMap.compLeftContinuousBounded ℕ f) := rfl

variable [Lattice F] [HasSolidNorm F]

omit [IsScalarTower ℝ ℂ E] in
/-- Both coordinate projections in a lattice complexification are contractions. -/
theorem norm_parts_le (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j) (u v : F) :
    ‖u‖ ≤ ‖j u + Complex.I • j v‖ ∧ ‖v‖ ≤ ‖j u + Complex.I • j v‖ := by
  obtain ⟨m, hm, he⟩ := hL.modulus_norm u v
  have hu : |u| ≤ m := sup_le
    (by simpa using hm.1 (Set.mem_range_self 0))
    (by simpa using hm.1 (Set.mem_range_self Real.pi))
  have hv : |v| ≤ m := sup_le
    (by simpa using hm.1 (Set.mem_range_self (Real.pi / 2)))
    (by simpa using hm.1 (Set.mem_range_self (-(Real.pi / 2))))
  rw [he]
  exact ⟨norm_le_norm_of_abs_le_abs (hu.trans (le_abs_self m)),
    norm_le_norm_of_abs_le_abs (hv.trans (le_abs_self m))⟩

variable (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j)

/-- The two coordinate maps, bundled as one bounded real-linear map. -/
def latticeParts : E →L[ℝ] F × F := by
  let p (x : E) := (hL.unique_parts x).choose
  have hp (x : E) : x = j (p x).1 + Complex.I • j (p x).2 := (hL.unique_parts x).choose_spec.1
  let P : E →ₗ[ℝ] F × F :=
    { toFun := p
      map_add' := fun x y => ((hL.unique_parts (x+y)).choose_spec.2 (p x + p y) (by
        change x + y = j ((p x).1 + (p y).1) + Complex.I • j ((p x).2 + (p y).2)
        rw [j.map_add, j.map_add, smul_add, ← add_add_add_comm, ← hp x, ← hp y])).symm
      map_smul' := fun c x => ((hL.unique_parts (c • x)).choose_spec.2 (c • p x) (by
        change c • x = j (c • (p x).1) + Complex.I • j (c • (p x).2)
        rw [j.map_smul, j.map_smul, smul_comm Complex.I c, ← smul_add, ← hp x])).symm }
  refine P.mkContinuous 1 fun x => ?_
  change max ‖(p x).1‖ ‖(p x).2‖ ≤ 1 * ‖x‖
  rw [one_mul]
  have h := norm_parts_le j hL (p x).1 (p x).2
  rw [← hp x] at h
  exact max_le h.1 h.2

theorem latticeParts_spec (x : E) :
    x = j (latticeParts j hL x).1 + Complex.I • j (latticeParts j hL x).2 :=
  (hL.unique_parts x).choose_spec.1

theorem latticeParts_mk (u v : F) :
    latticeParts j hL (j u + Complex.I • j v) = (u,v) :=
  ((hL.unique_parts _).choose_spec.2 (u,v) rfl).symm

/-- A real coordinate map on the original space acts on the sequence quotient. -/
def sequenceCoordinate (P : E →L[ℝ] F) : SequenceQuotient E →L[ℝ] RealSequenceQuotient F :=
  ((nullBoundedSequences E).restrictScalars ℝ).liftQL
    ((realNullBoundedSequences F).mkQL.comp (P.compLeftContinuousBounded ℕ)) (by
      intro f hf
      apply (Submodule.Quotient.mk_eq_zero (realNullBoundedSequences F)).mpr
      have h : Tendsto (fun n => f n) atTop (𝓝 0) := hf
      change Tendsto (fun n => P (f n)) atTop (𝓝 0)
      simpa only [Function.comp_def, map_zero] using (P.continuous.tendsto 0).comp h)

omit [Lattice F] [HasSolidNorm F] in
@[simp] theorem sequenceCoordinate_mk (P : E →L[ℝ] F) (f : ℕ →ᵇ E) :
    sequenceCoordinate P ((nullBoundedSequences E).mkQ f) =
      (realNullBoundedSequences F).mkQ (P.compLeftContinuousBounded ℕ f) := rfl

def sequenceRe : SequenceQuotient E →L[ℝ] RealSequenceQuotient F :=
  sequenceCoordinate ((ContinuousLinearMap.fst ℝ F F).comp (latticeParts j hL))

def sequenceIm : SequenceQuotient E →L[ℝ] RealSequenceQuotient F :=
  sequenceCoordinate ((ContinuousLinearMap.snd ℝ F F).comp (latticeParts j hL))

theorem sequenceReIm_spec (x : SequenceQuotient E) :
    x = sequenceRealEmbedding j (sequenceRe j hL x) +
      Complex.I • sequenceRealEmbedding j (sequenceIm j hL x) := by
  obtain ⟨f, rfl⟩ := (nullBoundedSequences E).mkQ_surjective x
  simp only [sequenceRe, sequenceIm, sequenceCoordinate_mk, sequenceRealEmbedding_mk,
    ← map_smul, ← map_add]
  apply congrArg (nullBoundedSequences E).mkQ
  ext n
  exact latticeParts_spec j hL (f n)

theorem sequenceReIm_mk (u v : RealSequenceQuotient F) :
    let x := sequenceRealEmbedding j u + Complex.I • sequenceRealEmbedding j v
    sequenceRe j hL x = u ∧ sequenceIm j hL x = v := by
  obtain ⟨f, rfl⟩ := (realNullBoundedSequences F).mkQ_surjective u
  obtain ⟨g, rfl⟩ := (realNullBoundedSequences F).mkQ_surjective v
  simp only [sequenceRealEmbedding_mk, ← map_smul, ← map_add,
    sequenceRe, sequenceIm, sequenceCoordinate_mk]
  constructor
  · apply congrArg (realNullBoundedSequences F).mkQ
    ext n
    exact congrArg Prod.fst (latticeParts_mk j hL (f n) (g n))
  · apply congrArg (realNullBoundedSequences F).mkQ
    ext n
    exact congrArg Prod.snd (latticeParts_mk j hL (f n) (g n))

end
end CyclicityPalo
