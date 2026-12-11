module

public import RelationProofs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

@[expose] public section

/-! Approximate eigenvectors at a topological boundary point of an operator spectrum. -/

open Filter Topology

namespace CyclicityPalo

section Approximation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Quantitative version of the approximate eigenvector step in §2.2. -/
theorem approximate_of_boundary {T : E →L[ℂ] E} {p : ℂ}
    (hσ : p ∈ spectrum ℂ T) (hcl : p ∈ closure (resolventSet ℂ T))
    (ε : ℝ) (hε : 0 < ε) : ∃ v : E, ‖v‖ = 1 ∧ ‖p • v - T v‖ < ε := by
  have : Nontrivial E := by
    rcases subsingleton_or_nontrivial E with h | h
    · have : Subsingleton E := h
      exfalso
      apply spectrum.mem_iff.mp hσ
      rw [Subsingleton.elim (algebraMap ℂ (E →L[ℂ] E) p - T) 1]
      exact isUnit_one
    · exact h
  obtain ⟨z, hz, hnear⟩ := Metric.mem_closure_iff.mp hcl (ε / 4) (by positivity)
  rw [dist_eq_norm] at hnear
  let R : E →L[ℂ] E := ↑(hz.unit⁻¹)
  have hr : 0 < ‖R‖ := norm_pos_iff.mpr (Units.ne_zero _)
  have hinv : ‖R‖⁻¹ ≤ ‖p - z‖ := by
    simpa [R, spectrum.resolvent_eq hz] using inverse_resolvent_norm_le_distance hz hσ
  have hex : ∃ x : E, ‖R‖ / 2 * ‖x‖ < ‖R x‖ := by
    by_contra! h
    have := R.opNorm_le_bound (show 0 ≤ ‖R‖ / 2 by positivity) h
    linarith
  obtain ⟨x, hx⟩ := hex
  let y := R x
  have hy : 0 < ‖y‖ := (mul_nonneg (by positivity) (norm_nonneg x)).trans_lt hx
  have hid : z • y - T y = x := by
    have hh := congrArg (fun L : E →L[ℂ] E => L x) hz.unit.val_inv
    rw [hz.unit_spec] at hh
    exact hh
  have heq : p • y - T y = (p - z) • y + x := by rw [← hid, sub_smul]; abel
  have hres : ‖p • y - T y‖ ≤ ‖p - z‖ * ‖y‖ + ‖x‖ := by
    rw [heq]
    simpa only [norm_smul] using norm_add_le ((p - z) • y) x
  have hxlt : ‖x‖ < 2 * ‖R‖⁻¹ * ‖y‖ := by
    have hpos := (lt_div_iff₀ hr).2 (show ‖x‖ * ‖R‖ < 2 * ‖y‖ by dsimp [y]; linarith)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hpos
  have hs : ‖p • y - T y‖ < ε * ‖y‖ := calc
    _ < ‖p - z‖ * ‖y‖ + 2 * ‖R‖⁻¹ * ‖y‖ := hres.trans_lt (by linarith)
    _ ≤ 3 * ‖p - z‖ * ‖y‖ := by nlinarith [mul_le_mul_of_nonneg_right hinv hy.le]
    _ < ε * ‖y‖ := by
      apply mul_lt_mul_of_pos_right _ hy
      linarith
  let c : ℂ := (↑‖y‖ : ℂ)⁻¹
  have hc : ‖c‖ = ‖y‖⁻¹ := by simp [c, Complex.norm_real]
  refine ⟨c • y, by rw [norm_smul, hc, inv_mul_cancel₀ hy.ne'], ?_⟩
  rw [map_smul, smul_comm p c, ← smul_sub, norm_smul, hc, inv_mul_eq_div]
  exact (div_lt_iff₀ hy).mpr hs

/-- Every spectral boundary point has a sequence of unit approximate eigenvectors. -/
theorem approximate_sequence_of_boundary {T : E →L[ℂ] E} {p : ℂ}
    (hσ : p ∈ spectrum ℂ T) (hcl : p ∈ closure (resolventSet ℂ T)) :
    ∃ v : ℕ → E, (∀ n, ‖v n‖ = 1) ∧ Tendsto (fun n => p • v n - T (v n)) atTop (𝓝 0) := by
  have hv (n : ℕ) := approximate_of_boundary hσ hcl (1 / ((n : ℝ) + 1)) (by positivity)
  choose v hn hdef using hv
  exact ⟨v, hn, squeeze_zero_norm (fun n => (hdef n).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩

omit [CompleteSpace E] in
/-- For a normalized relation, moving out along the positive real ray from 1
gives regular values of the bounded resolvent at 1 + ξ. -/
theorem one_mem_closure_resolventSet_of_re_zero {A : Submodule ℂ (E × E)}
    {T : E →L[ℂ] E} {ξ : ℂ} (hξ : ξ.re = 0) (hR : IsResolvent A (1 + ξ) T)
    (hhalf : ∀ z : ℂ, 0 < z.re → z ∈ relationResolventSet A) :
    (1 : ℂ) ∈ closure (resolventSet ℂ T) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let t : ℝ := 1 + ε / 2
  have ht : 1 < t := by dsimp [t]; linarith
  have ht0 : 0 < t := zero_lt_one.trans ht
  refine ⟨(t : ℂ), ?_, ?_⟩
  · by_contra htσ
    have hs := (relation_resolvent_spectral_mapping hR (Complex.ofReal_ne_zero.mpr ht0.ne')).mp htσ
    apply hs
    apply hhalf
    have hi : t⁻¹ < 1 := (inv_lt_one₀ ht0).mpr ht
    rw [← Complex.ofReal_inv, Complex.sub_re, Complex.add_re, Complex.one_re, hξ, Complex.ofReal_re]
    linarith
  · rw [← Complex.ofReal_one, Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]
    dsimp [t]
    linarith

/-- The unit sequence used to begin the lifting construction in §2.2. -/
theorem normalized_resolvent_approximate_sequence {A : Submodule ℂ (E × E)}
    {T : E →L[ℂ] E} {ξ : ℂ} (hξ : ξ.re = 0) (hσ : ξ ∈ relationSpectrum A)
    (hR : IsResolvent A (1 + ξ) T)
    (hhalf : ∀ z : ℂ, 0 < z.re → z ∈ relationResolventSet A) :
    ∃ v : ℕ → E, (∀ n, ‖v n‖ = 1) ∧ Tendsto (fun n => T (v n) - v n) atTop (𝓝 0) := by
  obtain ⟨v, hv, hl⟩ := approximate_sequence_of_boundary
    ((one_mem_resolvent_spectrum_iff hR).mpr hσ)
    (one_mem_closure_resolventSet_of_re_zero hξ hR hhalf)
  exact ⟨v, hv, by simpa using hl.neg⟩

end Approximation

noncomputable section

open scoped BoundedContinuousFunction ZeroAtInfty

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The subspace c₀ of the bounded vector sequences. -/
def nullBoundedSequences : Submodule ℂ (ℕ →ᵇ E) where
  carrier := {f | Tendsto f atTop (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' {f g} hf hg := by
    change Tendsto (fun n => f n + g n) atTop (𝓝 0)
    simpa only [add_zero] using hf.add hg
  smul_mem' c f hf := by simpa using hf.const_smul c

instance nullBoundedSequences_isClosed : IsClosed (nullBoundedSequences E : Set (ℕ →ᵇ E)) := by
  have heq : (nullBoundedSequences E : Set (ℕ →ᵇ E)) =
      Set.range (ZeroAtInftyContinuousMap.toBCF : C₀(ℕ, E) → (ℕ →ᵇ E)) := by
    ext f
    constructor
    · intro h
      change Tendsto (fun n => f n) atTop (𝓝 0) at h
      refine ⟨⟨f.toContinuousMap, ?_⟩, rfl⟩
      change Tendsto (fun n => f n) (Filter.cocompact ℕ) (𝓝 0)
      rwa [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    · rintro ⟨g, rfl⟩
      change Tendsto g atTop (𝓝 0)
      simpa only [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using zero_at_infty g
  rw [heq]
  exact ZeroAtInftyContinuousMap.isClosed_range_toBCF

/-- Lotz's bounded-sequence quotient, with its Banach-space structure from the closed subspace. -/
abbrev SequenceQuotient := (ℕ →ᵇ E) ⧸ nullBoundedSequences E

variable {E}

/-- The coordinatewise action of an operator on the quotient by c₀. -/
def sequenceQuotientOperator (T : E →L[ℂ] E) : SequenceQuotient E →L[ℂ] SequenceQuotient E :=
  (nullBoundedSequences E).liftQL
    ((nullBoundedSequences E).mkQL.comp (T.compLeftContinuousBounded ℕ)) (by
      intro f hf
      apply (Submodule.Quotient.mk_eq_zero (nullBoundedSequences E)).mpr
      change Tendsto (fun n => T (f n)) atTop (𝓝 0)
      have hin : Tendsto (fun n => f n) atTop (𝓝 0) := hf
      simpa only [Function.comp_def, map_zero] using (T.continuous.tendsto 0).comp hin)

@[simp] theorem sequenceQuotientOperator_mk (T : E →L[ℂ] E) (f : ℕ →ᵇ E) :
    sequenceQuotientOperator T ((nullBoundedSequences E).mkQ f) =
      (nullBoundedSequences E).mkQ (T.compLeftContinuousBounded ℕ f) := rfl

/-- The coordinatewise action is a unital complex algebra homomorphism, so it
preserves the resolvent identity and can only decrease the spectrum. -/
def sequenceQuotientAction :
    (E →L[ℂ] E) →ₐ[ℂ] (SequenceQuotient E →L[ℂ] SequenceQuotient E) where
  toFun := sequenceQuotientOperator
  map_zero' := by
    ext x; obtain ⟨f, rfl⟩ := (nullBoundedSequences E).mkQ_surjective x
    change (nullBoundedSequences E).mkQ ((0 : E →L[ℂ] E).compLeftContinuousBounded ℕ f) = 0
    exact (nullBoundedSequences E).mkQ.map_zero
  map_one' := by
    ext x; obtain ⟨f, rfl⟩ := (nullBoundedSequences E).mkQ_surjective x; rfl
  map_mul' T S := by
    ext x; obtain ⟨f, rfl⟩ := (nullBoundedSequences E).mkQ_surjective x; rfl
  map_add' T S := by
    ext x; obtain ⟨f, rfl⟩ := (nullBoundedSequences E).mkQ_surjective x
    exact (nullBoundedSequences E).mkQ.map_add (T.compLeftContinuousBounded ℕ f)
      (S.compLeftContinuousBounded ℕ f)
  commutes' c := by
    ext x; obtain ⟨f, rfl⟩ := (nullBoundedSequences E).mkQ_surjective x
    exact (nullBoundedSequences E).mkQ.map_smul c f

/-- A norm-one approximate fixed sequence gives a nonzero fixed class in the
bounded-sequence quotient. -/
theorem exists_fixed_class_of_approximate_sequence (T : E →L[ℂ] E) (v : ℕ → E)
    (hv : ∀ n, ‖v n‖ = 1) (hlim : Tendsto (fun n => T (v n) - v n) atTop (𝓝 0)) :
    ∃ h : SequenceQuotient E, h ≠ 0 ∧ sequenceQuotientAction T h = h := by
  let f := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete v 1 fun n => (hv n).le
  refine ⟨(nullBoundedSequences E).mkQ f, ?_, ?_⟩
  · intro hn
    have hz : Tendsto v atTop (𝓝 0) := (Submodule.Quotient.mk_eq_zero (nullBoundedSequences E)).mp hn
    have hn0 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by simpa only [hv, norm_zero] using hz.norm
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hn0)
  · apply (Submodule.Quotient.eq (nullBoundedSequences E)).mpr
    exact hlim

/-- The canonical class of any pointwise unit sequence has quotient norm one. -/
theorem norm_mk_unit_sequence (f : ℕ →ᵇ E) (hf : ∀ n, ‖f n‖ = 1) :
    ‖(nullBoundedSequences E).mkQ f‖ = 1 := by
  apply le_antisymm
  · exact (Submodule.Quotient.norm_mk_le (nullBoundedSequences E) f).trans <|
      BoundedContinuousFunction.norm_le_of_nonempty.mpr (fun n => (hf n).le)
  · by_contra! hsmall
    obtain ⟨g, hg, hgsmall⟩ := Submodule.Quotient.norm_mk_lt ((nullBoundedSequences E).mkQ f)
      (sub_pos.mpr hsmall)
    have hdiff : Tendsto (fun n => g n - f n) atTop (𝓝 0) :=
      (Submodule.Quotient.eq (nullBoundedSequences E)).mp hg
    have hpoint (n : ℕ) : 1 ≤ ‖g n - f n‖ + ‖g‖ := by
      calc
        1 = ‖f n‖ := (hf n).symm
        _ = ‖(f n - g n) + g n‖ := by rw [sub_add_cancel]
        _ ≤ ‖f n - g n‖ + ‖g n‖ := norm_add_le _ _
        _ ≤ ‖g n - f n‖ + ‖g‖ := by rw [norm_sub_rev]; exact add_le_add le_rfl (g.norm_coe_le_norm n)
    have hl := le_of_tendsto_of_tendsto' tendsto_const_nhds (hdiff.norm.add_const ‖g‖) hpoint
    simp at hl
    linarith

/-- The induced action on the bounded-sequence quotient is contractive. -/
theorem sequenceQuotientAction_norm_le (T : E →L[ℂ] E) : ‖sequenceQuotientAction T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro x
  apply le_of_forall_pos_le_add
  intro ε hε
  have hd : 0 < ‖T‖ + 1 := by positivity
  obtain ⟨f, hf, hfsmall⟩ := Submodule.Quotient.norm_mk_lt x (div_pos hε hd)
  have he : sequenceQuotientAction T x = (nullBoundedSequences E).mkQ (T.compLeftContinuousBounded ℕ f) := by
    rw [← hf]
    rfl
  have hpoint : ‖T.compLeftContinuousBounded ℕ f‖ ≤ ‖T‖ * ‖f‖ := by
    apply BoundedContinuousFunction.norm_le_of_nonempty.mpr
    intro n
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm n) (norm_nonneg T))
  have hcoeff : ‖T‖ * (ε / (‖T‖ + 1)) ≤ ε := by
    calc
      _ ≤ (‖T‖ + 1) * (ε / (‖T‖ + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hε.le hd.le)
      _ = ε := by field_simp
  calc
    ‖sequenceQuotientAction T x‖ ≤ ‖T.compLeftContinuousBounded ℕ f‖ := by
      rw [he]; exact Submodule.Quotient.norm_mk_le _ _
    _ ≤ ‖T‖ * ‖f‖ := hpoint
    _ ≤ ‖T‖ * (‖x‖ + ε / (‖T‖ + 1)) := mul_le_mul_of_nonneg_left hfsmall.le (norm_nonneg T)
    _ ≤ ‖T‖ * ‖x‖ + ε := by rw [mul_add]; linarith

/-- Resolvent eigenvectors are transported by any unital complex algebra homomorphism
once one of the images fixes the vector. -/
theorem common_eigenvector_after_hom {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (φ : (E →L[ℂ] E) →ₐ[ℂ] (F →L[ℂ] F)) {A : Submodule ℂ (E × E)}
    {R S : E →L[ℂ] E} {z w : ℂ} (hR : IsResolvent A w R) (hS : IsResolvent A z S)
    {h : F} (hfix : φ R h = h) (hne : 1 + (z - w) ≠ 0) :
    φ S h = (1 + (z - w))⁻¹ • h := by
  have heq : S * (1 + (z - w) • R) = R := by ext v; exact hR.transport hS v
  have hop := congrArg (fun L : E →L[ℂ] E => φ L h) heq
  change φ (S * (1 + (z - w) • R)) h = φ R h at hop
  rw [map_mul, map_add, map_one, map_smul] at hop
  change φ S (h + (z - w) • φ R h) = φ R h at hop
  rw [hfix] at hop
  have hsc : h + (z - w) • h = (1 + (z - w)) • h := by rw [add_smul, one_smul]
  rw [hsc, map_smul] at hop
  simpa [smul_smul, hne] using congrArg (fun x : F => (1 + (z - w))⁻¹ • x) hop

/-- The nonzero common eigenvector of the resolvents on ℓ∞(E)/c₀(E).
The same unit vector works for every resolvent in the open right half-plane. -/
theorem normalized_common_quotient_eigenvector [CompleteSpace E] {A : Submodule ℂ (E × E)}
    {T : E →L[ℂ] E} {ξ : ℂ} (hξ : ξ.re = 0) (hσ : ξ ∈ relationSpectrum A)
    (hR : IsResolvent A (1 + ξ) T)
    (hhalf : ∀ z : ℂ, 0 < z.re → z ∈ relationResolventSet A) :
    ∃ h : SequenceQuotient E, ‖h‖ = 1 ∧
      ∀ (z : ℂ) (S : E →L[ℂ] E), 0 < z.re → IsResolvent A z S →
        sequenceQuotientAction S h = (z - ξ)⁻¹ • h := by
  obtain ⟨v, hv, hl⟩ := normalized_resolvent_approximate_sequence hξ hσ hR hhalf
  let f := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete v 1 fun n => (hv n).le
  let h := (nullBoundedSequences E).mkQ f
  have hfix : sequenceQuotientAction T h = h :=
    (Submodule.Quotient.eq (nullBoundedSequences E)).mpr hl
  refine ⟨h, norm_mk_unit_sequence f hv, ?_⟩
  intro z S hz hS
  have he : 1 + (z - (1 + ξ)) = z - ξ := by ring
  have hn : z - ξ ≠ 0 := by
    intro heq
    have := congrArg Complex.re (sub_eq_zero.mp heq)
    linarith
  simpa only [he] using common_eigenvector_after_hom sequenceQuotientAction hR hS hfix
    (by rwa [he])

end


noncomputable section

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The continuous bidual equipped with its operator norm. -/
def OperatorBidual (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :=
  StrongDual 𝕜 (StrongDual 𝕜 E)

instance : NormedAddCommGroup (OperatorBidual 𝕜 E) :=
  inferInstanceAs (NormedAddCommGroup (StrongDual 𝕜 (StrongDual 𝕜 E)))

instance : NormedSpace 𝕜 (OperatorBidual 𝕜 E) :=
  inferInstanceAs (NormedSpace 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)))


/-- Canonical evaluation, as a linear isometry into the normed bidual. -/
def canonicalBidualEmbedding : E →ₗᵢ[𝕜] OperatorBidual 𝕜 E :=
  NormedSpace.inclusionInDoubleDualLi 𝕜

/-- Pullback of a continuous linear functional by a bounded operator. -/
def dualAction : (E →L[𝕜] E) →L[𝕜] (StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) :=
  (ContinuousLinearMap.compL 𝕜 E E 𝕜).flip

theorem dualAction_norm_le (T : E →L[𝕜] E) : ‖dualAction T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro f
  change ‖f.comp T‖ ≤ ‖T‖ * ‖f‖
  simpa only [mul_comm] using f.opNorm_comp_le T

/-- The second adjoint is covariant and defines a unital algebra homomorphism. -/
def secondAdjointAction : (E →L[𝕜] E) →ₐ[𝕜]
    (OperatorBidual 𝕜 E →L[𝕜] OperatorBidual 𝕜 E) where
  toFun T := dualAction (dualAction T)
  map_zero' := by
    rw [(dualAction (𝕜 := 𝕜) (E := E)).map_zero]
    exact (dualAction (𝕜 := 𝕜) (E := StrongDual 𝕜 E)).map_zero
  map_one' := by ext h f; rfl
  map_mul' T S := by ext h f; rfl
  map_add' T S := by
    rw [(dualAction (𝕜 := 𝕜) (E := E)).map_add T S]
    exact (dualAction (𝕜 := 𝕜) (E := StrongDual 𝕜 E)).map_add (dualAction T) (dualAction S)
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, Algebra.algebraMap_eq_smul_one]
    rfl

theorem secondAdjointAction_norm_le (T : E →L[𝕜] E) : ‖secondAdjointAction T‖ ≤ ‖T‖ :=
  (dualAction_norm_le (dualAction T)).trans (dualAction_norm_le T)

theorem secondAdjointAction_inclusion (T : E →L[𝕜] E) (x : E) :
    secondAdjointAction T (canonicalBidualEmbedding x) =
      canonicalBidualEmbedding (T x) := by
  apply ContinuousLinearMap.ext
  intro f
  rfl

end

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The extension from the original space to the bidual of its sequence quotient. -/
def liftedBidualAction : (E →L[ℂ] E) →ₐ[ℂ]
    (OperatorBidual ℂ (SequenceQuotient E) →L[ℂ]
      OperatorBidual ℂ (SequenceQuotient E)) :=
  secondAdjointAction.comp sequenceQuotientAction

theorem liftedBidualAction_norm_le (T : E →L[ℂ] E) : ‖liftedBidualAction T‖ ≤ ‖T‖ :=
  (secondAdjointAction_norm_le (sequenceQuotientAction T)).trans (sequenceQuotientAction_norm_le T)

theorem liftedBidualAction_spectrum_subset (T : E →L[ℂ] E) :
    spectrum ℂ (liftedBidualAction T) ⊆ spectrum ℂ T :=
  AlgHom.spectrum_apply_subset liftedBidualAction T

/-- The common unit eigenvector on the actual complex bidual of ℓ∞(E)/c₀(E).
This construction only involves the linear and metric structures. -/
theorem normalized_common_bidual_eigenvector [CompleteSpace E] {A : Submodule ℂ (E × E)}
    {T : E →L[ℂ] E} {ξ : ℂ} (hξ : ξ.re = 0) (hσ : ξ ∈ relationSpectrum A)
    (hR : IsResolvent A (1 + ξ) T)
    (hhalf : ∀ z : ℂ, 0 < z.re → z ∈ relationResolventSet A) :
    ∃ h : OperatorBidual ℂ (SequenceQuotient E), ‖h‖ = 1 ∧
      ∀ (z : ℂ) (S : E →L[ℂ] E), 0 < z.re → IsResolvent A z S →
        liftedBidualAction S h = (z - ξ)⁻¹ • h := by
  obtain ⟨x, hx, hcommon⟩ := normalized_common_quotient_eigenvector hξ hσ hR hhalf
  refine ⟨canonicalBidualEmbedding x, ?_, ?_⟩
  · exact (canonicalBidualEmbedding.norm_map x).trans hx
  · intro z S hz hS
    change secondAdjointAction (sequenceQuotientAction S) _ = _
    rw [secondAdjointAction_inclusion, hcommon z S hz hS, map_smul]

end

end CyclicityPalo
