module

public import RelationProofs
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace CyclicityPalo
section RealAction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F]
variable {j : F →ₗᵢ[ℝ] E} {T : E →L[ℂ] E}

/-- Positivity on the cone implies that the operator preserves the whole real part. -/
theorem real_image_of_preservesCone (h : PreservesRealCone j T) (x : F) :
    ∃ y : F, T (j x) = j y := by
  obtain ⟨p, _, hp⟩ := h (x ⊔ 0) le_sup_right
  obtain ⟨q, _, hq⟩ := h ((x ⊔ 0) - x) (sub_nonneg.mpr le_sup_left)
  refine ⟨p - q, ?_⟩
  rw [map_sub, ← hp, ← hq, ← map_sub, ← map_sub]
  congr 2
  abel

variable [IsScalarTower ℝ ℂ E]

/-- Restriction of a cone-preserving complex operator to the real part. -/
noncomputable def realAction (h : PreservesRealCone j T) : F →ₗ[ℝ] F where
  toFun x := Classical.choose (real_image_of_preservesCone h x)
  map_add' x y := by
    apply j.injective
    rw [← Classical.choose_spec (real_image_of_preservesCone h (x + y)),
      map_add, map_add, map_add, ← Classical.choose_spec (real_image_of_preservesCone h x),
      ← Classical.choose_spec (real_image_of_preservesCone h y)]
  map_smul' c x := by
    apply j.injective
    rw [← Classical.choose_spec (real_image_of_preservesCone h (c • x)), j.map_smul,
      RingHom.id_apply, j.map_smul, ← Classical.choose_spec (real_image_of_preservesCone h x)]
    exact (T.restrictScalars ℝ).map_smul c (j x)

theorem realAction_spec (h : PreservesRealCone j T) (x : F) :
    T (j x) = j (realAction h x) := Classical.choose_spec (real_image_of_preservesCone h x)

theorem realAction_nonneg (h : PreservesRealCone j T) {x : F} (hx : 0 ≤ x) :
    0 ≤ realAction h x := by
  obtain ⟨y, hy, he⟩ := h x hx
  rwa [j.injective ((realAction_spec h x).symm.trans he)]

theorem realAction_mono (h : PreservesRealCone j T) : Monotone (realAction h) := by
  intro x y hxy
  have hh := realAction_nonneg h (sub_nonneg.mpr hxy)
  rwa [map_sub, sub_nonneg] at hh

/-- The order inequality |Tx| ≤ T|x| in real coordinates. Both moduli are actual
least upper bounds of the rotated real parts. -/
theorem positive_modulus_le (h : PreservesRealCone j T) (u v m m' : F)
    (huv : IsLUB (Set.range (fun θ : ℝ => Real.cos θ • u + Real.sin θ • v)) m)
    (himage : IsLUB (Set.range (fun θ : ℝ =>
      Real.cos θ • realAction h u + Real.sin θ • realAction h v)) m') :
    m' ≤ realAction h m := by
  apply himage.2
  rintro _ ⟨θ, rfl⟩
  have hb := realAction_mono h (huv.1 (Set.mem_range_self θ))
  simpa only [map_add, map_smul] using hb

end RealAction

section PolynomialDomination

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F]
variable {j : F →ₗᵢ[ℝ] E}

omit [Lattice F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F] in
theorem scalar_times_parts (c : ℂ) (u v : F) :
    c • (j u + Complex.I • j v) =
      j (c.re • u - c.im • v) + Complex.I • j (c.im • u + c.re • v) := by
  have hcast (r : ℝ) (x : E) : r • x = (r : ℂ) • x :=
    (IsScalarTower.algebraMap_smul ℂ r x).symm
  have hre : (c.re : ℂ) + Complex.I * (c.im : ℂ) = c := by
    rw [mul_comm Complex.I]; exact Complex.re_add_im c
  have him : -(c.im : ℂ) + Complex.I * (c.re : ℂ) = c * Complex.I := by
    apply Complex.ext <;> simp
  calc
    c • (j u + Complex.I • j v) = c • j u + (c * Complex.I) • j v := by
      rw [smul_add, smul_smul]
    _ = ((c.re : ℂ) + Complex.I * (c.im : ℂ)) • j u +
        (-(c.im : ℂ) + Complex.I * (c.re : ℂ)) • j v := by rw [hre, him]
    _ = _ := by
      simp only [map_sub, map_add, j.map_smul, hcast, smul_add, smul_smul]
      module

omit [Lattice F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F] in
theorem rotate_scalar_parts (c : ℂ) (u v : F) (θ : ℝ) :
    Real.cos θ • (c.re • u - c.im • v) + Real.sin θ • (c.im • u + c.re • v) =
      ‖c‖ • (Real.cos (θ - c.arg) • u + Real.sin (θ - c.arg) • v) := by
  rw [← Complex.norm_mul_cos_arg c, ← Complex.norm_mul_sin_arg c,
    Real.cos_sub, Real.sin_sub]
  module

omit [IsOrderedModule ℝ F] [HasSolidNorm F] in
private theorem modulus_nonneg {u v m : F}
    (hm : IsLUB (Set.range (fun θ : ℝ => Real.cos θ • u + Real.sin θ • v)) m) :
    0 ≤ m := by
  have hp : u ≤ m := by simpa using hm.1 (Set.mem_range_self 0)
  have hn : -u ≤ m := by simpa using hm.1 (Set.mem_range_self Real.pi)
  exact (abs_nonneg u).trans (sup_le hp hn)

/-- Arbitrary finite linear combinations of positive operators are dominated
in norm by the same combination with the absolute values of its coefficients. -/
theorem norm_sum_le_of_preservesRealCone {ι : Type*} (s : Finset ι)
    (hL : IsLatticeComplexification j) (c : ι → ℂ) (T : ι → E →L[ℂ] E)
    (hT : ∀ i, PreservesRealCone j (T i)) :
    ‖∑ i ∈ s, c i • T i‖ ≤ ‖∑ i ∈ s, (‖c i‖ : ℂ) • T i‖ := by
  let B : E →L[ℂ] E := ∑ i ∈ s, (‖c i‖ : ℂ) • T i
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B)
  intro x
  obtain ⟨⟨u, v⟩, hx, _⟩ := hL.unique_parts x
  obtain ⟨m, hm, hnorm⟩ := hL.modulus_norm u v
  let U (i : ι) := realAction (hT i) u
  let V (i : ι) := realAction (hT i) v
  let p := ∑ i ∈ s, ((c i).re • U i - (c i).im • V i)
  let q := ∑ i ∈ s, ((c i).im • U i + (c i).re • V i)
  let M := ∑ i ∈ s, ‖c i‖ • realAction (hT i) m
  obtain ⟨m', hm', hnorm'⟩ := hL.modulus_norm p q
  have hsum : (∑ i ∈ s, c i • T i) x = j p + Complex.I • j q := by
    simp only [p, q, sum_apply, smul_apply,
      map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hx, map_add, map_smul, realAction_spec (hT i), realAction_spec (hT i)]
    exact scalar_times_parts (c i) (U i) (V i)
  have hB : B (j m) = j M := by
    simp only [B, M, sum_apply, smul_apply, map_sum,
      j.map_smul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [realAction_spec (hT i)]
    exact IsScalarTower.algebraMap_smul ℂ ‖c i‖ _
  have hle : m' ≤ M := by
    apply hm'.2
    rintro _ ⟨θ, rfl⟩
    simp only [p, q, M, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [rotate_scalar_parts]
    apply smul_le_smul_of_nonneg_left _ (norm_nonneg _)
    have h := realAction_mono (hT i) (hm.1 (Set.mem_range_self (θ - (c i).arg)))
    simpa only [U, V, map_add, map_smul] using h
  have hm'pos := modulus_nonneg hm'
  have hnorm_le : ‖m'‖ ≤ ‖M‖ := by
    apply norm_le_norm_of_abs_le_abs
    rwa [abs_of_nonneg hm'pos, abs_of_nonneg (hm'pos.trans hle)]
  calc
    ‖(∑ i ∈ s, c i • T i) x‖ = ‖m'‖ := by rw [hsum, hnorm']
    _ ≤ ‖B (j m)‖ := by rw [hB, j.norm_map]; exact hnorm_le
    _ ≤ ‖B‖ * ‖j m‖ := B.le_opNorm _
    _ = ‖B‖ * ‖x‖ := by rw [j.norm_map, hx, hnorm]

omit [IsScalarTower ℝ ℂ E] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F] in
theorem PreservesRealCone.pow {T : E →L[ℂ] E} (h : PreservesRealCone j T) (n : ℕ) :
    PreservesRealCone j (T ^ n) := by
  induction n with
  | zero =>
    intro u hu
    exact ⟨u, hu, by simp⟩
  | succ n ih =>
    intro u hu
    obtain ⟨v, hv, he⟩ := h u hu
    obtain ⟨w, hw, hf⟩ := ih v hv
    refine ⟨w, hw, ?_⟩
    rw [pow_succ, mul_apply_eq_comp, he, hf]

/-- Finite geometric sums for a positive operator satisfy the comparison
needed for real spectral-radius attainment. -/
theorem norm_geometric_sum_le_of_preservesRealCone (hL : IsLatticeComplexification j)
    {T : E →L[ℂ] E} (hT : PreservesRealCone j T) (u : ℂ) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, u ^ k • T ^ k‖ ≤
      ‖∑ k ∈ Finset.range n, (‖u‖ : ℂ) ^ k • T ^ k‖ := by
  simpa only [norm_pow, Complex.ofReal_pow] using
    norm_sum_le_of_preservesRealCone (Finset.range n) hL (fun k => u ^ k)
      (fun k => T ^ k) hT.pow

/-- The spectral radius is a real spectral value of a positive bounded
operator on a nonzero complex Banach lattice. -/
theorem real_spectralRadius_mem_of_preservesRealCone [CompleteSpace E] [Nontrivial E]
    (hL : IsLatticeComplexification j) {T : E →L[ℂ] E} (hT : PreservesRealCone j T) :
    ((spectralRadius ℂ T).toReal : ℂ) ∈ spectrum ℂ T :=
  real_spectralRadius_mem_of_dominated_power_sums T
    (norm_geometric_sum_le_of_preservesRealCone hL hT)

/-- Every resolvent-positive linear relation with nonempty spectrum has
a finite real spectral bound, and that bound lies in its spectrum. -/
theorem attained_spectral_bound_of_resolventPositive [CompleteSpace E]
    (hL : IsLatticeComplexification j) {A : Submodule ℂ (E × E)}
    (hP : IsResolventPositive j A) (hne : (relationSpectrum A).Nonempty) :
    ∃ b : ℝ, IsLUB (Complex.re '' relationSpectrum A) b ∧ (b : ℂ) ∈ relationSpectrum A := by
  obtain ⟨a₀, haxis⟩ := hP
  apply spectral_bound_of_dominated_resolvent_power_sums hne (a₀ := a₀)
  intro a ha
  obtain ⟨R, hR, hpos⟩ := haxis a ha
  exact ⟨R, hR, norm_geometric_sum_le_of_preservesRealCone hL hpos⟩

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [IsOrderedModule ℝ F] in
/-- An isometric real part of a complete real Banach lattice has closed
positive cone in the complex norm topology. -/
theorem isClosed_embeddedPositiveCone [CompleteSpace F] :
    IsClosed (j '' Set.Ici 0) :=
  j.isometry.isClosedEmbedding.isClosedMap _ isClosed_Ici

omit [IsScalarTower ℝ ℂ E] [IsOrderedModule ℝ F] [HasSolidNorm F] in
/-- The positive part of the real Banach lattice, as an additive submonoid
of its complexification. -/
def embeddedPositiveCone (j : F →ₗᵢ[ℝ] E) : AddSubmonoid E where
  carrier := j '' Set.Ici 0
  zero_mem' := ⟨0, le_rfl, j.map_zero⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, add_nonneg hu hv, j.map_add u v⟩

omit [HasSolidNorm F] in
theorem embeddedPositiveCone_smul {c : ℝ} (hc : 0 ≤ c) {x : E}
    (hx : x ∈ embeddedPositiveCone j) : (c : ℂ) • x ∈ embeddedPositiveCone j := by
  obtain ⟨u, hu, rfl⟩ := hx
  refine ⟨c • u, smul_nonneg hc hu, ?_⟩
  rw [j.map_smul]
  exact (IsScalarTower.algebraMap_smul ℂ c (j u)).symm

omit [IsScalarTower ℝ ℂ E] [IsOrderedModule ℝ F] [HasSolidNorm F] in
theorem mapsTo_embeddedPositiveCone_iff {T : E →L[ℂ] E} :
    Set.MapsTo T (embeddedPositiveCone j) (embeddedPositiveCone j) ↔
      PreservesRealCone j T := by
  constructor
  · intro h u hu
    obtain ⟨v, hv, he⟩ := h (show j u ∈ embeddedPositiveCone j from ⟨u, hu, rfl⟩)
    exact ⟨v, hv, he.symm⟩
  · rintro h _ ⟨u, hu, rfl⟩
    obtain ⟨v, hv, he⟩ := h u hu
    exact ⟨v, hv, he.symm⟩

/-- Positivity extends from an eventual real ray to every real point above
the spectral bound of the relation (Lemma 2.1 of the manuscript). -/
theorem normalization_of_resolventPositive [CompleteSpace E] [CompleteSpace F]
    (hL : IsLatticeComplexification j) {A : Submodule ℂ (E × E)}
    (hP : IsResolventPositive j A) (hne : (relationSpectrum A).Nonempty) :
    ∃ b : ℝ, IsLUB (Complex.re '' relationSpectrum A) b ∧ (b : ℂ) ∈ relationSpectrum A ∧
      ∀ t : ℝ, b < t → ∃ S : E →L[ℂ] E, IsResolvent A (t : ℂ) S ∧ PreservesRealCone j S := by
  obtain ⟨a₀, haxis⟩ := hP
  have h := normalization_of_dominated_cone_resolvents (embeddedPositiveCone j)
    (isClosed_embeddedPositiveCone (j := j))
    (fun c hc x hx => embeddedPositiveCone_smul hc hx) hne (a₀ := a₀) (fun a ha => by
      obtain ⟨R, hR, hpos⟩ := haxis a ha
      exact ⟨R, hR, mapsTo_embeddedPositiveCone_iff.mpr hpos,
        norm_geometric_sum_le_of_preservesRealCone hL hpos⟩)
  simpa only [mapsTo_embeddedPositiveCone_iff] using h

/-- The shift by the spectral bound has a positive resolvent at every
strictly positive real parameter. -/
theorem positive_ray_of_shift_by_spectral_bound [CompleteSpace E] [CompleteSpace F]
    (hL : IsLatticeComplexification j) {A : Submodule ℂ (E × E)}
    (hP : IsResolventPositive j A) (hne : (relationSpectrum A).Nonempty) :
    ∃ b : ℝ, IsLUB (Complex.re '' relationSpectrum A) b ∧ (b : ℂ) ∈ relationSpectrum A ∧
      ∀ t : ℝ, 0 < t → ∃ S : E →L[ℂ] E,
        IsResolvent (relationShift A (b : ℂ)) (t : ℂ) S ∧ PreservesRealCone j S := by
  obtain ⟨b, hb, hbσ, hR⟩ := normalization_of_resolventPositive hL hP hne
  refine ⟨b, hb, hbσ, ?_⟩
  intro t ht
  obtain ⟨S, hS, hpos⟩ := hR (t + b) (by linarith)
  exact ⟨S, isResolvent_relationShift_iff.mpr (by simpa using hS), hpos⟩

/-- In the imaginary-axis normalization the positive real resolvent at
`a > 0` has spectral radius at most `1/a`. -/
theorem spectralRadius_le_inv_of_positive_resolvent_ray [CompleteSpace E] [Nontrivial E]
    (hL : IsLatticeComplexification j) {A : Submodule ℂ (E × E)}
    (haxis : ∀ t : ℝ, 0 < t → ∃ R : E →L[ℂ] E,
      IsResolvent A (t : ℂ) R ∧ PreservesRealCone j R)
    {a : ℝ} (ha : 0 < a) {R : E →L[ℂ] E} (hR : IsResolvent A (a : ℂ) R) :
    (spectralRadius ℂ R).toReal ≤ a⁻¹ := by
  obtain ⟨S, hS, hpos⟩ := haxis a ha
  obtain rfl := hR.unique hS
  apply real_resolvent_spectral_value_le_inv _ ha hS
    (real_spectralRadius_mem_of_preservesRealCone hL hpos)
  intro t ht
  obtain ⟨Q, hQ, _⟩ := haxis t ht
  exact ⟨Q, hQ⟩

private theorem norm_le_real_spectralRadius {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [Nontrivial B] {R : B} {w : ℂ} (hw : w ∈ spectrum ℂ R) :
    ‖w‖ ≤ (spectralRadius ℂ R).toReal := by
  obtain ⟨p, _, hp⟩ := spectrum.exists_nnnorm_eq_spectralRadius R
  have h : (‖w‖₊ : ENNReal) ≤ spectralRadius ℂ R := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup_of_le w (le_iSup_of_le hw le_rfl)
  rw [← hp] at h ⊢
  simp only [ENNReal.coe_toReal, coe_nnnorm]
  exact_mod_cast h

/-- The radius estimate is sharp when zero belongs to the relation spectrum. -/
theorem spectralRadius_eq_inv_of_zero_mem [CompleteSpace E]
    (hL : IsLatticeComplexification j) {A : Submodule ℂ (E × E)}
    (haxis : ∀ t : ℝ, 0 < t → ∃ R : E →L[ℂ] E,
      IsResolvent A (t : ℂ) R ∧ PreservesRealCone j R)
    (hzero : (0 : ℂ) ∈ relationSpectrum A)
    {a : ℝ} (ha : 0 < a) {R : E →L[ℂ] E} (hR : IsResolvent A (a : ℂ) R) :
    (spectralRadius ℂ R).toReal = a⁻¹ := by
  have : Nontrivial E := nontrivial_of_nonempty_relationSpectrum ⟨0, hzero⟩
  apply le_antisymm (spectralRadius_le_inv_of_positive_resolvent_ray hL haxis ha hR)
  have hmem : (a : ℂ)⁻¹ ∈ spectrum ℂ R :=
    (relation_resolvent_spectral_mapping hR (inv_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'))).mpr
      (by simpa using hzero)
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] using norm_le_real_spectralRadius hmem

/-- A positive resolvent on the strictly positive real axis gives a
resolvent on the entire open right half-plane. -/
theorem right_halfPlane_of_positive_resolvent_ray [CompleteSpace E] [Nontrivial E]
    (hL : IsLatticeComplexification j) {A : Submodule ℂ (E × E)}
    (haxis : ∀ t : ℝ, 0 < t → ∃ R : E →L[ℂ] E,
      IsResolvent A (t : ℂ) R ∧ PreservesRealCone j R)
    {z : ℂ} (hz : 0 < z.re) : z ∈ relationResolventSet A := by
  apply right_halfPlane_subset_relationResolventSet _ hz
  intro a ha
  obtain ⟨R, hR, hpos⟩ := haxis a ha
  refine ⟨R, hR, (spectralRadius ℂ R).toReal,
    real_spectralRadius_mem_of_preservesRealCone hL hpos, ?_⟩
  intro w hw
  exact norm_le_real_spectralRadius hw

end PolynomialDomination
end CyclicityPalo
