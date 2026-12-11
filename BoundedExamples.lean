module

public import RelationProofs
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Matrix.Normed
public import GeometryProofs
public import MainProof

@[expose] public section

namespace CyclicityPalo

noncomputable section

open Set
open scoped NNReal ENNReal

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- Invertibility in a centralizer agrees with invertibility in the ambient algebra. -/
theorem isUnit_centralizer_iff (S : Set A) (x : Subalgebra.centralizer ℂ S) :
    IsUnit x ↔ IsUnit (x : A) := by
  constructor
  · intro hx
    exact hx.map (Subalgebra.centralizer ℂ S).val
  · rintro ⟨u, hu⟩
    have hmem : (↑(u⁻¹) : A) ∈ Subalgebra.centralizer ℂ S := by
      intro y hy
      have h : Commute y (u : A) := hu ▸ x.property y hy
      exact h.units_inv_right
    refine ⟨⟨x, ⟨↑(u⁻¹), hmem⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      change (x : A) * ↑(u⁻¹) = 1
      rw [← hu]
      exact u.val_inv
    · apply Subtype.ext
      change ↑(u⁻¹) * (x : A) = 1
      rw [← hu]
      exact u.inv_val

theorem spectrum_centralizer_eq (S : Set A) (x : Subalgebra.centralizer ℂ S) :
    spectrum ℂ x = spectrum ℂ (x : A) := by
  ext z
  exact not_congr (isUnit_centralizer_iff S (algebraMap ℂ _ z - x))

/-- Spectral mapping for the exponential in an arbitrary complex unital Banach algebra. -/
theorem spectrum_exp_eq_image [CompleteSpace A] (a : A) :
    spectrum ℂ (NormedSpace.exp a) = Complex.exp '' spectrum ℂ a := by
  let S : Set A := ({a} : Set A).centralizer
  let D := Subalgebra.centralizer ℂ S
  let : NormedCommRing D := { (inferInstance : NormedRing D) with
    mul_comm := fun x y => Subtype.ext (Set.centralizer_centralizer_comm_of_comm
      (Set.pairwise_singleton a Commute) _ x.property _ y.property) }
  let : CompleteSpace D := (Set.isClosed_centralizer S).completeSpace_coe
  let +nondep : NormedAlgebra ℚ D := NormedAlgebra.restrictScalars ℚ ℂ D
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  let b : D := ⟨a, Set.subset_centralizer_centralizer (Set.mem_singleton a)⟩
  have hex : (NormedSpace.exp b : D).val = NormedSpace.exp a :=
    NormedSpace.map_exp D.val continuous_subtype_val b
  ext w
  constructor
  · intro hw
    have hw' : w ∈ spectrum ℂ (NormedSpace.exp b) := by rwa [spectrum_centralizer_eq, hex]
    obtain ⟨χ, hχ⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hw'
    refine ⟨χ b, ?_, ?_⟩
    · exact (spectrum_centralizer_eq S b) ▸ AlgHom.apply_mem_spectrum χ b
    · have hmap := NormedSpace.map_exp χ (χ.val : D →L[ℂ] ℂ).continuous b
      simpa only [Complex.exp_eq_exp_ℂ] using hmap.symm.trans hχ
  · rintro ⟨z, hz, rfl⟩
    simpa only [Complex.exp_eq_exp_ℂ] using spectrum.exp_mem_exp a hz

/-- The everywhere-defined graph of a bounded operator has its usual Banach-algebra spectrum. -/
theorem boundedGraph_spectrum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] E) :
    relationSpectrum T.toLinearMap.graph = spectrum ℂ T := by
  ext z
  apply not_congr
  change (∃ R, IsResolvent T.toLinearMap.graph z R) ↔ IsUnit (algebraMap ℂ (E →L[ℂ] E) z - T)
  let P := algebraMap ℂ (E →L[ℂ] E) z - T
  have hp (x : E) : P x = z • x - T x := rfl
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨⟨P, R, ?_, ?_⟩, rfl⟩
    · apply ContinuousLinearMap.ext
      intro x
      change P (R x) = x
      have h : z • R x - x = T (R x) := hR.graph_param x
      rw [hp, ← h]
      abel
    · apply ContinuousLinearMap.ext
      intro x
      exact (hR x (T x)).mp rfl
  · rintro ⟨u, hu⟩
    have he (x : E) : (u : E →L[ℂ] E) x = z • x - T x := congrArg (fun V : E →L[ℂ] E => V x) hu
    have hl (x : E) : (↑(u⁻¹) : E →L[ℂ] E) ((u : E →L[ℂ] E) x) = x :=
      congrArg (fun V : E →L[ℂ] E => V x) u.inv_val
    have hr (x : E) : (u : E →L[ℂ] E) ((↑(u⁻¹) : E →L[ℂ] E) x) = x :=
      congrArg (fun V : E →L[ℂ] E => V x) u.val_inv
    refine ⟨(↑(u⁻¹) : E →L[ℂ] E), fun x y => ?_⟩
    change y = T x ↔ _ = _
    constructor
    · rintro rfl
      rw [← he, hl]
    · intro h
      have hk := congrArg (fun v => (u : E →L[ℂ] E) v) h
      rw [hr, he] at hk
      exact sub_right_inj.mp hk

/-- A bounded operator with integer-cyclic boundary ordinates has no nonreal
spectral value on the boundary line. -/
theorem bounded_spectral_boundary_singleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Nontrivial E] [CompleteSpace E] (T : E →L[ℂ] E) (s : ℝ) (hs : (s:ℂ) ∈ spectrum ℂ T)
    (hc : ∀ β : ℝ, (s:ℂ)+(β:ℂ)*Complex.I ∈ spectrum ℂ T → ∀ k : ℤ,
      (s:ℂ)+((k*β : ℝ):ℂ)*Complex.I ∈ spectrum ℂ T) :
    {z ∈ spectrum ℂ T | z.re = s} = {(s:ℂ)} := by
  let Γ := {β : ℝ | (s:ℂ)+(β:ℂ)*Complex.I ∈ spectrum ℂ T}
  have h0 : (0:ℝ) ∈ Γ := by simpa [Γ] using hs
  have hb : Bornology.IsBounded Γ := (isCompact_Icc (a := -‖T‖) (b := ‖T‖)).isBounded.subset (by
    intro β hβ
    have hβ' : (s:ℂ)+(β:ℂ)*Complex.I ∈ spectrum ℂ T := hβ
    have h := (Complex.abs_im_le_norm ((s:ℂ)+(β:ℂ)*Complex.I)).trans (spectrum.norm_le_norm_of_mem hβ')
    simpa using abs_le.mp h)
  have hΓ := (CyclicityGeometry.bounded_iff_eq_singleton Γ ⟨0,h0⟩ hc).mp hb
  ext z
  constructor
  · rintro ⟨hz, hr⟩
    have he : z = (s:ℂ)+(z.im:ℂ)*Complex.I := by rw [← hr, Complex.re_add_im]
    have hβ : z.im ∈ Γ := by
      change (s:ℂ)+(z.im:ℂ)*Complex.I ∈ spectrum ℂ T
      rwa [← he]
    have hi : z.im = 0 := by simpa [hΓ] using hβ
    simpa [hi] using he
  · rintro rfl
    exact ⟨hs,rfl⟩

/-- Every peripheral value of a positive-time exponential is the exponential of
the spectral bound, provided the latter is the unique rightmost spectral value. -/
theorem peripheral_spectrum_exp {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    [Nontrivial B] (a : B) {s : ℝ} (hs : IsLUB (Complex.re '' spectrum ℂ a) s)
    (hreal : (s:ℂ) ∈ spectrum ℂ a) (hedge : {z ∈ spectrum ℂ a | z.re = s} = {(s:ℂ)})
    {t : ℝ} (ht : 0 < t) :
    let σ := spectrum ℂ (NormedSpace.exp ((t:ℂ) • a))
    {w ∈ σ | ∀ v ∈ σ, ‖v‖ ≤ ‖w‖} = {((Real.exp (t*s) : ℝ) : ℂ)} := by
  let f (z : ℂ) := Complex.exp ((t:ℂ)*z)
  have hmap : spectrum ℂ (NormedSpace.exp ((t:ℂ) • a)) = f '' spectrum ℂ a := by
    rw [spectrum_exp_eq_image, spectrum.smul_eq_smul _ _ ⟨_,hreal⟩]
    exact Set.image_image _ _ _
  have hnorm (z : ℂ) : ‖f z‖ = Real.exp (t * z.re) := by simp [f, Complex.norm_exp, Complex.mul_re]
  have hf : f (s:ℂ) = (Real.exp (t*s):ℂ) := by rw [Complex.ofReal_exp, Complex.ofReal_mul]
  dsimp only
  rw [hmap]
  ext w
  constructor
  · rintro ⟨⟨z,hz,rfl⟩, hw⟩
    have hle := hw (f (s:ℂ)) ⟨_, hreal, rfl⟩
    rw [hnorm, hnorm, Real.exp_le_exp] at hle
    have he : z.re = s := le_antisymm (hs.1 ⟨_,hz,rfl⟩) ((mul_le_mul_iff_right₀ ht).mp hle)
    have hmem : z ∈ {z ∈ spectrum ℂ a | z.re = s} := ⟨hz,he⟩
    rw [hedge] at hmem
    change f z = _
    rw [Set.mem_singleton_iff.mp hmem]
    exact hf
  · rintro rfl
    rw [← hf]
    refine ⟨⟨_, hreal, rfl⟩, ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [hnorm, hnorm, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (hs.1 ⟨z,hz,rfl⟩) ht.le

/-- The spectral circle consists precisely of spectral values with maximal norm. -/
theorem spectralRadius_eq_iff_maximal_norm [CompleteSpace A] {a : A} {w : ℂ}
    (hw : w ∈ spectrum ℂ a) :
    (‖w‖₊ : ℝ≥0∞) = spectralRadius ℂ a ↔ ∀ v ∈ spectrum ℂ a, ‖v‖ ≤ ‖w‖ := by
  have hbound {v : ℂ} (hv : v ∈ spectrum ℂ a) : (‖v‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ a := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun z : ℂ => fun _ : z ∈ spectrum ℂ a => (‖z‖₊ : ℝ≥0∞)) v hv
  constructor
  · intro he v hv
    have h := hbound hv
    rw [← he] at h
    exact_mod_cast h
  · intro hm
    obtain ⟨v, hv, he⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty ⟨w, hw⟩
    apply le_antisymm (hbound hw)
    rw [← he]
    exact_mod_cast hm v hv

/-- For a bounded resolvent-positive operator the boundary spectrum consists of the real
spectral bound, and the peripheral spectrum of every positive-time exponential consists
of its positive spectral radius. -/
theorem bounded_resolventPositive_peripheral {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [CompleteSpace E] [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F] [CompleteSpace F]
    (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j) (T : E →L[ℂ] E)
    (hp : IsResolventPositive j T.toLinearMap.graph) :
    ∃ s : ℝ, IsLUB (Complex.re '' spectrum ℂ T) s ∧
      {z ∈ spectrum ℂ T | z.re = s} = {(s:ℂ)} ∧
      ∀ t : ℝ, 0 < t →
        let U := NormedSpace.exp ((t:ℂ) • T)
        {w ∈ spectrum ℂ U | (‖w‖₊:ℝ≥0∞) = spectralRadius ℂ U} = {(Real.exp (t*s):ℂ)} := by
  have hne : (relationSpectrum T.toLinearMap.graph).Nonempty := by
    rw [boundedGraph_spectrum]
    exact spectrum.nonempty T
  obtain ⟨s, hs, hr, hc⟩ := boundaryCyclicity_of_positive_graph j hL _ hp hne
  rw [boundedGraph_spectrum] at hs hr hc
  have hedge := bounded_spectral_boundary_singleton T s hr hc
  refine ⟨s, hs, hedge, fun t ht => ?_⟩
  dsimp only
  rw [← peripheral_spectrum_exp T hs hr hedge ht]
  ext w
  exact and_congr_right fun hw => spectralRadius_eq_iff_maximal_norm hw

section Multiplication

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B]

/-- In a unital commutative normed algebra, multiplication has the spectrum of its symbol. -/
theorem spectrum_multiplicationOperator (a : B) : spectrum ℂ (ContinuousLinearMap.mul ℂ B a) = spectrum ℂ a := by
  ext z
  apply not_congr
  let b := algebraMap ℂ B z - a
  let P := algebraMap ℂ (B →L[ℂ] B) z - ContinuousLinearMap.mul ℂ B a
  have hp (x : B) : P x = b*x := by
    change z • x - a*x = (algebraMap ℂ B z - a)*x
    rw [sub_mul, Algebra.smul_def]
  change IsUnit P ↔ IsUnit b
  constructor
  · rintro ⟨u, hu⟩
    apply isUnit_iff_exists_inv.mpr
    refine ⟨(↑(u⁻¹) : B →L[ℂ] B) 1, ?_⟩
    rw [← hp, ← hu]
    exact congrArg (fun V : B →L[ℂ] B => V 1) u.val_inv
  · rintro ⟨u, hu⟩
    refine ⟨⟨P, ContinuousLinearMap.mul ℂ B (↑(u⁻¹)), ?_, ?_⟩, rfl⟩
    · apply ContinuousLinearMap.ext
      intro x
      change P (↑(u⁻¹)*x) = x
      rw [hp, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
    · apply ContinuousLinearMap.ext
      intro x
      change ↑(u⁻¹) * P x = x
      rw [hp, ← hu, ← mul_assoc, Units.inv_mul, one_mul]

/-- Multiplication by the negative coordinate on the complex continuous functions on [0,1]. -/
def negativeCoordinate : C(Set.Icc (0:ℝ) 1, ℂ) :=
  ⟨fun x => -((x : ℝ) : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val |>.neg⟩

theorem spectrum_negativeCoordinate :
    spectrum ℂ (ContinuousLinearMap.mul ℂ _ negativeCoordinate) =
      Complex.ofReal '' Set.Icc (-1 : ℝ) 0 := by
  rw [spectrum_multiplicationOperator, ContinuousMap.spectrum_eq_range]
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨-x.1, ⟨by linarith [x.2.2], neg_nonpos.mpr x.2.1⟩, by simp [negativeCoordinate]⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨-r, neg_nonneg.mpr hr.2, by linarith [hr.1]⟩, by simp [negativeCoordinate]⟩

theorem negativeCoordinate_zero_accumulates :
    AccPt (0:ℂ) (Filter.principal (spectrum ℂ (ContinuousLinearMap.mul ℂ _ negativeCoordinate))) := by
  rw [spectrum_negativeCoordinate, accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt]
  have h0 : (0:ℝ) ∈ closure (Set.Ico (-1:ℝ) 0) := by
    rw [closure_Ico (by norm_num : (-1:ℝ) ≠ 0)]
    constructor <;> norm_num
  have hm : Set.MapsTo Complex.ofReal (Set.Ico (-1:ℝ) 0)
      ((Complex.ofReal '' Set.Icc (-1:ℝ) 0) \ {(0:ℂ)}) := by
    intro x hx
    exact ⟨⟨x, ⟨hx.1, hx.2.le⟩, rfl⟩, by simpa using hx.2.ne⟩
  simpa using hm.closure Complex.continuous_ofReal h0

/-- The pointwise real axis in the continuous complex functions on a compact space. -/
def continuousRealAxis (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    C(X, ℝ) →ₗᵢ[ℝ] C(X, ℂ) where
  toLinearMap := (Complex.ofRealCLM.compLeftContinuous ℝ X).toLinearMap
  norm_map' f := by
    let g := Complex.ofRealCLM.compLeftContinuous ℝ X f
    change ‖g‖ = ‖f‖
    apply le_antisymm
    · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro x
      simpa [g] using f.norm_coe_le_norm x
    · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro x
      simpa [g] using g.norm_coe_le_norm x

/-- The positive resolvents of multiplication by the negative coordinate are the
pointwise multipliers with symbol `x ↦ 1 / (a + x)`. -/
theorem negativeCoordinate_resolventPositive :
    IsResolventPositive (continuousRealAxis (Set.Icc (0:ℝ) 1))
      (ContinuousLinearMap.mul ℂ _ negativeCoordinate).toLinearMap.graph := by
  refine ⟨0, fun a ha => ?_⟩
  let g : C(Set.Icc (0:ℝ) 1, ℝ) :=
    ⟨fun x => (a + x.1)⁻¹, (continuous_const.add continuous_subtype_val).inv₀ (fun x => by
      exact ne_of_gt (add_pos_of_pos_of_nonneg ha x.2.1))⟩
  let j := continuousRealAxis (Set.Icc (0:ℝ) 1)
  let R := ContinuousLinearMap.mul ℂ _ (j g)
  refine ⟨R, fun f h => ?_, fun f hf => ⟨g*f, fun x => mul_nonneg
    (inv_nonneg.mpr (add_nonneg ha.le x.2.1)) (hf x), ?_⟩⟩
  · change h = negativeCoordinate * f ↔ (j g) * ((a:ℂ) • f - h) = f
    have hn (x : Set.Icc (0:ℝ) 1) : (a:ℂ) + (x.1:ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (add_pos_of_pos_of_nonneg ha x.2.1))
    have hm (x : Set.Icc (0:ℝ) 1) : j g x = ((a:ℂ) + (x.1:ℂ))⁻¹ := by
      change (((a+x.1)⁻¹ : ℝ):ℂ) = _
      push_cast
      rfl
    constructor
    · rintro rfl
      ext x
      change j g x * ((a:ℂ) * f x - -(x.1:ℂ) * f x) = f x
      rw [hm, neg_mul, sub_neg_eq_add, ← add_mul, inv_mul_cancel_left₀ (hn x)]
    · intro he
      ext x
      have hx := congrArg (fun v : C(Set.Icc (0:ℝ) 1, ℂ) => v x) he
      change j g x * ((a:ℂ) * f x - h x) = f x at hx
      rw [hm] at hx
      field_simp [hn x] at hx
      change h x = -(x.1:ℂ) * f x
      linear_combination -hx
  · ext x
    change (g x:ℂ) * (f x:ℂ) = ((g x * f x:ℝ):ℂ)
    exact (Complex.ofReal_mul _ _).symm

end Multiplication

section Matrices

open scoped Matrix.Norms.Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_exp_entrywise_nonnegative {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    ∀ i j, 0 ≤ NormedSpace.exp M i j := by
  intro i j
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M
  have hentry := (Pi.hasSum.mp ((Pi.hasSum.mp hs) i)) j
  exact (tsum_nonneg (g := fun n : ℕ => (((n.factorial:ℝ)⁻¹ • M^n) i j))
    (fun n => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Matrix.pow_apply_nonneg hM n i j))).trans_eq
      hentry.tsum_eq

/-- Adding a scalar diagonal makes every Metzler matrix nonnegative. -/
theorem exists_nonnegative_shift_of_offdiagonal (M : Matrix ι ι ℝ)
    (hM : ∀ i j, i ≠ j → 0 ≤ M i j) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i j, 0 ≤ (M + c • 1) i j := by
  let c := ∑ i, |M i i|
  refine ⟨c, Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro i j
  by_cases h : i = j
  · subst j
    have hbound : |M i i| ≤ c := Finset.single_le_sum (fun k _ => abs_nonneg (M k k)) (Finset.mem_univ i)
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    linarith [neg_abs_le (M i i)]
  · simpa [Matrix.one_apply_ne h] using hM i j h

set_option backward.isDefEq.respectTransparency false in
/-- The matrix exponential of a Metzler generator is entrywise nonnegative at every nonnegative time. -/
theorem matrix_exp_of_offdiagonal_nonnegative (M : Matrix ι ι ℝ)
    (hM : ∀ i j, i ≠ j → 0 ≤ M i j) {t : ℝ} (ht : 0 ≤ t) :
    ∀ i j, 0 ≤ NormedSpace.exp (t • M) i j := by
  obtain ⟨c, _, hc⟩ := exists_nonnegative_shift_of_offdiagonal M hM
  let B := t • (M + c • 1)
  have hB (i j : ι) : 0 ≤ B i j := mul_nonneg ht (hc i j)
  have hscalar (r : ℝ) : NormedSpace.exp (r • (1 : Matrix ι ι ℝ)) = Real.exp r • 1 := by
    simpa only [Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one] using
      (NormedSpace.algebraMap_exp_comm (𝔸 := Matrix ι ι ℝ) r).symm
  have hsplit : t • M = (-(t*c)) • 1 + B := by
    dsimp [B]
    rw [smul_add, smul_smul, neg_smul]
    abel
  have hcomm : Commute ((-(t*c)) • (1 : Matrix ι ι ℝ)) B := (Commute.one_left B).smul_left _
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, hscalar, smul_mul_assoc, one_mul]
  exact fun i j => mul_nonneg (Real.exp_pos _).le (matrix_exp_entrywise_nonnegative hB i j)

set_option backward.isDefEq.respectTransparency false in
/-- The exponentials form a positive continuous semigroup whose derivative at zero is the
given real matrix. In finite dimension all its entries are continuous functions of time. -/
theorem metzler_exponential_semigroup (M : Matrix ι ι ℝ) (hM : ∀ i j, i ≠ j → 0 ≤ M i j) :
    let U (t : ℝ) := NormedSpace.exp (t • M)
    U 0 = 1 ∧ (∀ s t, U (s+t) = U s * U t) ∧ Continuous U ∧ HasDerivAt U M 0 ∧
      ∀ t : ℝ, 0 ≤ t → ∀ i j, 0 ≤ U t i j := by
  refine ⟨by simp, ?_, ?_, ?_, fun _ ht => matrix_exp_of_offdiagonal_nonnegative M hM ht⟩
  · intro s t
    change NormedSpace.exp ((s+t) • M) = _
    rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl M).smul_left s).smul_right t)]
  · exact continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const M t).continuousAt
  · simpa using hasDerivAt_exp_smul_const M (0:ℝ)

/-- Scalar perturbations of an entrywise positive matrix satisfy coefficientwise
domination in the maximum row-sum norm. -/
theorem matrix_geometric_sum_domination (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 ≤ B i j)
    (u : ℂ) (n : ℕ) :
    let M := Complex.ofRealHom.mapMatrix B
    ‖∑ k ∈ Finset.range n, u^k • M^k‖ ≤ ‖∑ k ∈ Finset.range n, (‖u‖:ℂ)^k • M^k‖ := by
  let M := Complex.ofRealHom.mapMatrix B
  have hpow (k : ℕ) (i j : ι) : (M^k) i j = (((B^k) i j : ℝ):ℂ) := by
    change (Complex.ofRealHom.mapMatrix B ^ k) i j = _
    rw [← map_pow]
    rfl
  dsimp only
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def, NNReal.coe_le_coe]
  apply Finset.sup_mono_fun
  intro i _
  apply Finset.sum_le_sum
  intro j _
  change ‖(∑ k ∈ Finset.range n, u^k • M^k) i j‖₊ ≤ ‖(∑ k ∈ Finset.range n, (‖u‖:ℂ)^k • M^k) i j‖₊
  apply NNReal.coe_le_coe.mp
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, coe_nnnorm, hpow]
  calc
    _ ≤ ∑ k ∈ Finset.range n, ‖u^k * (((B^k) i j:ℝ):ℂ)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range n, ‖u‖^k * ((B^k) i j) := by
      apply Finset.sum_congr rfl
      intro k _
      simp [norm_pow, Real.norm_eq_abs, abs_of_nonneg (Matrix.pow_apply_nonneg hB k i j)]
    _ = _ := by
      have h := Finset.sum_nonneg (s := Finset.range n) (fun k _ =>
        mul_nonneg (pow_nonneg (norm_nonneg u) k) (Matrix.pow_apply_nonneg hB k i j))
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h]

/-- In the complex spectrum of a real Metzler matrix the rightmost point is real.
Its exponential is the unique peripheral value of each positive-time exponential. -/
theorem metzler_peripheral [Nonempty ι] (A : Matrix ι ι ℝ) (hA : ∀ i j, i ≠ j → 0 ≤ A i j) :
    let M := Complex.ofRealHom.mapMatrix A
    ∃ s : ℝ, IsLUB (Complex.re '' spectrum ℂ M) s ∧ {z ∈ spectrum ℂ M | z.re=s} = {(s:ℂ)} ∧
      ∀ t : ℝ, 0 < t →
        let U := NormedSpace.exp ((t:ℂ) • M)
        {w ∈ spectrum ℂ U | (‖w‖₊:ℝ≥0∞) = spectralRadius ℂ U} = {(Real.exp (t*s):ℂ)} := by
  let M := Complex.ofRealHom.mapMatrix A
  obtain ⟨c, _, hB⟩ := exists_nonnegative_shift_of_offdiagonal A hA
  let B := Complex.ofRealHom.mapMatrix (A + c • 1)
  have hshift : B = algebraMap ℂ _ (c:ℂ) + M := by
    ext i j
    change ((A i j + c * (1 : Matrix ι ι ℝ) i j : ℝ):ℂ) = _
    rw [Algebra.algebraMap_eq_smul_one]
    by_cases h : i = j <;> simp [Matrix.one_apply, h, M, add_comm]
  have hmem {z : ℂ} : z + (c:ℂ) ∈ spectrum ℂ B ↔ z ∈ spectrum ℂ M := by
    rw [hshift, spectrum.add_mem_add_iff]
  let r := (spectralRadius ℂ B).toReal
  obtain ⟨q,hq,hqr⟩ := spectrum.exists_nnnorm_eq_spectralRadius B
  have hqr' : r = ‖q‖ := by simp [r, ← hqr]
  have hr : (r:ℂ) ∈ spectrum ℂ B := real_spectralRadius_mem_of_dominated_power_sums B
    (matrix_geometric_sum_domination (A + c • 1) hB)
  have hmax {z : ℂ} (hz : z ∈ spectrum ℂ M) : ‖z+(c:ℂ)‖ ≤ r := by
    rw [hqr']
    exact (spectralRadius_eq_iff_maximal_norm hq).mp hqr _ (hmem.mpr hz)
  have hrs : ((r-c:ℝ):ℂ) ∈ spectrum ℂ M := hmem.mp (by simpa using hr)
  have hle {z : ℂ} (hz : z ∈ spectrum ℂ M) : z.re ≤ r-c := by
    have ht := (Complex.re_le_norm (z+(c:ℂ))).trans (hmax hz)
    simpa [le_sub_iff_add_le] using ht
  have hs : IsLUB (Complex.re '' spectrum ℂ M) (r-c) :=
    ⟨fun _ ⟨z,hz,h⟩ => h ▸ hle hz, fun _ h => h ⟨((r-c:ℝ):ℂ), hrs, rfl⟩⟩
  have hedge : {z ∈ spectrum ℂ M | z.re = r-c} = {((r-c:ℝ):ℂ)} := by
    ext z
    constructor
    · rintro ⟨hz,he⟩
      change z = _
      apply Complex.ext he
      have hsq := Complex.sq_norm (z+(c:ℂ))
      rw [Complex.normSq_apply] at hsq
      simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero] at hsq
      have hn := hmax hz
      change z.im = 0
      nlinarith [sq_nonneg z.im, norm_nonneg (z+(c:ℂ))]
    · rintro rfl
      exact ⟨hrs,rfl⟩
  refine ⟨r-c,hs,hedge,fun t ht => ?_⟩
  dsimp only
  rw [← peripheral_spectrum_exp M hs hrs hedge ht]
  ext w
  exact and_congr_right fun hw => spectralRadius_eq_iff_maximal_norm hw

end Matrices

end
end CyclicityPalo
