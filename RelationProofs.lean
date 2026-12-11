module

public import PaperDefinitions
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Resolvents of possibly multivalued complex linear relations. -/

namespace CyclicityPalo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The inverse graph of the shifted relation is the graph of the bounded operator R. -/
def relationPencil (z w : ℂ) (R : E →L[ℂ] E) : E →L[ℂ] E :=
  1 + (z - w) • R

@[simp] theorem relationPencil_apply (z w : ℂ) (R : E →L[ℂ] E) (x : E) :
    relationPencil z w R x = x + (z - w) • R x := rfl

variable {A : Submodule ℂ (E × E)} {z w : ℂ} {R S : E →L[ℂ] E}

theorem IsResolvent.graph_param (hR : IsResolvent A w R) (v : E) :
    (R v, w • R v - v) ∈ A :=
  (hR _ _).mpr (by simp)

theorem IsResolvent.unique (hR : IsResolvent A w R) (hS : IsResolvent A w S) :
    R = S := by
  ext v
  simpa using ((hS _ _).mp (hR.graph_param v)).symm

theorem IsResolvent.transport (hR : IsResolvent A w R) (hS : IsResolvent A z S) (v : E) :
    S (relationPencil z w R v) = R v := by
  have h : z • R v - (w • R v - v) = relationPencil z w R v := by
    rw [relationPencil_apply]
    module
  simpa only [h] using (hS _ _).mp (hR.graph_param v)

/-- A fixed vector of one resolvent is an eigenvector of every other resolvent. -/
theorem IsResolvent.common_eigenvector (hR : IsResolvent A w R) (hS : IsResolvent A z S)
    {v : E} (hv : R v = v) (hne : 1 + (z - w) ≠ 0) :
    S v = (1 + (z - w))⁻¹ • v := by
  have h := hR.transport hS v
  have hp : relationPencil z w R v = (1 + (z - w)) • v := by
    rw [relationPencil_apply, hv, add_smul, one_smul]
  rw [hp, map_smul, hv] at h
  simpa [smul_smul, hne] using congrArg (fun x : E => (1 + (z - w))⁻¹ • x) h

theorem relation_resolvent_identity (hR : IsResolvent A w R) (hS : IsResolvent A z S) :
    S - R = (w - z) • (S * R) := by
  ext v
  change S v - R v = (w - z) • S (R v)
  have h := hR.transport hS v
  simp only [relationPencil_apply, map_add, map_smul] at h
  calc
    S v - R v = S v - (S v + (z - w) • S (R v)) := congrArg (S v - ·) h.symm
    _ = _ := by module

theorem IsResolvent.pencil_left_inverse (hR : IsResolvent A w R) (hS : IsResolvent A z S) :
    relationPencil w z S * relationPencil z w R = 1 := by
  ext v
  change relationPencil w z S (relationPencil z w R v) = v
  rw [relationPencil_apply, hR.transport hS, relationPencil_apply]
  module

theorem IsResolvent.commute (hR : IsResolvent A w R) (hS : IsResolvent A z S) :
    Commute R S := by
  by_cases hwz : w = z
  · subst z
    rw [hR.unique hS]
  have heq : (w - z) • (S * R) = (w - z) • (R * S) := by
    calc
      _ = S - R := (relation_resolvent_identity hR hS).symm
      _ = -(R - S) := (neg_sub _ _).symm
      _ = -((z - w) • (R * S)) := congrArg Neg.neg (relation_resolvent_identity hS hR)
      _ = _ := by rw [← neg_smul, neg_sub]
  have hc := congrArg ((w - z)⁻¹ • ·) heq
  simpa [Commute, SemiconjBy, smul_smul, sub_ne_zero.mpr hwz] using hc.symm

private theorem inv_val_apply (u : (E →L[ℂ] E)ˣ) (x : E) :
    (↑(u⁻¹) : E →L[ℂ] E) ((u : E →L[ℂ] E) x) = x :=
  congrArg (fun T : E →L[ℂ] E => T x) u.inv_val

private theorem val_inv_apply (u : (E →L[ℂ] E)ˣ) (x : E) :
    (u : E →L[ℂ] E) ((↑(u⁻¹) : E →L[ℂ] E) x) = x :=
  congrArg (fun T : E →L[ℂ] E => T x) u.val_inv

theorem IsResolvent.eq_mul_inv (hR : IsResolvent A w R) (hS : IsResolvent A z S)
    {u : (E →L[ℂ] E)ˣ} (hu : (u : E →L[ℂ] E) = relationPencil z w R) :
    S = R * (↑(u⁻¹) : E →L[ℂ] E) := by
  ext x
  change S x = R ((↑(u⁻¹) : E →L[ℂ] E) x)
  have h := hR.transport hS ((↑(u⁻¹) : E →L[ℂ] E) x)
  rwa [← hu, val_inv_apply] at h

theorem relation_resolvent_factorization (hR : IsResolvent A w R) :
    z ∈ relationResolventSet A ↔ IsUnit (relationPencil z w R) := by
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨⟨_, relationPencil w z S, hS.pencil_left_inverse hR, hR.pencil_left_inverse hS⟩, rfl⟩
  · rintro ⟨u, hu⟩
    refine ⟨R * (↑(u⁻¹) : E →L[ℂ] E), ?_⟩
    intro x y
    change (x, y) ∈ A ↔ R ((↑(u⁻¹) : E →L[ℂ] E) (z • x - y)) = x
    constructor
    · intro h
      have hRx := (hR _ _).mp h
      have hcoord : (u : E →L[ℂ] E) (w • x - y) = z • x - y := by
        rw [hu, relationPencil_apply, hRx]
        module
      rw [← hcoord, inv_val_apply]
      exact hRx
    · intro hRx
      let t := (↑(u⁻¹) : E →L[ℂ] E) (z • x - y)
      change R t = x at hRx
      have hcoord : t + (z - w) • x = z • x - y := by
        calc
          _ = relationPencil z w R t := by rw [relationPencil_apply, hRx]
          _ = z • x - y := by rw [← hu]; exact val_inv_apply u _
      have ht : t = w • x - y := by
        calc
          t = (t + (z - w) • x) - (z - w) • x := by abel
          _ = w • x - y := by rw [hcoord]; module
      exact (hR _ _).mpr (ht ▸ hRx)

/-- Nonzero points of the bounded resolvent spectrum correspond to the relation spectrum. -/
theorem relation_resolvent_spectral_mapping (hR : IsResolvent A w R) {μ : ℂ} (hμ : μ ≠ 0) :
    μ ∈ spectrum ℂ R ↔ w - μ⁻¹ ∈ relationSpectrum A := by
  have hfac : algebraMap ℂ (E →L[ℂ] E) μ - R =
      μ • relationPencil (w - μ⁻¹) w R := by
    rw [Algebra.algebraMap_eq_smul_one, relationPencil, smul_add, smul_smul]
    simp [sub_eq_add_neg, add_comm, add_left_comm, hμ]
  have hc : IsUnit (algebraMap ℂ (E →L[ℂ] E) μ) :=
    (isUnit_iff_ne_zero.mpr hμ).map (algebraMap ℂ (E →L[ℂ] E))
  rw [spectrum.mem_iff, hfac, Algebra.smul_def]
  change ¬ IsUnit _ ↔ ¬ (w - μ⁻¹ ∈ relationResolventSet A)
  rw [relation_resolvent_factorization hR, hc.mul_left_iff]

/-- On a Banach space the parameter-dependent pencil has an open set of units. -/
theorem isOpen_relationResolventSet [CompleteSpace E] (A : Submodule ℂ (E × E)) :
    IsOpen (relationResolventSet A) := by
  by_cases hn : (relationResolventSet A).Nonempty
  · obtain ⟨w, R, hR⟩ := hn
    have hset : relationResolventSet A =
        (fun z : ℂ => relationPencil z w R) ⁻¹' {L | IsUnit L} :=
      Set.ext fun _ => relation_resolvent_factorization hR
    have hc : Continuous (fun z : ℂ => relationPencil z w R) :=
      continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
    rw [hset]
    exact (Units.isOpen (R := E →L[ℂ] E)).preimage hc
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    exact isOpen_empty

theorem isClosed_relationSpectrum [CompleteSpace E] (A : Submodule ℂ (E × E)) :
    IsClosed (relationSpectrum A) :=
  (isOpen_relationResolventSet A).isClosed_compl

/-- The graph of the translated relation A − sI. -/
def relationShift (A : Submodule ℂ (E × E)) (s : ℂ) : Submodule ℂ (E × E) :=
  A.comap ((LinearMap.fst ℂ E E).prod ((LinearMap.snd ℂ E E) + s • LinearMap.fst ℂ E E))

@[simp] theorem mem_relationShift {s : ℂ} {x y : E} :
    (x, y) ∈ relationShift A s ↔ (x, y + s • x) ∈ A := Iff.rfl

theorem isResolvent_relationShift_iff {s : ℂ} :
    IsResolvent (relationShift A s) z R ↔ IsResolvent A (z + s) R := by
  constructor
  · intro h x y
    have hh := h x (y - s • x)
    rw [mem_relationShift, sub_add_cancel] at hh
    have hv : z • x - (y - s • x) = (z + s) • x - y := by module
    rwa [hv] at hh
  · intro h x y
    rw [mem_relationShift]
    have hh := h x (y + s • x)
    have hv : (z + s) • x - (y + s • x) = z • x - y := by module
    rwa [hv] at hh

theorem relationSpectrum_shift_iff {s : ℂ} :
    z ∈ relationSpectrum (relationShift A s) ↔ z + s ∈ relationSpectrum A := by
  change (¬ ∃ R, IsResolvent (relationShift A s) z R) ↔ ¬ ∃ R, IsResolvent A (z + s) R
  simp only [isResolvent_relationShift_iff]

/-- In the presence of the positive real resolvent ray, each positive real spectral
value of R(a) is at most 1/a. Applying this to a positive operator's real peripheral
value is the first radius estimate in the normalization argument. -/
theorem real_resolvent_spectral_value_le_inv
    (haxis : ∀ t : ℝ, 0 < t → (t : ℂ) ∈ relationResolventSet A)
    {a r : ℝ} (ha : 0 < a) (hR : IsResolvent A (a : ℂ) R)
    (hrσ : (r : ℂ) ∈ spectrum ℂ R) : r ≤ a⁻¹ := by
  by_contra! h
  have hr : 0 < r := (inv_pos.mpr ha).trans h
  have hprod : 1 < r * a := (div_lt_iff₀ ha).mp (by simpa [one_div] using h)
  have hpos : 0 < a - r⁻¹ := by
    apply sub_pos.mpr
    rw [← one_div, div_lt_iff₀ hr]
    simpa [mul_comm] using hprod
  have hσ := (relation_resolvent_spectral_mapping hR (Complex.ofReal_ne_zero.mpr hr.ne')).mp hrσ
  exact hσ (by simpa using haxis (a - r⁻¹) hpos)

/-- The disks centered at real a > 0 of radius a cover the open right half-plane. -/
theorem exists_pos_disk_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    ∃ a : ℝ, 0 < a ∧ ‖(a : ℂ) - z‖ < a := by
  let a := (z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.re)
  have hden : 0 < 2 * z.re := by linarith
  have ha : 0 < a := div_pos (by positivity) hden
  have hmul : a * (2 * z.re) = z.re ^ 2 + z.im ^ 2 + 1 :=
    div_mul_cancel₀ _ hden.ne'
  refine ⟨a, ha, (sq_lt_sq₀ (norm_nonneg _) ha.le).mp ?_⟩
  have hsq := Complex.sq_norm_sub_sq_re ((a : ℂ) - z)
  simp at hsq
  nlinarith

/-- The normalization argument after the real peripheral spectral value is known.
The hypothesis records precisely that property of each bounded positive resolvent. -/
theorem right_halfPlane_subset_relationResolventSet
    (haxis : ∀ a : ℝ, 0 < a → ∃ R : E →L[ℂ] E, IsResolvent A (a : ℂ) R ∧
      ∃ r : ℝ, (r : ℂ) ∈ spectrum ℂ R ∧ ∀ μ ∈ spectrum ℂ R, ‖μ‖ ≤ r)
    {z : ℂ} (hz : 0 < z.re) : z ∈ relationResolventSet A := by
  obtain ⟨a, ha, hgeom⟩ := exists_pos_disk_of_re_pos hz
  obtain ⟨R, hR, r, hrσ, hrad⟩ := haxis a ha
  have hpos : ∀ t : ℝ, 0 < t → (t : ℂ) ∈ relationResolventSet A := by
    intro t ht
    obtain ⟨S, hS, _⟩ := haxis t ht
    exact ⟨S, hS⟩
  have hr := real_resolvent_spectral_value_le_inv hpos ha hR hrσ
  by_contra hspec
  have hzσ : z ∈ relationSpectrum A := hspec
  have hne : (a : ℂ) - z ≠ 0 := by
    intro heq
    exact hspec (sub_eq_zero.mp heq ▸ hpos a ha)
  have hin : ((a : ℂ) - z)⁻¹ ∈ spectrum ℂ R :=
    (relation_resolvent_spectral_mapping hR (inv_ne_zero hne)).mpr (by simpa using hzσ)
  have hle := (hrad _ hin).trans hr
  rw [norm_inv] at hle
  apply (not_lt_of_ge hle)
  simpa [one_div] using one_div_lt_one_div_of_lt (norm_pos_iff.mpr hne) hgeom

/-- The shifted form of the spectral target used in the proof of cyclicity. -/
theorem one_mem_resolvent_spectrum_iff {t : ℂ} (hR : IsResolvent A (1 + t) R) :
    1 ∈ spectrum ℂ R ↔ t ∈ relationSpectrum A := by
  simpa [add_comm] using relation_resolvent_spectral_mapping hR (μ := 1) one_ne_zero

/-- Transfer the bounded-operator target through a unital algebra homomorphism. -/
theorem mem_relationSpectrum_of_one_mem_image_spectrum
    {B : Type*} [Ring B] [Algebra ℂ B] (φ : (E →L[ℂ] E) →ₐ[ℂ] B)
    {t : ℂ} (hR : IsResolvent A (1 + t) R) (h : 1 ∈ spectrum ℂ (φ R)) :
    t ∈ relationSpectrum A :=
  (one_mem_resolvent_spectrum_iff hR).mp (AlgHom.spectrum_apply_subset φ R h)


section Radius

variable {B : Type*} [NormedRing B] [NormOneClass B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- At every regular point the inverse norm controls the distance to every spectral point. -/
theorem inverse_resolvent_norm_le_distance {T : B} {z p : ℂ}
    (hz : z ∈ resolventSet ℂ T) (hp : p ∈ spectrum ℂ T) :
    ‖resolvent T z‖⁻¹ ≤ ‖p - z‖ := by
  by_contra! h
  have hd : (algebraMap ℂ B p - T) - (hz.unit : B) = algebraMap ℂ B (p - z) := by
    rw [hz.unit_spec, map_sub]
    abel
  have hsmall : ‖(algebraMap ℂ B p - T) - (hz.unit : B)‖ < ‖(↑hz.unit⁻¹ : B)‖⁻¹ := by
    rw [hd, norm_algebraMap']
    simpa [spectrum.resolvent_eq hz] using h
  exact (spectrum.mem_iff.mp hp) (hz.unit.ofNearby _ hsmall).isUnit

/-- Resolvent norm domination along every outward ray implies that the real radius
is spectral. For a positive operator, the domination hypothesis is the separate
order estimate obtained by applying the lattice modulus to its Neumann series. -/
theorem real_peripheral_value_of_resolvent_domination [Nontrivial B] {T : B} {p : ℂ}
    (hpσ : p ∈ spectrum ℂ T) (hmax : ∀ q ∈ spectrum ℂ T, ‖q‖ ≤ ‖p‖)
    (hdom : ∀ z : ℂ, ‖p‖ < ‖z‖ → ‖resolvent T z‖ ≤ ‖resolvent T (‖z‖ : ℂ)‖) :
    (‖p‖ : ℂ) ∈ spectrum ℂ T := by
  by_cases hp : p = 0
  · simpa [hp] using hpσ
  have hp0 : 0 < ‖p‖ := norm_pos_iff.mpr hp
  by_contra hreal
  have hreg : (‖p‖ : ℂ) ∈ resolventSet ℂ T := Classical.not_not.mp hreal
  have hc : ContinuousAt (fun t : ℂ => ‖resolvent T t‖) (‖p‖ : ℂ) :=
    (spectrum.hasDerivAt_resolvent_const_left hreg).continuousAt.norm
  let M := ‖resolvent T (‖p‖ : ℂ)‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  obtain ⟨ε, hε, hbound⟩ := exists_between (lt_min hδ (inv_pos.mpr hM))
  let t := 1 + ε / ‖p‖
  let z := t • p
  have ht : 0 < t := by dsimp [t]; positivity
  have hsize : ‖z‖ = ‖p‖ + ε := by
    change ‖t • p‖ = ‖p‖ + ε
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    dsimp [t]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hp0.ne']
  have hz : ‖p‖ < ‖z‖ := by rw [hsize]; linarith
  have hzreg : z ∈ resolventSet ℂ T := by
    by_contra hn
    exact (hmax z hn).not_gt hz
  have hsep : ‖p - z‖ = ε := by
    have hs : p - z = -((ε / ‖p‖) • p) := by
      change p - (1 + ε / ‖p‖) • p = -((ε / ‖p‖) • p)
      rw [add_smul, one_smul]
      abel
    rw [hs, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε hp0),
      div_mul_cancel₀ _ hp0.ne']
  have hdist : dist (‖z‖ : ℂ) (‖p‖ : ℂ) < δ := by
    rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq, hsize, add_sub_cancel_left, abs_of_pos hε]
    exact hbound.trans_le (min_le_left _ _)
  have hnear' := (abs_lt.mp (hnear hdist)).2
  have hup : ‖resolvent T z‖ ≤ M := by
    apply (hdom z hz).trans
    dsimp [M]
    linarith
  have hrpos : 0 < ‖resolvent T z‖ := norm_pos_iff.mpr ((spectrum.isUnit_resolvent.mp hzreg).ne_zero)
  have hlow := inverse_resolvent_norm_le_distance hzreg hpσ
  rw [hsep, ← one_div, div_le_iff₀ hrpos] at hlow
  have hlt : ε * M < 1 := (lt_div_iff₀ hM).mp
    (by simpa [one_div] using hbound.trans_le (min_le_right _ _))
  exact hlt.not_ge (hlow.trans (mul_le_mul_of_nonneg_left hup hε.le))

end Radius

open scoped NNReal ENNReal

section NeumannSeries

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- The operator Neumann series converges throughout the disk determined by
the spectral radius, even if the operator norm gives a smaller disk. -/
theorem hasSum_inverse_one_sub_smul_of_lt_inverse_radius (T : B) {u : ℂ}
    (hu : (‖u‖₊ : ℝ≥0∞) < (spectralRadius ℂ T)⁻¹) :
    HasSum (fun n : ℕ => u ^ n • T ^ n) (Ring.inverse (1 - u • T)) := by
  obtain ⟨r, hur, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hu
  have hr0 : 0 < r := ENNReal.coe_pos.mp (lt_of_le_of_lt (by positivity) hur)
  have he := (spectrum.hasFPowerSeriesOnBall_inverse_one_sub_smul ℂ T).exchange_radius
    ((spectrum.differentiableOn_inverse_one_sub_smul hr).hasFPowerSeriesOnBall hr0)
  simpa using he.hasSum (mem_eball_zero_iff.mpr hur)

theorem inverse_norm_domination_of_power_sums {T : B} {u : ℂ}
    (hu : (‖u‖₊ : ℝ≥0∞) < (spectralRadius ℂ T)⁻¹)
    (hdom : ∀ n : ℕ, ‖∑ k ∈ Finset.range n, u ^ k • T ^ k‖ ≤
      ‖∑ k ∈ Finset.range n, (‖u‖ : ℂ) ^ k • T ^ k‖) :
    ‖Ring.inverse (1 - u • T)‖ ≤ ‖Ring.inverse (1 - (‖u‖ : ℂ) • T)‖ := by
  have hv : (‖(‖u‖ : ℂ)‖₊ : ℝ≥0∞) < (spectralRadius ℂ T)⁻¹ := by simpa using hu
  exact le_of_tendsto_of_tendsto'
    (hasSum_inverse_one_sub_smul_of_lt_inverse_radius T hu).tendsto_sum_nat.norm
    (hasSum_inverse_one_sub_smul_of_lt_inverse_radius T hv).tendsto_sum_nat.norm hdom

omit [CompleteSpace B] in
/-- Multiplying the resolvent by its parameter gives its Neumann-series form. -/
theorem parameter_smul_resolvent_eq_inverse {z : ℂ} (hz : z ≠ 0) (T : B) :
    z • resolvent T z = Ring.inverse (1 - z⁻¹ • T) := by
  simpa [Units.smul_def, resolvent] using
    (spectrum.units_smul_resolvent_self (a := T) (r := Units.mk0 z hz))

/-- If complex geometric polynomials in T are norm dominated by the same
polynomials with positive coefficients, the real spectral radius is spectral. -/
theorem real_spectralRadius_mem_of_dominated_power_sums [NormOneClass B] [Nontrivial B] (T : B)
    (hdom : ∀ (u : ℂ) (n : ℕ), ‖∑ k ∈ Finset.range n, u ^ k • T ^ k‖ ≤
      ‖∑ k ∈ Finset.range n, (‖u‖ : ℂ) ^ k • T ^ k‖) :
    ((spectralRadius ℂ T).toReal : ℂ) ∈ spectrum ℂ T := by
  obtain ⟨p, hp, hpr⟩ := spectrum.exists_nnnorm_eq_spectralRadius T
  have hmax : ∀ q ∈ spectrum ℂ T, ‖q‖ ≤ ‖p‖ := by
    intro q hq
    have hh : (‖q‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ T := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup_of_le q (le_iSup_of_le hq le_rfl)
    rw [← hpr] at hh
    exact_mod_cast hh
  rw [← hpr]
  simp only [ENNReal.coe_toReal, coe_nnnorm]
  apply real_peripheral_value_of_resolvent_domination hp hmax
  intro z hz
  have hz0 : 0 < ‖z‖ := (norm_nonneg p).trans_lt hz
  have hzr : z ≠ 0 := norm_pos_iff.mp hz0
  have hun : (‖z⁻¹‖₊ : ℝ≥0∞) < (spectralRadius ℂ T)⁻¹ := by
    rw [← hpr, nnnorm_inv, ENNReal.coe_inv (nnnorm_ne_zero_iff.mpr hzr), ENNReal.inv_lt_inv]
    exact_mod_cast hz
  have hh := inverse_norm_domination_of_power_sums hun (hdom z⁻¹)
  have he : (‖z⁻¹‖ : ℂ) = (‖z‖ : ℂ)⁻¹ := by simp
  rw [he, ← parameter_smul_resolvent_eq_inverse hzr,
    ← parameter_smul_resolvent_eq_inverse (Complex.ofReal_ne_zero.mpr hz0.ne'), norm_smul,
    norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0] at hh
  exact le_of_mul_le_mul_left hh hz0

end NeumannSeries

private theorem disk_from_real_peripheral_resolvent
    (hne : (relationSpectrum A).Nonempty) {a r : ℝ} (hR : IsResolvent A (a : ℂ) R)
    (hrσ : (r : ℂ) ∈ spectrum ℂ R) (hmax : ∀ μ ∈ spectrum ℂ R, ‖μ‖ ≤ r) :
    ∃ b : ℝ, (b : ℂ) ∈ relationSpectrum A ∧ b < a ∧
      ∀ z ∈ relationSpectrum A, a - b ≤ ‖(a : ℂ) - z‖ := by
  have inv_spectral (z : ℂ) (hz : z ∈ relationSpectrum A) :
      (a : ℂ) - z ≠ 0 ∧ ((a : ℂ) - z)⁻¹ ∈ spectrum ℂ R := by
    have hn : (a : ℂ) - z ≠ 0 := by
      intro heq
      exact hz (sub_eq_zero.mp heq ▸ (show (a : ℂ) ∈ relationResolventSet A from ⟨R, hR⟩))
    exact ⟨hn, (relation_resolvent_spectral_mapping hR (inv_ne_zero hn)).mpr (by simpa using hz)⟩
  obtain ⟨q, hq⟩ := hne
  obtain ⟨hq0, hqm⟩ := inv_spectral q hq
  have hr : 0 < r := (norm_pos_iff.mpr (inv_ne_zero hq0)).trans_le (hmax _ hqm)
  refine ⟨a - r⁻¹, ?_, by linarith [inv_pos.mpr hr], ?_⟩
  · have hs := (relation_resolvent_spectral_mapping hR (Complex.ofReal_ne_zero.mpr hr.ne')).mp hrσ
    simpa using hs
  · intro z hz
    obtain ⟨h0, hm⟩ := inv_spectral z hz
    have hbound := hmax _ hm
    rw [norm_inv, ← one_div, div_le_iff₀ (norm_pos_iff.mpr h0)] at hbound
    rw [sub_sub_cancel, ← one_div, div_le_iff₀ hr]
    simpa [mul_comm] using hbound

/-- If every real resolvent sufficiently far to the right has a nonnegative real
peripheral value, then the relation's finite spectral bound is itself spectral. -/
theorem spectral_bound_of_real_peripheral_resolvents (hne : (relationSpectrum A).Nonempty)
    {a₀ : ℝ} (haxis : ∀ a : ℝ, a₀ < a → ∃ R : E →L[ℂ] E, IsResolvent A (a : ℂ) R ∧
      ∃ r : ℝ, (r : ℂ) ∈ spectrum ℂ R ∧ ∀ μ ∈ spectrum ℂ R, ‖μ‖ ≤ r) :
    ∃ b : ℝ, IsLUB (Complex.re '' relationSpectrum A) b ∧ (b : ℂ) ∈ relationSpectrum A := by
  have ray (a : ℝ) (ha : a₀ < a) : (a : ℂ) ∈ relationResolventSet A := by
    obtain ⟨R, hR, _⟩ := haxis a ha
    exact ⟨R, hR⟩
  have disk (a : ℝ) (ha : a₀ < a) :
      ∃ b : ℝ, IsGreatest {t : ℝ | (t : ℂ) ∈ relationSpectrum A} b ∧
        ∀ z ∈ relationSpectrum A, a - b ≤ ‖(a : ℂ) - z‖ := by
    obtain ⟨R, hR, r, hrσ, hrad⟩ := haxis a ha
    obtain ⟨b, hb, _, hball⟩ := disk_from_real_peripheral_resolvent hne hR hrσ hrad
    refine ⟨b, ⟨hb, ?_⟩, hball⟩
    intro t ht
    have ht₀ : t ≤ a₀ := le_of_not_gt fun h => ht (ray t h)
    have h := hball (t : ℂ) ht
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h
    linarith
  obtain ⟨b, hb, _⟩ := disk (a₀ + 1) (by linarith)
  have hub : ∀ z ∈ relationSpectrum A, z.re ≤ b := by
    intro z hz
    by_contra! h
    have hre : 0 < (z - (b : ℂ)).re := by simpa using sub_pos.mpr h
    obtain ⟨c, _, hc⟩ := exists_pos_disk_of_re_pos hre
    let a := max (a₀ + 1) (c + b)
    have ha₀ : a₀ < a := (show a₀ < a₀ + 1 by linarith).trans_le (le_max_left _ _)
    have hac : c + b ≤ a := le_max_right _ _
    have hsmall : ‖(a : ℂ) - z‖ < a - b := by
      calc
        ‖(a : ℂ) - z‖ =
            ‖((a - b - c : ℝ) : ℂ) + ((c : ℂ) - (z - (b : ℂ)))‖ := by
              congr 1
              push_cast
              ring
        _ ≤ ‖((a - b - c : ℝ) : ℂ)‖ + ‖(c : ℂ) - (z - (b : ℂ))‖ := norm_add_le _ _
        _ < a - b := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
    obtain ⟨d, hd, hlower⟩ := disk a ha₀
    rw [hb.unique hd] at hsmall
    exact hsmall.not_ge (hlower z hz)
  have hbσ : (b : ℂ) ∈ relationSpectrum A := hb.1
  refine ⟨b, ⟨?_, ?_⟩, hbσ⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hub z hz
  · intro c hc
    exact hc ⟨(b : ℂ), hbσ, rfl⟩

/-- A nonempty relation spectrum forces the underlying space to be nontrivial. -/
theorem nontrivial_of_nonempty_relationSpectrum (hne : (relationSpectrum A).Nonempty) :
    Nontrivial E := by
  rcases subsingleton_or_nontrivial E with h | h
  · have : Subsingleton E := h
    obtain ⟨z, hz⟩ := hne
    exfalso
    apply hz
    refine ⟨0, fun x y => ⟨fun _ => Subsingleton.elim _ _, fun _ => ?_⟩⟩
    simpa only [Subsingleton.elim (x, y) (0 : E × E)] using A.zero_mem
  · exact h

/-- Finite geometric-polynomial domination of the far real resolvents already
implies finiteness and attainment of the relation's spectral bound. -/
theorem spectral_bound_of_dominated_resolvent_power_sums [CompleteSpace E]
    (hne : (relationSpectrum A).Nonempty) {a₀ : ℝ}
    (haxis : ∀ a : ℝ, a₀ < a → ∃ R : E →L[ℂ] E, IsResolvent A (a : ℂ) R ∧
      ∀ (u : ℂ) (n : ℕ), ‖∑ k ∈ Finset.range n, u ^ k • R ^ k‖ ≤
        ‖∑ k ∈ Finset.range n, (‖u‖ : ℂ) ^ k • R ^ k‖) :
    ∃ b : ℝ, IsLUB (Complex.re '' relationSpectrum A) b ∧ (b : ℂ) ∈ relationSpectrum A := by
  have : Nontrivial E := nontrivial_of_nonempty_relationSpectrum hne
  apply spectral_bound_of_real_peripheral_resolvents hne (a₀ := a₀)
  intro a ha
  obtain ⟨R, hR, hpol⟩ := haxis a ha
  obtain ⟨p, _, hpr⟩ := spectrum.exists_nnnorm_eq_spectralRadius R
  refine ⟨R, hR, (spectralRadius ℂ R).toReal, real_spectralRadius_mem_of_dominated_power_sums R hpol, ?_⟩
  intro q hq
  have hqle : (‖q‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ R := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup_of_le q (le_iSup_of_le hq le_rfl)
  rw [← hpr] at hqle ⊢
  simp only [ENNReal.coe_toReal, coe_nnnorm]
  exact_mod_cast hqle


/-- A translated resolvent is the norm-convergent Neumann series in R(w)
whenever the translation stays inside the disk of spectral-radius convergence. -/
theorem IsResolvent.hasSum_translate [CompleteSpace E] {S : E →L[ℂ] E} {z w : ℂ}
    (hR : IsResolvent A w R) (hS : IsResolvent A z S)
    (hrad : (‖w - z‖₊ : ℝ≥0∞) < (spectralRadius ℂ R)⁻¹) :
    HasSum (fun n : ℕ => (w - z) ^ n • R ^ (n + 1)) S := by
  have hu := (relation_resolvent_factorization hR).mp (show z ∈ relationResolventSet A from ⟨S, hS⟩)
  have heq : S = R * Ring.inverse (relationPencil z w R) := by
    rw [← hu.unit_spec, Ring.inverse_unit]
    exact hR.eq_mul_inv hS hu.unit_spec
  have hp : relationPencil z w R = 1 - (w - z) • R := by
    rw [relationPencil, sub_eq_add_neg (1 : E →L[ℂ] E), ← neg_smul, neg_sub]
  rw [heq, hp]
  simpa only [mul_smul_comm, ← pow_succ'] using
    (hasSum_inverse_one_sub_smul_of_lt_inverse_radius R hrad).mul_left R


/-- For real b < t < a, the Neumann expansion has nonnegative coefficients
if b bounds the spectral real parts and the bounded resolvent at a has real spectral radius. -/
theorem hasSum_real_resolvent_above_bound [CompleteSpace E] [Nontrivial E] {a b t : ℝ}
    (hbound : ∀ z ∈ relationSpectrum A, z.re ≤ b) (ht : b < t) (ha : t < a)
    (hR : IsResolvent A (a : ℂ) R)
    (hreal : ((spectralRadius ℂ R).toReal : ℂ) ∈ spectrum ℂ R) :
    ∃ S : E →L[ℂ] E, IsResolvent A (t : ℂ) S ∧
      HasSum (fun n : ℕ => ((a : ℂ) - (t : ℂ)) ^ n • R ^ (n + 1)) S := by
  have htreg : (t : ℂ) ∈ relationResolventSet A := by
    by_contra htσ
    exact ht.not_ge (hbound (t : ℂ) htσ)
  obtain ⟨S, hS⟩ := htreg
  refine ⟨S, hS, hR.hasSum_translate hS ?_⟩
  obtain ⟨p, _, hpr⟩ := spectrum.exists_nnnorm_eq_spectralRadius R
  rw [← hpr] at hreal ⊢
  simp only [ENNReal.coe_toReal, coe_nnnorm] at hreal
  by_cases hp : p = 0
  · simp [hp]
  have hp0 := norm_pos_iff.mpr hp
  have hs := (relation_resolvent_spectral_mapping hR (Complex.ofReal_ne_zero.mpr hp0.ne')).mp hreal
  have hpoint : (a - ‖p‖⁻¹ : ℝ) ≤ b := by
    simpa using hbound _ hs
  have hgap : a - t < ‖p‖⁻¹ := by linarith
  rw [← ENNReal.coe_inv (nnnorm_ne_zero_iff.mpr hp), ENNReal.coe_lt_coe]
  change ‖(a : ℂ) - (t : ℂ)‖ < (‖p‖₊⁻¹ : ℝ≥0)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ha)]
  exact hgap


/-- A nonnegative Neumann expansion of a cone-preserving operator still preserves
the cone. This applies to any closed additive cone in the complex Banach space. -/
theorem mapsTo_cone_of_hasSum_real_powers (C : AddSubmonoid E) (hclosed : IsClosed (C : Set E))
    (hscale : ∀ (c : ℝ), 0 ≤ c → ∀ x ∈ C, (c : ℂ) • x ∈ C)
    (hpres : Set.MapsTo R C C) {c : ℝ} (hc : 0 ≤ c)
    (hseries : HasSum (fun n : ℕ => (c : ℂ) ^ n • R ^ (n + 1)) S) :
    Set.MapsTo S C C := by
  have hp (n : ℕ) : Set.MapsTo (R ^ n : E →L[ℂ] E) C C := by
    induction n with
    | zero => intro x hx; exact hx
    | succ n ih =>
      rw [pow_succ']
      exact hpres.comp ih
  intro x hx
  have hlim := (ContinuousLinearMap.apply ℂ E x).continuous.continuousAt.tendsto.comp hseries.tendsto_sum_nat
  apply hclosed.mem_of_tendsto hlim
  apply Filter.Eventually.of_forall
  intro n
  change (∑ k ∈ Finset.range n, (c : ℂ) ^ k • R ^ (k + 1)) x ∈ C
  rw [sum_apply]
  apply C.sum_mem
  intro k _
  change (c : ℂ) ^ k • (R ^ (k + 1)) x ∈ C
  rw [← Complex.ofReal_pow]
  exact hscale _ (pow_nonneg hc k) _ (hp _ hx)



/-- The order-independent normalization argument. The only lattice-specific
input is domination of the finite geometric sums of each far real resolvent. -/
theorem normalization_of_dominated_cone_resolvents [CompleteSpace E]
    (C : AddSubmonoid E) (hclosed : IsClosed (C : Set E))
    (hscale : ∀ (c : ℝ), 0 ≤ c → ∀ x ∈ C, (c : ℂ) • x ∈ C)
    (hne : (relationSpectrum A).Nonempty) {a₀ : ℝ}
    (haxis : ∀ a : ℝ, a₀ < a → ∃ R : E →L[ℂ] E, IsResolvent A (a : ℂ) R ∧
      Set.MapsTo R C C ∧ ∀ (u : ℂ) (n : ℕ), ‖∑ k ∈ Finset.range n, u ^ k • R ^ k‖ ≤
        ‖∑ k ∈ Finset.range n, (‖u‖ : ℂ) ^ k • R ^ k‖) :
    ∃ b : ℝ, IsLUB (Complex.re '' relationSpectrum A) b ∧ (b : ℂ) ∈ relationSpectrum A ∧
      ∀ t : ℝ, b < t → ∃ S : E →L[ℂ] E, IsResolvent A (t : ℂ) S ∧ Set.MapsTo S C C := by
  have : Nontrivial E := nontrivial_of_nonempty_relationSpectrum hne
  obtain ⟨b, hb, hbσ⟩ := spectral_bound_of_dominated_resolvent_power_sums hne (a₀ := a₀)
    (fun a ha => by
      obtain ⟨R, hR, _, hpol⟩ := haxis a ha
      exact ⟨R, hR, hpol⟩)
  refine ⟨b, hb, hbσ, ?_⟩
  intro t ht
  let a := max t a₀ + 1
  have hta : t < a := (le_max_left t a₀).trans_lt (by dsimp [a]; linarith)
  have ha₀ : a₀ < a := (le_max_right t a₀).trans_lt (by dsimp [a]; linarith)
  obtain ⟨R, hR, hC, hpol⟩ := haxis a ha₀
  have htop := real_spectralRadius_mem_of_dominated_power_sums R hpol
  obtain ⟨S, hS, hsum⟩ := hasSum_real_resolvent_above_bound
    (fun z hz => hb.1 ⟨z, hz, rfl⟩) ht hta hR htop
  refine ⟨S, hS, mapsTo_cone_of_hasSum_real_powers C hclosed hscale hC (sub_nonneg.mpr hta.le) ?_⟩
  simpa using hsum

end CyclicityPalo
