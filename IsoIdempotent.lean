module

public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

open WeakDual Complex Metric
open scoped Real

/-! A Riesz projection for an isolated spectral value. The integral proof also
works when the commutative Banach algebra has a nonzero radical. -/

namespace IsolatedProjection

variable {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
variable {b : B} {R : ℝ}

private lemma map_contour {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (L : B →L[ℂ] F) {f : ℂ → B} (hi : CircleIntegrable f 1 R) :
    L (∮ z in C(1, R), f z) = ∮ z in C(1, R), L (f z) := by
  let _ := NormedSpace.restrictScalars ℝ ℂ B
  let _ := NormedSpace.restrictScalars ℝ ℂ F
  unfold circleIntegral
  rw [← L.intervalIntegral_comp_comm hi.out]
  simp only [map_smul]

private lemma mul_contour (a : B) {f : ℂ → B} (hi : CircleIntegrable f 1 R) :
    a * (∮ z in C(1, R), f z) = ∮ z in C(1, R), a * f z :=
  map_contour (ContinuousLinearMap.mul ℂ B a) hi

omit [CompleteSpace B] in
private lemma left_inv {z : ℂ} (hz : z ∈ resolventSet ℂ b) :
    (algebraMap ℂ B z - b) * resolvent b z = 1 :=
  Ring.mul_inverse_cancel _ (spectrum.mem_resolventSet_iff.mp hz)

omit [CompleteSpace B] in
private lemma identity {z w : ℂ} (hz : z ∈ resolventSet ℂ b)
    (hw : w ∈ resolventSet ℂ b) (hne : z ≠ w) :
    resolvent b w * resolvent b z =
      (z - w)⁻¹ • resolvent b w - (z - w)⁻¹ • resolvent b z := by
  have eq : (z - w) • (resolvent b w * resolvent b z) =
      resolvent b w - resolvent b z := by
    rw [Algebra.smul_def, map_sub]
    calc
      _ = resolvent b w * ((algebraMap ℂ B z - b) * resolvent b z) -
            resolvent b z * ((algebraMap ℂ B w - b) * resolvent b w) := by ring
      _ = _ := by rw [left_inv hz, left_inv hw, mul_one, mul_one]
  rw [← smul_sub, ← eq, inv_smul_smul₀ (sub_ne_zero.mpr hne)]

omit [CompleteSpace B] in
private lemma char_resolvent (χ : characterSpace ℂ B) {z : ℂ}
    (hz : z ∈ resolventSet ℂ b) :
    χ (resolvent b z) = (z - χ b)⁻¹ := by
  have h := congrArg χ (left_inv hz)
  rw [map_mul, map_sub, AlgHomClass.commutes, map_one] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

local notation "τ" => (2 * π * I : ℂ)

private lemma continuous_circle (hcircle : ∀ z ∈ sphere (1 : ℂ) R, z ∈ resolventSet ℂ b) :
    ContinuousOn (resolvent b) (sphere (1 : ℂ) R) :=
  fun z hz => (spectrum.hasDerivAt_resolvent_const_left (hcircle z hz)).continuousAt.continuousWithinAt

/-- Multiplying the resolvent by the complementary contour factor produces
a function extending holomorphically across the center. -/
private lemma regular_part (hR : 0 < R)
    (hcircle : ∀ z ∈ sphere (1 : ℂ) R, z ∈ resolventSet ℂ b)
    {w : ℂ} (hw : w ∈ ball 1 R) (hres : w ∈ resolventSet ℂ b) :
    (τ • (1 : B) - (∮ z in C(1, R), resolvent b z)) * resolvent b w =
      ∮ z in C(1, R), (z - w)⁻¹ • resolvent b z := by
  have hc := continuous_circle hcircle
  have hne : ∀ z ∈ sphere (1 : ℂ) R, z ≠ w := by
    rintro _ hz rfl
    exact (mem_ball.mp hw).ne (mem_sphere.mp hz)
  have hcinv : ContinuousOn (fun z => (z - w)⁻¹) (sphere (1 : ℂ) R) :=
    (continuousOn_id.sub continuousOn_const).inv₀ (fun z hz => sub_ne_zero.mpr (hne z hz))
  have hconst : ContinuousOn (fun _ : ℂ => resolvent b w) (sphere (1 : ℂ) R) := continuousOn_const
  have hcauchy := (differentiableOn_const (c := resolvent b w) (𝕜 := ℂ)
    (s := closedBall (1 : ℂ) R)).circleIntegral_sub_inv_smul hw
  have heq :
      (∮ z in C(1, R), resolvent b w * resolvent b z) =
        ∮ z in C(1, R), (z - w)⁻¹ • resolvent b w - (z - w)⁻¹ • resolvent b z :=
    circleIntegral.integral_congr hR.le fun z hz => identity (hcircle z hz) hres (hne z hz)
  rw [sub_mul, smul_mul_assoc, one_mul, mul_comm _ (resolvent b w),
    mul_contour _ (hc.circleIntegrable hR.le), heq,
    circleIntegral.integral_sub (f := fun z => (z - w)⁻¹ • resolvent b w)
      (g := fun z => (z - w)⁻¹ • resolvent b z) ((hcinv.smul hconst).circleIntegrable hR.le)
      ((hcinv.smul hc).circleIntegrable hR.le), hcauchy, sub_sub_cancel]

private lemma integral_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} (hR : 0 ≤ R)
    (hd : ∀ z ∈ closedBall 1 R, DifferentiableAt ℂ f z) :
    (∮ z in C(1, R), f z) = 0 :=
  Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR Set.countable_empty
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (ball_subset_closedBall hz.1))

/-- The annulus theorem lets us replace one factor by an integral over a
smaller circle, on which the regular part has integral zero. -/
private lemma integral_square (hR : 0 < R)
    (hres : ∀ z : ℂ, 0 < dist z 1 → dist z 1 ≤ R → z ∈ resolventSet ℂ b) :
    let A := ∮ z in C(1, R), resolvent b z
    A * A = τ • A := by
  let A := ∮ z in C(1, R), resolvent b z
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  have houter : ∀ z ∈ sphere (1 : ℂ) R, z ∈ resolventSet ℂ b :=
    fun z hz => hres z (hR.trans_eq (mem_sphere.mp hz).symm) (mem_sphere.mp hz).le
  have hinner : ∀ z ∈ sphere (1 : ℂ) r, z ∈ resolventSet ℂ b :=
    fun z hz => hres z (hr.trans_eq (mem_sphere.mp hz).symm)
      ((mem_sphere.mp hz).le.trans hrR.le)
  have hd : ∀ z ∈ closedBall (1 : ℂ) R \ ball 1 r, DifferentiableAt ℂ (resolvent b) z :=
    fun z hz => (spectrum.hasDerivAt_resolvent_const_left
      (hres z (hr.trans_le (le_of_not_gt (mt mem_ball.mpr hz.2)))
        (mem_closedBall.mp hz.1))).differentiableAt
  have hann : A = ∮ z in C(1, r), resolvent b z :=
    Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hrR.le
      Set.countable_empty (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => hd z ⟨ball_subset_closedBall hz.1.1, fun hz' =>
        hz.1.2 (ball_subset_closedBall hz')⟩)
  let F := fun w : ℂ => ∮ z in C(1, R), (z - w)⁻¹ • resolvent b z
  have hF : ∀ w ∈ closedBall (1 : ℂ) r, DifferentiableAt ℂ F w := by
    intro w hw
    apply (Complex.hasDerivAt_circleIntegral_sub_inv_smul
      ((continuous_circle houter).circleIntegrable hR.le) _).differentiableAt
    rw [abs_of_pos hR]
    exact fun h => ((mem_closedBall.mp hw).trans_lt hrR).ne (mem_sphere.mp h)
  have hvan : (τ • (1 : B) - A) * A = 0 := by
    calc
      _ = (τ • (1 : B) - A) * (∮ w in C(1, r), resolvent b w) := congrArg _ hann
      _ = ∮ w in C(1, r), (τ • (1 : B) - A) * resolvent b w :=
        mul_contour _ ((continuous_circle hinner).circleIntegrable hr.le)
      _ = ∮ w in C(1, r), F w := circleIntegral.integral_congr hr.le fun w hw =>
        regular_part hR houter (mem_ball.mpr ((mem_sphere.mp hw).trans_lt hrR)) (hinner w hw)
      _ = 0 := integral_zero hr.le hF
  rw [sub_mul, smul_mul_assoc, one_mul] at hvan
  exact (sub_eq_zero.mp hvan).symm

private lemma tau_ne_zero : τ ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero

private lemma eval_projection (hR : 0 < R)
    (hcircle : ∀ z ∈ sphere (1 : ℂ) R, z ∈ resolventSet ℂ b)
    (χ : characterSpace ℂ B) (hg : χ b ≠ 1 → R < dist (χ b) 1) :
    χ (τ⁻¹ • (∮ z in C(1, R), resolvent b z)) = if χ b = 1 then 1 else 0 := by
  have hem : χ (∮ z in C(1, R), resolvent b z) = ∮ z in C(1, R), (z - χ b)⁻¹ := by
    refine (map_contour (WeakDual.toStrongDual χ.val)
      ((continuous_circle hcircle).circleIntegrable hR.le)).trans ?_
    exact circleIntegral.integral_congr hR.le fun z hz => char_resolvent χ (hcircle z hz)
  rw [map_smul, hem, smul_eq_mul]
  split
  next h => rw [h, circleIntegral.integral_sub_center_inv _ hR.ne', inv_mul_cancel₀ tau_ne_zero]
  next h =>
    have hd : ∀ z ∈ closedBall (1 : ℂ) R,
        DifferentiableAt ℂ (fun z => (z - χ b)⁻¹) z := by
      intro z hz
      refine (differentiableAt_id.sub_const (χ b)).inv (sub_ne_zero.mpr ?_)
      intro heq
      exact (hg h).not_ge (mem_closedBall.mp (heq ▸ hz))
    rw [integral_zero hR.le hd, mul_zero]

end IsolatedProjection

open IsolatedProjection

/-- The Riesz idempotent at an isolated spectral value 1. If 1 lies outside the
spectrum the same construction still gives the stated character values. -/
theorem exists_isolated_idempotent {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [Nontrivial B] (b : B) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ z ∈ spectrum ℂ b, z ≠ 1 → δ ≤ ‖z - 1‖) :
    ∃ p : B, p * p = p ∧ ∀ χ : WeakDual.characterSpace ℂ B,
      χ p = if χ b = 1 then 1 else 0 := by
  let R := δ / 2
  have hR : 0 < R := half_pos hδ
  have hgap : ∀ z ∈ spectrum ℂ b, z ≠ 1 → R < dist z 1 := by
    intro z hz hne
    rw [dist_eq_norm]
    exact (half_lt_self hδ).trans_le (hsep z hz hne)
  have hres : ∀ z : ℂ, 0 < dist z 1 → dist z 1 ≤ R → z ∈ resolventSet ℂ b := by
    intro z hz hle
    apply spectrum.mem_resolventSet_iff.mpr
    apply spectrum.notMem_iff.mp
    exact fun h => (hgap z h (dist_pos.mp hz)).not_ge hle
  refine ⟨(2 * π * I : ℂ)⁻¹ • (∮ z in C(1, R), resolvent b z), ?_, ?_⟩
  · rw [smul_mul_assoc, mul_smul_comm, integral_square hR hres, inv_smul_smul₀ tau_ne_zero]
  · intro χ
    exact eval_projection hR (fun z hz => hres z
      (hR.trans_eq (mem_sphere.mp hz).symm) (mem_sphere.mp hz).le) χ
      (hgap _ (AlgHom.apply_mem_spectrum χ b))
