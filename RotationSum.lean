module

public import RotationSpectrum
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

namespace CyclicityPalo

open Set

section ProductGraph

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Direct sum of the first relation and a scalar multiple of the second, for nonzero c. -/
noncomputable def scaledProductGraph (A : Submodule ℂ (X × X)) (B : Submodule ℂ (Y × Y))
    (c : ℂ) : Submodule ℂ ((X × Y) × (X × Y)) where
  carrier := {p | (p.1.1,p.2.1) ∈ A ∧ (p.1.2,c⁻¹ • p.2.2) ∈ B}
  zero_mem' := by
    change (0,0) ∈ A ∧ (0,c⁻¹ • (0:Y)) ∈ B
    rw [smul_zero]
    exact ⟨A.zero_mem,B.zero_mem⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨A.add_mem hx hy, by simpa [smul_add] using B.add_mem hx' hy'⟩
  smul_mem' := by
    rintro r x ⟨hx,hx'⟩
    exact ⟨A.smul_mem r hx, by simpa [smul_comm c⁻¹ r] using B.smul_mem r hx'⟩

theorem isResolvent_scaledProductGraph {A : Submodule ℂ (X × X)} {B : Submodule ℂ (Y × Y)}
    {z c : ℂ} {R : X →L[ℂ] X} {S : Y →L[ℂ] Y} (hR : IsResolvent A z R)
    (hS : IsResolvent B (c⁻¹*z) S) :
    IsResolvent (scaledProductGraph A B c) z (R.prodMap (c⁻¹ • S)) := by
  rintro ⟨x,u⟩ ⟨y,v⟩
  change ((x,y) ∈ A ∧ (u,c⁻¹ • v) ∈ B) ↔ (R (z • x-y), c⁻¹ • S (z • u-v)) = (x,u)
  rw [hR, hS, Prod.mk.injEq, ← S.map_smul, smul_sub, smul_smul]

end ProductGraph

private theorem rescale_derivative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} {y : X} {c : ℝ} (hc : 0 < c) :
    HasDerivWithinAt f (c⁻¹ • y) (Ici 0) 0 ↔
      HasDerivWithinAt (fun t => f (c*t)) y (Ici 0) 0 := by
  have forward (g : ℝ → X) (v : X) (d : ℝ) (hd : 0 ≤ d)
      (hg : HasDerivWithinAt g v (Ici 0) 0) :
      HasDerivWithinAt (fun t => g (d*t)) (d • v) (Ici 0) 0 := by
    have he : HasDerivAt (fun t : ℝ => d*t) d 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_mul d
    exact hg.scomp_of_eq 0 he.hasDerivWithinAt (fun t ht => mul_nonneg hd ht) (by simp)
  constructor
  · intro h
    simpa [smul_smul, hc.ne'] using forward f _ c hc.le h
  · intro h
    simpa [← mul_assoc, hc.ne'] using forward _ y c⁻¹ (inv_nonneg.mpr hc.le) h

abbrev CircleScalarFunctions := C(AngularCircle,ℂ)

/-- Rotation at speed one and rotation at speed √2 on the two summands. -/
noncomputable def rotationSumTime (t : ℝ) :
    (CircleScalarFunctions × CircleScalarFunctions) →L[ℂ] (CircleScalarFunctions × CircleScalarFunctions) :=
  (rotationTime t).prodMap (rotationTime (Real.sqrt 2 * t))

noncomputable def rotationSumGraph :=
  scaledProductGraph (rotationGenerator (G:=ℂ)) (rotationGenerator (G:=ℂ)) (Real.sqrt 2 : ℂ)

theorem rotationSum_isGeneratorGraph : IsGeneratorGraph rotationSumTime rotationSumGraph := by
  rintro ⟨x,u⟩ ⟨y,v⟩
  change ((x,y) ∈ rotationGenerator ∧ (u,(Real.sqrt 2 : ℂ)⁻¹ • v) ∈ rotationGenerator) ↔
    HasDerivWithinAt (fun t : ℝ => (rotationTime t x, rotationTime (Real.sqrt 2*t) u))
      (y,v) (Ici 0) 0
  rw [rotationGenerator_isGeneratorGraph, rotationGenerator_isGeneratorGraph]
  have hcast : ((Real.sqrt 2 : ℝ):ℂ)⁻¹ • v = (Real.sqrt 2 : ℝ)⁻¹ • v := by
    rw [← Complex.ofReal_inv]
    exact IsScalarTower.algebraMap_smul ℂ ((Real.sqrt 2)⁻¹) v
  rw [hcast, rescale_derivative (by positivity : 0 < Real.sqrt 2)]
  constructor
  · rintro ⟨h,h'⟩
    exact h.prodMk h'
  · intro h
    exact ⟨(ContinuousLinearMap.fst ℝ CircleScalarFunctions CircleScalarFunctions).hasFDerivAt.comp_hasDerivWithinAt 0 h,
      (ContinuousLinearMap.snd ℝ CircleScalarFunctions CircleScalarFunctions).hasFDerivAt.comp_hasDerivWithinAt 0 h⟩

def rotationSumOrdinates : Set ℝ :=
  range (fun n : ℤ => (n:ℝ)) ∪ range (fun n : ℤ => Real.sqrt 2 * (n:ℝ))

private theorem rotationMode_one_ne (n : ℤ) : rotationMode n (1:ℂ) ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : CircleScalarFunctions => f 0) h
  simpa [rotationMode, fourier_eval_zero, -fourier_apply] using h0

theorem rotationSum_eigenvector {β : ℝ} (hβ : β ∈ rotationSumOrdinates) :
    ∃ x : CircleScalarFunctions × CircleScalarFunctions, x ≠ 0 ∧
      (x, ((β:ℂ)*Complex.I) • x) ∈ rotationSumGraph := by
  rcases hβ with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · refine ⟨(rotationMode n 1,0), fun h => rotationMode_one_ne n (congrArg Prod.fst h), ?_⟩
    constructor
    · simpa using rotationMode_in_generator n (1:ℂ)
    · change (0, (Real.sqrt 2 : ℂ)⁻¹ • _ • (0 : CircleScalarFunctions)) ∈ rotationGenerator
      simp only [smul_zero]
      exact (rotationGenerator (G:=ℂ)).zero_mem
  · refine ⟨(0,rotationMode n 1), fun h => rotationMode_one_ne n (congrArg Prod.snd h), ?_⟩
    constructor
    · change (0,_ • (0 : CircleScalarFunctions)) ∈ rotationGenerator
      simp only [smul_zero]
      exact (rotationGenerator (G:=ℂ)).zero_mem
    · change (rotationMode n 1, (Real.sqrt 2 : ℂ)⁻¹ • _ • rotationMode n 1) ∈ rotationGenerator
      rw [smul_smul]
      have h : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
      simpa [mul_assoc, h] using rotationMode_in_generator n (1:ℂ)

theorem rotationSum_spectrum :
    relationSpectrum rotationSumGraph = (fun β : ℝ => (β:ℂ)*Complex.I) '' rotationSumOrdinates := by
  ext z
  constructor
  · intro hz
    by_contra h
    let c : ℂ := (Real.sqrt 2 : ℝ)
    have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h₁ : z ∉ relationSpectrum (rotationGenerator (G:=ℂ)) := by
      rw [rotationGenerator_spectrum]
      rintro ⟨n,rfl⟩
      exact h ⟨n,Or.inl ⟨n,rfl⟩,by simp⟩
    have h₂ : c⁻¹*z ∉ relationSpectrum (rotationGenerator (G:=ℂ)) := by
      rw [rotationGenerator_spectrum]
      rintro ⟨n,hn⟩
      apply h
      refine ⟨Real.sqrt 2*(n:ℝ),Or.inr ⟨n,rfl⟩,?_⟩
      have he := congrArg (c * ·) hn
      simpa [c, mul_assoc, ← mul_assoc c c⁻¹, hc] using he
    have hr₁ : z ∈ relationResolventSet (rotationGenerator (G:=ℂ)) := by simpa [relationSpectrum] using h₁
    have hr₂ : c⁻¹*z ∈ relationResolventSet (rotationGenerator (G:=ℂ)) := by simpa [relationSpectrum] using h₂
    obtain ⟨R,hR⟩ := hr₁
    obtain ⟨S,hS⟩ := hr₂
    exact hz ⟨_,isResolvent_scaledProductGraph hR hS⟩
  · rintro ⟨β,hβ,rfl⟩ ⟨R,hR⟩
    obtain ⟨x,hx,he⟩ := rotationSum_eigenvector hβ
    have hh := (hR _ _).mp he
    rw [sub_self,map_zero] at hh
    exact hx hh.symm

theorem rotationSum_spectral_points_are_eigenvalues {z : ℂ} (hz : z ∈ relationSpectrum rotationSumGraph) :
    ∃ x : CircleScalarFunctions × CircleScalarFunctions, x ≠ 0 ∧ (x,z • x) ∈ rotationSumGraph := by
  rw [rotationSum_spectrum] at hz
  obtain ⟨β,hβ,rfl⟩ := hz
  exact rotationSum_eigenvector hβ

/-- Every spectral point is on the boundary line Re z = 0, and the set of its
ordinates is exactly the union of the two integer progressions. -/
theorem rotationSum_boundary :
    IsLUB (Complex.re '' relationSpectrum rotationSumGraph) 0 ∧
      {β : ℝ | (β:ℂ)*Complex.I ∈ relationSpectrum rotationSumGraph} = rotationSumOrdinates := by
  have hzero : (0:ℝ) ∈ rotationSumOrdinates := Or.inl ⟨0,by norm_num⟩
  rw [rotationSum_spectrum]
  constructor
  · constructor
    · rintro _ ⟨_,⟨β,hβ,rfl⟩,rfl⟩
      simp
    · intro x hx
      apply hx
      refine ⟨0,⟨0,hzero,by simp⟩,by simp⟩
  · ext β
    constructor
    · rintro ⟨q,hq,he⟩
      have h := congrArg Complex.im he
      simpa using (show q = β by simpa using h) ▸ hq
    · exact fun h => ⟨β,h,rfl⟩

/-- The two positive ordinates belong individually and their sum belongs to neither progression. -/
theorem rotationSum_not_additive : (1:ℝ) ∈ rotationSumOrdinates ∧
    Real.sqrt 2 ∈ rotationSumOrdinates ∧ (1+Real.sqrt 2) ∉ rotationSumOrdinates := by
  have hs : 1 < Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hs' : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  refine ⟨Or.inl ⟨1,by norm_num⟩,Or.inr ⟨1,by norm_num⟩,?_⟩
  rintro (⟨n,hn⟩ | ⟨n,hn⟩)
  · have hlo : (2:ℝ) < n := by linarith
    have hhi : (n:ℝ) < 3 := by linarith
    have h₁ : 2 < n := by exact_mod_cast hlo
    have h₂ : n < 3 := by exact_mod_cast hhi
    omega
  · by_cases h : n ≤ 1
    · have h' : (n:ℝ) ≤ 1 := by exact_mod_cast h
      nlinarith [mul_le_mul_of_nonneg_left h' (Real.sqrt_nonneg 2)]
    · have h' : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      nlinarith [mul_le_mul_of_nonneg_left h' (Real.sqrt_nonneg 2)]

end CyclicityPalo
