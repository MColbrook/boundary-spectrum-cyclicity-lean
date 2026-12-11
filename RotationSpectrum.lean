module

public import RotationProofs

@[expose] public section

namespace CyclicityPalo

open Set AddCircle MeasureTheory

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
  [IsScalarTower ℝ ℂ G] [CompleteSpace G]

noncomputable def rotationDenominator (z : ℂ) := 1 - Complex.exp (-z*((2*Real.pi:ℝ):ℂ))

theorem rotationDenominator_ne_zero {z : ℂ} (hz : z ∉ range (fun n : ℤ => (n:ℂ)*Complex.I)) :
    rotationDenominator z ≠ 0 := by
  intro h
  have he := (sub_eq_zero.mp h).symm
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp he
  apply hz
  refine ⟨-n,?_⟩
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast at hn ⊢
  apply mul_right_cancel₀ (mul_ne_zero (show (2:ℂ) ≠ 0 by norm_num) hpi)
  linear_combination hn

/-- Resolvent of the periodic derivative, expressed through a single period. -/
noncomputable def rotationResolvent (z : ℂ) :
    C(AngularCircle,G) →L[ℂ] C(AngularCircle,G) := (rotationDenominator z)⁻¹ • rotationIntegral z

theorem rotationResolvent_commutes (z : ℂ) (t : ℝ) (f : C(AngularCircle,G)) :
    rotationTime t (rotationResolvent z f) = rotationResolvent z (rotationTime t f) := by
  simp only [rotationResolvent, smul_apply, map_smul, rotationIntegral_commutes]

theorem rotationResolvent_derivative {z : ℂ} (hd : rotationDenominator z ≠ 0) (f : C(AngularCircle,G)) :
    HasDerivAt (fun t => rotationTime t (rotationResolvent z f)) (z • rotationResolvent z f - f) 0 := by
  let d := rotationDenominator z
  have hcoef : d⁻¹ * (Complex.exp (-z*((2*Real.pi:ℝ):ℂ))-1) = -1 := by
    change (rotationDenominator z)⁻¹ * _ = _
    rw [show Complex.exp (-z*((2*Real.pi:ℝ):ℂ))-1 = -(rotationDenominator z) by
      simp only [rotationDenominator, neg_sub]]
    simp [hd]
  have h := (rotationIntegral_derivative z f).const_smul d⁻¹
  have heq : z • rotationResolvent z f - f =
      d⁻¹ • (z • rotationIntegral z f + (Complex.exp (-z*((2*Real.pi:ℝ):ℂ))-1) • f) := by
    rw [smul_add, smul_comm d⁻¹ z, smul_smul d⁻¹ (Complex.exp _ - 1), hcoef, neg_one_smul, ← sub_eq_add_neg]
    rfl
  rw [heq]
  apply h.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun t => (rotationTime t).map_smul _ _)

theorem isResolvent_rotationGenerator {z : ℂ} (hz : z ∉ range (fun n : ℤ => (n:ℂ)*Complex.I)) :
    IsResolvent (rotationGenerator (G:=G)) z (rotationResolvent z) := by
  let R := rotationResolvent (G:=G) z
  have hr (f : C(AngularCircle,G)) := (rotationResolvent_derivative (rotationDenominator_ne_zero hz) f).hasDerivWithinAt (s:=Ici 0)
  intro x y
  rw [rotationGenerator_isGeneratorGraph]
  change _ ↔ R (z • x - y) = x
  constructor
  · intro hx
    have hc := (R.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 hx
    have hcomm : HasDerivWithinAt (fun t => rotationTime t (R x)) (R y) (Ici 0) 0 :=
      hc.congr (fun t _ => rotationResolvent_commutes z t x) (rotationResolvent_commutes z 0 x)
    have he := (hcomm.derivWithin (uniqueDiffOn_Ici (0:ℝ) 0 self_mem_Ici)).symm.trans
      ((hr x).derivWithin (uniqueDiffOn_Ici (0:ℝ) 0 self_mem_Ici))
    rw [map_sub, map_smul, he]
    abel
  · intro hh
    have h := hr (z • x - y)
    change HasDerivWithinAt (fun t => rotationTime t (R _)) (z • R _ - _) _ _ at h
    rwa [hh, sub_sub_cancel] at h

theorem rotationResolvent_eval (z : ℂ) (f : C(AngularCircle,G)) (θ : AngularCircle) :
    rotationResolvent z f θ = (rotationDenominator z)⁻¹ •
      ∫ t : ℝ in 0..(2*Real.pi), Complex.exp (-z*(t:ℂ)) • f (θ+(t:AngularCircle)) := by
  change (rotationDenominator z)⁻¹ • (ContinuousMap.evalCLM ℂ θ) (rotationIntegral z f) = _
  rw [rotationIntegral_apply, ← (ContinuousMap.evalCLM ℂ θ).intervalIntegral_comp_comm
    ((rotationIntegrand_continuous z f).intervalIntegrable _ _)]
  rfl

noncomputable def rotationMode (n : ℤ) (v : G) : C(AngularCircle,G) :=
  ⟨fun θ => fourier n θ • v, (fourier n).continuous.smul continuous_const⟩

theorem rotationTime_mode (n : ℤ) (v : G) (t : ℝ) : rotationTime t (rotationMode n v) =
    Complex.exp ((n:ℂ)*Complex.I*(t:ℂ)) • rotationMode n v := by
  ext θ
  change (fourier n (θ + (t : AngularCircle))) • v =
    Complex.exp ((n:ℂ)*Complex.I*(t:ℂ)) • (fourier n θ • v)
  rw [fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul, smul_smul, mul_comm]
  congr 2
  rw [← fourier_apply, fourier_coe_apply]
  congr 1
  push_cast
  field_simp <;> ring

theorem rotationMode_in_generator (n : ℤ) (v : G) :
    (rotationMode n v, ((n:ℂ)*Complex.I) • rotationMode n v) ∈ rotationGenerator := by
  rw [rotationGenerator_isGeneratorGraph]
  simp_rw [rotationTime_mode]
  have he : HasDerivAt (fun t : ℝ => Complex.exp ((n:ℂ)*Complex.I*(t:ℂ))) ((n:ℂ)*Complex.I) 0 := by
    simpa using (((hasDerivAt_id (0:ℂ)).const_mul ((n:ℂ)*Complex.I)).cexp.comp_ofReal (z:=0))
  exact (he.smul_const _).hasDerivWithinAt

theorem rotationGenerator_spectrum [Nontrivial G] :
    relationSpectrum (rotationGenerator (G:=G)) = range (fun n : ℤ => (n:ℂ)*Complex.I) := by
  ext z
  constructor
  · intro hz
    by_contra hn
    exact hz ⟨_,isResolvent_rotationGenerator hn⟩
  · rintro ⟨n,rfl⟩ ⟨R,hR⟩
    obtain ⟨v,hv⟩ := exists_ne (0:G)
    have h := (hR _ _).mp (rotationMode_in_generator n v)
    rw [sub_self,map_zero] at h
    apply hv
    have h0 := congrArg (fun f : C(AngularCircle,G) => f 0) h
    simpa [rotationMode, fourier_eval_zero, -fourier_apply] using h0.symm

end CyclicityPalo
