module

public import PaperDefinitions
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Tactic

@[expose] public section

/-! Rotations through real time on the circle of circumference (2π). -/

namespace CyclicityPalo

open Set MeasureTheory

abbrev AngularCircle := AddCircle (2 * Real.pi)

instance angularPeriodPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
  [IsScalarTower ℝ ℂ G] [CompleteSpace G]

noncomputable def rotationTime (t : ℝ) : C(AngularCircle,G) →L[ℂ] C(AngularCircle,G) :=
  ContinuousMap.compCLM ℂ G ⟨fun θ => θ + (t : AngularCircle), continuous_id.add continuous_const⟩

theorem rotationTime_apply (t : ℝ) (f : C(AngularCircle,G)) (θ : AngularCircle) :
    rotationTime t f θ = f (θ + (t : AngularCircle)) := rfl

theorem rotationTime_add (s t : ℝ) (f : C(AngularCircle,G)) :
    rotationTime s (rotationTime t f) = rotationTime (s+t) f := by
  ext θ
  simp only [rotationTime_apply, AddCircle.coe_add, add_assoc]

theorem rotationTime_zero (f : C(AngularCircle,G)) : rotationTime 0 f = f := by
  ext θ
  simp [rotationTime_apply]

theorem rotationTime_period (f : C(AngularCircle,G)) : rotationTime (2*Real.pi) f = f := by
  ext θ
  simp [rotationTime_apply, AddCircle.coe_period]

theorem rotationTime_continuous (f : C(AngularCircle,G)) :
    Continuous (fun t : ℝ => rotationTime t f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact f.continuous.comp (continuous_snd.add ((AddCircle.continuous_mk' _).comp continuous_fst))

theorem rotationTime_norm_le (t : ℝ) (f : C(AngularCircle,G)) : ‖rotationTime t f‖ ≤ ‖f‖ :=
  ((rotationTime t f).norm_le (norm_nonneg f)).mpr (fun θ => f.norm_coe_le_norm _)

/-- The graph of the strong right derivative for a family of bounded operators. -/
def strongGenerator (T : ℝ → G →L[ℂ] G) : Submodule ℂ (G × G) where
  carrier := {p | HasDerivWithinAt (fun t => T t p.1) p.2 (Ici 0) 0}
  zero_mem' := by simpa using (hasDerivWithinAt_const (0:ℝ) (Ici 0) (0:G))
  add_mem' := by
    intro x y hx hy
    change HasDerivWithinAt (fun t => T t (x.1+y.1)) (x.2+y.2) (Ici 0) 0
    exact (hx.add hy).congr (fun t _ => (T t).map_add _ _) ((T 0).map_add _ _)
  smul_mem' := by
    intro c x hx
    change HasDerivWithinAt (fun t => T t (c • x.1)) (c • x.2) (Ici 0) 0
    exact (hx.const_smul c).congr (fun t _ => (T t).map_smul _ _) ((T 0).map_smul _ _)

/-- The generator of rotations in the uniform norm. -/
noncomputable abbrev rotationGenerator := strongGenerator (rotationTime (G:=G))

theorem rotationGenerator_isGeneratorGraph :
    IsGeneratorGraph (rotationTime (G:=G)) rotationGenerator := fun _ _ => Iff.rfl

noncomputable def rotationIntegrand (z : ℂ) (f : C(AngularCircle,G)) (t : ℝ) :=
  Complex.exp (-z * (t:ℂ)) • rotationTime t f

theorem rotationIntegrand_continuous (z : ℂ) (f : C(AngularCircle,G)) :
    Continuous (rotationIntegrand z f) :=
  (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
    (rotationTime_continuous f)

/-- The numerator of the one-period resolvent integral. -/
noncomputable def rotationIntegral (z : ℂ) : C(AngularCircle,G) →L[ℂ] C(AngularCircle,G) := by
  let L : C(AngularCircle,G) →ₗ[ℂ] C(AngularCircle,G) := {
    toFun f := ∫ t : ℝ in 0..(2*Real.pi), rotationIntegrand z f t
    map_add' f g := by
      simp only [rotationIntegrand, map_add, smul_add]
      exact intervalIntegral.integral_add ((rotationIntegrand_continuous z f).intervalIntegrable _ _)
        ((rotationIntegrand_continuous z g).intervalIntegrable _ _)
    map_smul' c f := by
      simp only [rotationIntegrand, map_smul, RingHom.id_apply]
      simp_rw [smul_comm (Complex.exp _) c]
      exact intervalIntegral.integral_smul c _ }
  let g (t : ℝ) := ‖Complex.exp (-z*(t:ℂ))‖
  have hg : Continuous g := (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).norm
  apply L.mkContinuousOfExistsBound
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=2*Real.pi)).bddAbove_image hg.continuousOn
  refine ⟨2*Real.pi*M,?_⟩
  intro f
  change ‖∫ t in (0:ℝ)..(2*Real.pi), rotationIntegrand z f t‖ ≤ _
  have hb (t : ℝ) (ht : t ∈ uIoc 0 (2*Real.pi)) : ‖rotationIntegrand z f t‖ ≤ M*‖f‖ := by
    rw [uIoc_of_le (by positivity)] at ht
    exact (norm_smul _ _).le.trans (mul_le_mul (hM (mem_image_of_mem g ⟨ht.1.le,ht.2⟩))
      (rotationTime_norm_le t f) (norm_nonneg _) ((norm_nonneg _).trans (hM (mem_image_of_mem g ⟨ht.1.le,ht.2⟩))))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  simp only [sub_zero, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)] at h
  exact h.trans_eq (by ring)

theorem rotationIntegral_apply (z : ℂ) (f : C(AngularCircle,G)) :
    rotationIntegral z f = ∫ t : ℝ in 0..(2*Real.pi), rotationIntegrand z f t := rfl

theorem rotationIntegral_commutes (z : ℂ) (s : ℝ) (f : C(AngularCircle,G)) :
    rotationTime s (rotationIntegral z f) = rotationIntegral z (rotationTime s f) := by
  simp only [rotationIntegral_apply]
  rw [← (rotationTime s).intervalIntegral_comp_comm ((rotationIntegrand_continuous z f).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [rotationIntegrand, map_smul, rotationTime_add, add_comm s t]

theorem rotationIntegral_translate (z : ℂ) (s : ℝ) (f : C(AngularCircle,G)) :
    rotationTime s (rotationIntegral z f) =
      Complex.exp (z*(s:ℂ)) • (∫ t : ℝ in s..(2*Real.pi+s), rotationIntegrand z f t) := by
  have hchange := intervalIntegral.integral_comp_add_right (a:=(0:ℝ)) (b:=2*Real.pi)
    (rotationIntegrand z f) s
  simp only [zero_add] at hchange
  rw [rotationIntegral_commutes, rotationIntegral_apply, ← hchange, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [rotationIntegrand, rotationTime_add, Complex.ofReal_add, smul_smul, ← Complex.exp_add]
  congr 2
  ring

theorem rotationIntegral_derivative (z : ℂ) (f : C(AngularCircle,G)) :
    HasDerivAt (fun s : ℝ => rotationTime s (rotationIntegral z f))
      (z • rotationIntegral z f + (Complex.exp (-z*((2*Real.pi:ℝ):ℂ))-1) • f) 0 := by
  let g := rotationIntegrand z f
  let p := 2*Real.pi
  have hg := rotationIntegrand_continuous z f
  have he : HasDerivAt (fun s : ℝ => Complex.exp (z*(s:ℂ))) z 0 := by
    simpa using (((hasDerivAt_id (0:ℂ)).const_mul z).cexp.comp_ofReal (z:=0))
  have hou : HasDerivAt (fun u : ℝ => ∫ t in (0:ℝ)..u, g t) (g p) (p+0) := by
    simpa only [add_zero] using (hg.integral_hasStrictDerivAt 0 p).hasDerivAt
  have hupper := hou.scomp 0 ((hasDerivAt_id (0:ℝ)).const_add p)
  have hlower := (hg.integral_hasStrictDerivAt 0 0).hasDerivAt
  have h := he.smul (hupper.sub hlower)
  have hder : HasDerivAt (fun s : ℝ => Complex.exp (z*(s:ℂ)) •
      ((∫ t in (0:ℝ)..(p+s), g t) - ∫ t in (0:ℝ)..s, g t))
      (z • rotationIntegral z f + (Complex.exp (-z*(p:ℂ))-1) • f) 0 := by
    convert h using 1
    · funext s; rfl
    · simp [rotationIntegral_apply, g, p, rotationIntegrand, rotationTime_period,
        rotationTime_zero, Function.comp_def, sub_smul, add_comm]
  apply hder.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro s
  dsimp only
  rw [rotationIntegral_translate]
  congr 1
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable (0:ℝ) s) (hg.intervalIntegrable s (p+s))
  dsimp [g] at *
  rw [← hi]
  abel

end CyclicityPalo
