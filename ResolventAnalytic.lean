module

public import RotationNorm
public import RelationProofs
public import VolterraSingularity

@[expose] public section

namespace CyclicityPalo

open Filter Set
open scoped Topology

/-- A representative of the resolvent is analytic locally wherever the graph has a bounded inverse. -/
theorem analyticAt_graph_resolvent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : Submodule ℂ (E × E)} (R : ℂ → E →L[ℂ] E)
    (hR : ∀ z ∈ relationResolventSet A, IsResolvent A z (R z)) {w : ℂ} (hw : w ∈ relationResolventSet A) :
    AnalyticAt ℂ R w := by
  let S := R w
  have hp : AnalyticAt ℂ (fun z => relationPencil z w S) w := by
    unfold relationPencil
    fun_prop
  have hinv := analyticAt_inverse (𝕜 := ℂ) (1 : (E →L[ℂ] E)ˣ)
  have he : relationPencil w w S = 1 := by simp [relationPencil]
  have hi : AnalyticAt ℂ Ring.inverse (relationPencil w w S) := he ▸ hinv
  apply ((analyticAt_const (v:=S)).mul (hi.comp (f:=fun z : ℂ => relationPencil z w S) hp)).congr
  filter_upwards [(isOpen_relationResolventSet A).mem_nhds hw] with z hz
  have hu := (relation_resolvent_factorization (hR w hw)).mp hz
  have h := (hR w hw).eq_mul_inv (hR z hz) hu.unit_spec
  change R w * Ring.inverse (relationPencil z w (R w)) = R z
  rw [Ring.inverse_of_isUnit hu]
  exact h.symm

/-- Each imaginary integer is isolated among the imaginary integers. -/
theorem eventually_avoids_imaginary_integers (n : ℤ) :
    ∀ᶠ z : ℂ in 𝓝[≠] ((n:ℂ)*Complex.I), z ∉ range (fun m : ℤ => (m:ℂ)*Complex.I) := by
  have hball : Metric.ball ((n:ℂ)*Complex.I) 1 ∈ 𝓝[≠] ((n:ℂ)*Complex.I) := mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds ((n:ℂ)*Complex.I) zero_lt_one)
  filter_upwards [hball, self_mem_nhdsWithin] with z hz hn
  rintro ⟨m,rfl⟩
  have hdist : ‖(m:ℂ)*Complex.I - (n:ℂ)*Complex.I‖ < 1 := by
    simpa only [Metric.mem_ball,dist_eq_norm] using hz
  rw [← sub_mul,norm_mul,Complex.norm_I,mul_one] at hdist
  have hreal : |(m:ℝ) - (n:ℝ)| < 1 := by
    simpa only [← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs] using hdist
  have hint : (-1:ℤ) < m-n ∧ m-n < 1 := by exact_mod_cast abs_lt.mp hreal
  have : m = n := by omega
  exact hn (by rw [this]; exact mem_singleton _)

/-- The scalar test on a continuous complex-linear functional detects an essential singularity
of any operator-valued resolvent with this local Fourier-mode evaluation. -/
theorem not_meromorphic_of_mode_evaluation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (R : ℂ → X) (L : X →L[ℂ] ℂ) (n : ℤ)
    (he : ∀ z ∉ range (fun m : ℤ => (m:ℂ)*Complex.I),
      L (R z) = volterraScalarPole ((n:ℂ)*Complex.I) z) :
    ¬ MeromorphicAt R ((n:ℂ)*Complex.I) := by
  rintro ⟨p,hp⟩
  apply not_meromorphicAt_volterraScalarPole ((n:ℂ)*Complex.I)
  have hg : MeromorphicAt (fun z => L (R z)) ((n:ℂ)*Complex.I) := by
    refine ⟨p,?_⟩
    simpa only [Function.comp_def, map_smul] using (L.analyticAt _).comp
      (f:=fun z : ℂ => (z-(n:ℂ)*Complex.I)^p • R z) hp
  exact hg.congr ((eventually_avoids_imaginary_integers n).mono he)

end CyclicityPalo
