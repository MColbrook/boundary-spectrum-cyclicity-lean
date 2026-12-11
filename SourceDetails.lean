module

public import LatticeProofs
public import RotationProofs
public import Mathlib.Tactic

@[expose] public section

namespace CyclicityPalo

open Set Metric

/-- An everywhere-defined bounded shifted inverse makes the original relation a closed graph. -/
theorem isClosed_graph_of_resolvent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : Submodule ℂ (E × E)} {z : ℂ} {R : E →L[ℂ] E} (hR : IsResolvent A z R) :
    IsClosed (A : Set (E × E)) := by
  have he : (A : Set (E × E)) = {p | R (z • p.1 - p.2) = p.1} := by
    ext ⟨x,y⟩
    exact hR x y
  rw [he]
  exact isClosed_eq (R.continuous.comp ((continuous_const.smul continuous_fst).sub continuous_snd)) continuous_fst

/-- The nonzero imaginary frequency corresponds to a strictly interior spectral radius
at a fixed positive real resolvent parameter, as observed in the introduction. -/
theorem norm_reciprocal_real_shift_lt {a β : ℝ} (ha : 0 < a) (hb : β ≠ 0) :
    ‖((a:ℂ) - (β:ℂ)*Complex.I)⁻¹‖ < a⁻¹ := by
  rw [norm_inv]
  apply inv_lt_inv₀ _ ha |>.mpr
  · have hs : Complex.normSq ((a:ℂ) - (β:ℂ)*Complex.I) = a^2+β^2 := by
      simp [Complex.normSq_apply, pow_two]
    have hn := Complex.sq_norm ((a:ℂ) - (β:ℂ)*Complex.I)
    nlinarith [sq_pos_of_ne_zero hb, norm_nonneg ((a:ℂ) - (β:ℂ)*Complex.I)]
  · apply norm_pos_iff.mpr
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith

/-- The closed set occurring immediately after Corollary 4.1. -/
def gappedOrdinates : Set ℝ := {0} ∪ Iic (-1) ∪ Ici 1

theorem isClosed_gappedOrdinates : IsClosed gappedOrdinates :=
  (isClosed_singleton.union isClosed_Iic).union isClosed_Ici

theorem gappedOrdinates_isolated_iff {x : ℝ} (hx : x ∈ gappedOrdinates) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ gappedOrdinates, |y-x| < δ → y=x) ↔ x=0 := by
  constructor
  · rintro ⟨δ,hδ,hi⟩
    rcases hx with (hx | hx) | hx
    · exact hx
    · change x ≤ -1 at hx
      have hy : x-δ/2 ∈ gappedOrdinates := Or.inl (Or.inr (show x-δ/2 ≤ -1 by linarith))
      have he := hi _ hy (by rw [show x-δ/2-x = -(δ/2) by ring,abs_neg,abs_of_pos (by positivity)]; linarith)
      linarith
    · change 1 ≤ x at hx
      have hy : x+δ/2 ∈ gappedOrdinates := Or.inr (show 1 ≤ x+δ/2 by linarith)
      have he := hi _ hy (by rw [add_sub_cancel_left,abs_of_pos (by positivity)]; linarith)
      linarith
  · rintro rfl
    refine ⟨1,zero_lt_one,?_⟩
    intro y hy hb
    rw [sub_zero, abs_lt] at hb
    rcases hy with (hy | hy) | hy
    · exact hy
    · exact False.elim ((not_le_of_gt hb.1) hy)
    · exact False.elim ((not_le_of_gt hb.2) hy)

end CyclicityPalo

namespace CyclicityPalo

noncomputable def rotationRealEmbedding : C(AngularCircle,ℝ) →ₗᵢ[ℝ] C(AngularCircle,ℂ) where
  toLinearMap := (Complex.ofRealCLM.compLeftContinuous ℝ AngularCircle).toLinearMap
  norm_map' f := by
    simp only [ContinuousMap.norm_eq_iSup_norm]
    congr 1
    funext θ
    exact Complex.norm_real _

/-- Every group element, including negative times, preserves the real positive cone. -/
theorem rotation_positive_at_all_times (t : ℝ) : PreservesRealCone rotationRealEmbedding (rotationTime t) := by
  intro f hf
  let g : C(AngularCircle,ℝ) := f.comp ⟨fun θ => θ+(t:AngularCircle),continuous_id.add continuous_const⟩
  exact ⟨g,fun θ => hf (θ+(t:AngularCircle)),rfl⟩

theorem rotation_positive_c0 : IsPositiveC0Semigroup rotationRealEmbedding rotationTime where
  zero_time := ContinuousLinearMap.ext rotationTime_zero
  add_time s t _ _ := ContinuousLinearMap.ext fun f => (rotationTime_add s t f).symm
  strong_continuity f := (rotationTime_continuous f).continuousOn
  positive t _ := rotation_positive_at_all_times t

end CyclicityPalo
