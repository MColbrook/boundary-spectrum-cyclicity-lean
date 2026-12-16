module

public import RelationProofs

@[expose] public section

namespace CyclicityPalo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- An isolated zero of the relation spectrum gives an isolated one of
the spectrum of its resolvent at one. -/
theorem isolated_resolvent_one {A : Submodule ℂ (E × E)} {R : E →L[ℂ] E}
    (hR : IsResolvent A 1 R)
    (hi : ∃ r : ℝ, 0 < r ∧ ∀ z ∈ relationSpectrum A, ‖z‖ < r → z = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ spectrum ℂ R, z ≠ 1 → δ ≤ ‖z - 1‖ := by
  obtain ⟨r, hr, hi⟩ := hi
  have hc : ContinuousAt (fun z : ℂ => 1 - z⁻¹) 1 :=
    continuousAt_const.sub (continuousAt_id.inv₀ one_ne_zero)
  obtain ⟨d, hd, hsmall⟩ := Metric.continuousAt_iff.mp hc r hr
  refine ⟨min d 1, lt_min hd zero_lt_one, ?_⟩
  intro z hz hne
  by_contra! hlt
  obtain ⟨hzd, hz1⟩ := lt_min_iff.mp hlt
  have hnz : z ≠ 0 := by
    rintro rfl
    simp at hz1
  have hnorm : ‖1 - z⁻¹‖ < r := by
    simpa using hsmall (show dist z 1 < d by rwa [dist_eq_norm])
  have hzero := hi _ ((relation_resolvent_spectral_mapping hR hnz).mp hz) hnorm
  apply hne
  simpa using congrArg (fun w : ℂ => w⁻¹) (sub_eq_zero.mp hzero).symm

/-- Among the integer multiples of a nonzero frequency, some phase reaches
minus one at a positive time smaller than any prescribed bound. -/
theorem unbounded_phase_jump {β : ℝ} (hb : β ≠ 0) {δ : ℝ} (hd : 0 < δ) :
    ∃ (k : ℤ) (h : ℝ), 0 < h ∧ h < δ ∧
      Complex.exp ((h : ℂ) * ((↑((k : ℝ) * β) : ℂ) * Complex.I)) = -1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.pi / δ / |β|)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (k : ℝ) * β = n * |β| := by
    rcases lt_or_gt_of_ne hb with hn' | hp'
    · exact ⟨-(n : ℤ), by simp [abs_of_neg hn']⟩
    · exact ⟨n, by simp [abs_of_pos hp']⟩
  have hbig : Real.pi / δ < (k : ℝ) * β := by
    rw [hk]
    exact (div_lt_iff₀ (abs_pos.mpr hb)).mp hn
  have hpos := (div_pos Real.pi_pos hd).trans hbig
  refine ⟨k, Real.pi / ((k : ℝ) * β), div_pos Real.pi_pos hpos, ?_, ?_⟩
  · rw [div_lt_iff₀ hpos, mul_comm]
    exact (div_lt_iff₀ hd).mp hbig
  · rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hpos.ne', Complex.exp_pi_mul_I]

end CyclicityPalo
