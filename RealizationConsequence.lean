module

public import SourceDetails

@[expose] public section

namespace CyclicityPalo

open Set

/-- The particular gapped set satisfies the integer dilation hypothesis of the
realization theorem, including for negative integers. -/
theorem gappedOrdinates_int_mul {x : ℝ} (hx : x ∈ gappedOrdinates) (k : ℤ) :
    (k : ℝ) * x ∈ gappedOrdinates := by
  have zero_mem : (0 : ℝ) ∈ gappedOrdinates := Or.inl (Or.inl rfl)
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    rcases hx with (hx | hx) | hx
    · simpa only [Set.mem_singleton_iff.mp hx, mul_zero] using zero_mem
    · change x ≤ -1 at hx
      exact Or.inr (show 1 ≤ (k : ℝ) * x by nlinarith [mul_nonneg (by linarith : 0 ≤ -1-(k:ℝ)) (by linarith : 0 ≤ -1-x)])
    · change 1 ≤ x at hx
      exact Or.inl (Or.inr (show (k : ℝ) * x ≤ -1 by nlinarith [mul_nonneg (by linarith : 0 ≤ -1-(k:ℝ)) (by linarith : 0 ≤ x-1)]))
  · simpa using zero_mem
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    rcases hx with (hx | hx) | hx
    · simpa only [Set.mem_singleton_iff.mp hx, mul_zero] using zero_mem
    · change x ≤ -1 at hx
      exact Or.inl (Or.inr (show (k : ℝ) * x ≤ -1 by nlinarith [mul_nonneg (by linarith : 0 ≤ (k:ℝ)-1) (by linarith : 0 ≤ -1-x)]))
    · change 1 ≤ x at hx
      exact Or.inr (one_le_mul_of_one_le_of_one_le hk' hx)

/-- The deduction from Derndinger's cited realization theorem: an entire spectrum
equal to iΓ has bound zero and precisely Γ as its boundary ordinates. -/
theorem boundary_of_imaginary_realization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : Submodule ℂ (E × E)} {Γ : Set ℝ} (hne : Γ.Nonempty)
    (hσ : relationSpectrum A = (fun β : ℝ => (β:ℂ)*Complex.I) '' Γ) :
    IsLUB (Complex.re '' relationSpectrum A) 0 ∧
    {β : ℝ | (β:ℂ)*Complex.I ∈ relationSpectrum A} = Γ ∧
    {z : ℂ | z ∈ relationSpectrum A ∧ z.re = 0} = relationSpectrum A := by
  obtain ⟨x,hx⟩ := hne
  rw [hσ]
  refine ⟨⟨?_,?_⟩, ?_, ?_⟩
  · rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    simp
  · intro b hb
    apply hb
    exact ⟨(x:ℂ)*Complex.I,⟨x,hx,rfl⟩,by simp⟩
  · ext β
    constructor
    · rintro ⟨y,hy,he⟩
      have hh := congrArg Complex.im he
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero] at hh
      exact hh ▸ hy
    · exact fun h => ⟨β,h,rfl⟩
  · ext z
    constructor
    · exact fun h => h.1
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨_,hy,rfl⟩, by simp⟩

end CyclicityPalo
