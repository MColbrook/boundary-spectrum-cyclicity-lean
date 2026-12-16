module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! Recovering a scalar semigroup from the differential equation on a tail. -/

open Set Filter Topology

namespace CyclicityPalo

/-- A multiplicative scalar orbit satisfying the resolvent differential equation
at all sufficiently late times is exponential on the entire half-line. -/
theorem scalar_semigroup_exp {f : ℝ → ℂ} {t₀ : ℝ} {r : ℂ} (ht : 0 < t₀) (hr : r ≠ 0)
    (hm : ∀ s t, 0 ≤ s → 0 ≤ t → f (s+t) = f s * f t)
    (h0 : Tendsto (fun h => f h * r) (𝓝[>] 0) (𝓝 r))
    (hd : ∀ t, t₀ < t → HasDerivAt (fun s => f s * r) (f t * (r - 1)) t)
    (t : ℝ) (ht' : 0 ≤ t) : f t = Complex.exp ((t : ℂ) * (1 - r⁻¹)) := by
  -- A nonvanishing small step gives a nonvanishing point beyond the threshold.
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨h, hh, hh'⟩ := (hp.and (h0.eventually_ne hr)).exists
  have hpos : 0 < h := hh
  have hn : f h ≠ 0 := left_ne_zero_of_mul hh'
  have hmany (m : ℕ) : f ((m : ℝ) * h) ≠ 0 := by
    induction m with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      intro hzero
      apply hn
      simpa only [zero_add, hzero, zero_mul] using hm 0 h le_rfl hpos.le
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hm _ _ (by positivity) hpos.le]
      exact mul_ne_zero ih hn
  obtain ⟨m, hm'⟩ := exists_nat_gt (t₀ / h)
  let a := (m : ℝ) * h
  have ha : t₀ < a := (div_lt_iff₀ hpos).mp hm'
  have hfa : f a ≠ 0 := hmany m
  -- Anchor the integrating factor at the right endpoint of [a, a+t].
  let z := 1 - r⁻¹
  let g (s : ℝ) := f s * r * Complex.exp (((a : ℂ) + t - s) * z)
  have hg (s : ℝ) (hs : a ≤ s) : HasDerivAt g 0 s := by
    have hc : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 s := by
      simpa using (hasDerivAt_id s).ofReal_comp
    have he := (((hc.const_sub ((a : ℂ) + t)).mul_const z).cexp)
    have heq : r - 1 = r * z := by
      unfold z
      rw [mul_sub, mul_one, mul_inv_cancel₀ hr]
    have hder := (hd s (ha.trans_le hs)).mul he
    rw [heq] at hder
    convert hder using 1
    ring
  have hconst : g (a + t) = g a :=
    constant_of_has_deriv_right_zero (a := a) (b := a + t)
      (fun s hs => (hg s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hg s hs.1).hasDerivWithinAt) _ ⟨le_add_of_nonneg_right ht', le_rfl⟩
  simp only [g, Complex.ofReal_add, sub_self, zero_mul, Complex.exp_zero, mul_one,
    add_sub_cancel_left, hm a t (ht.trans ha).le ht'] at hconst
  apply mul_left_cancel₀ hfa
  apply mul_right_cancel₀ hr
  rw [hconst]
  unfold z
  ring

end CyclicityPalo
