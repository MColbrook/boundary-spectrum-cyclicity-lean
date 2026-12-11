module

public import FilterProofs
public import FilterWeights

@[expose] public section

namespace CyclicityFilter

open CyclicityPalo CyclicityFourier CyclicityBinomial Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

private noncomputable def orbit (U : (E →L[ℂ] E)ˣ) (c : ℂ) (C : E →L[ℂ] E)
    (k : ℤ) := c ^ k • conjugationPower U (-k) C

private noncomputable def shiftOp (U : (E →L[ℂ] E)ˣ) (c : ℂ) (k : ℤ) :
    (E →L[ℂ] E) → (E →L[ℂ] E) := fun D => c ^ k • conjugationPower U (-k) D

private theorem shift_weightedRow (U : (E →L[ℂ] E)ˣ) (c : ℂ) (k : ℤ) (n : ℕ)
    (v : ℤ → E →L[ℂ] E) :
    weightedRow n (fun i => shiftOp U c k (v i)) = shiftOp U c k (weightedRow n v) := by
  have hcast (r : ℝ) (D : E →L[ℂ] E) : r • D = (r : ℂ) • D :=
    (IsScalarTower.algebraMap_smul ℂ r D).symm
  simp only [weightedRow_eq_sum, shiftOp, conjugationPower, ContinuousLinearMap.mulLeftRight_apply,
    hcast, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, mul_smul_comm, smul_mul_assoc, smul_smul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_comm]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
private theorem shift_orbit (U : (E →L[ℂ] E)ˣ) {c : ℂ} (hc : c ≠ 0) (C : E →L[ℂ] E)
    (k j : ℤ) : orbit U c C (j+k) = shiftOp U c k (orbit U c C j) := by
  have hmap (D : E →L[ℂ] E) : conjugationPower U (-k) (c ^ j • D) =
      c ^ j • conjugationPower U (-k) D := by
    simp only [conjugationPower, ContinuousLinearMap.mulLeftRight_apply, mul_smul_comm, smul_mul_assoc]
  simp only [orbit, shiftOp, hmap, smul_smul, conjugationPower_add]
  rw [zpow_add₀ hc, mul_comm, show -(j+k) = -k + -j by abel]

/-- Integer translates of the coefficient carry precisely the binomial weights
and powers of the phase generated at each step. -/
theorem filterStep_eq_weightedRow (U : (E →L[ℂ] E)ˣ) {c : ℂ} (hc : ‖c‖ = 1)
    (C : E →L[ℂ] E) (n : ℕ) :
    (filterStep U c)^[n] C = weightedRow n (fun k : ℤ => c ^ k • conjugationPower U (-k) C) := by
  change _ = weightedRow n (orbit U c C)
  have hc₀ : c ≠ 0 := by intro h; simp [h] at hc
  induction n with
  | zero => simp [weightedRow_zero, orbit, conjugationPower]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, weightedRow_step]
    have hp : (fun j => orbit U c C (j+1)) = fun j => shiftOp U c 1 (orbit U c C j) :=
      funext fun j => shift_orbit U hc₀ C 1 j
    have hm : (fun j => orbit U c C (j-1)) = fun j => shiftOp U c (-1) (orbit U c C j) := by
      funext j
      simpa only [sub_eq_add_neg] using shift_orbit U hc₀ C (-1) j
    rw [hp, hm, shift_weightedRow, shift_weightedRow]
    simp only [filterStep, shiftOp, conjugationPower,
      ContinuousLinearMap.mulLeftRight_apply, neg_neg, zpow_one, zpow_neg_one]
    rw [show c⁻¹ = star c from RCLike.inv_eq_conj hc]
    abel

theorem phase_int_mul_pow (a β : ℝ) (k : ℤ) (m : ℕ) :
    phase a ((k:ℝ)*β) ^ m = (phase a β ^ m) ^ k := by
  rw [phase_power, phase_power, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

noncomputable def freqAverage (U : (E →L[ℂ] E)ˣ) (R : ℂ → E →L[ℂ] E)
    (lam η β : ℝ) (n : ℕ) : E →L[ℂ] E :=
  weightedRow n fun k => conjugationPower U (-k) (R ((lam:ℂ)+((η+k*β:ℝ):ℂ)*Complex.I))

theorem freqAverage_zero (U : (E →L[ℂ] E)ˣ) (R : ℂ → E →L[ℂ] E)
    (lam η β : ℝ) : freqAverage U R lam η β 0 = R ((lam:ℂ)+(η:ℂ)*Complex.I) := by
  simp [freqAverage, weightedRow_zero, conjugationPower]

theorem freqAverage_one (U : (E →L[ℂ] E)ˣ) (R : ℂ → E →L[ℂ] E) (lam β : ℝ) :
    freqAverage U R lam 0 β 1 = (4:ℝ)⁻¹ •
      (conjugationPower U (-1) (R ((lam:ℂ)+(β:ℂ)*Complex.I)) + R lam +
        (R lam + conjugationPower U 1 (R ((lam:ℂ)-(β:ℂ)*Complex.I)))) := by
  unfold freqAverage
  rw [show (1:ℕ) = 0+1 by rfl, weightedRow_step]
  simp [weightedRow_zero, conjugationPower, sub_eq_add_neg]

/-- The translated conjugation average in the normed algebra containing the operators. -/
noncomputable def translatedConjugates {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] (U : Bˣ)
    (R : ℤ → B) (n : ℕ) (k : ℤ) : B := translatedAverage (conjugationPower U) R n k

theorem freqAverage_translate (U : (E →L[ℂ] E)ˣ) (R : ℂ → E →L[ℂ] E)
    (lam β : ℝ) (k : ℤ) (n : ℕ) :
    freqAverage U R lam (k*β) β n = translatedConjugates U
      (fun i : ℤ => R ((lam:ℂ)+((i*β:ℝ):ℂ)*Complex.I)) n k := by
  unfold freqAverage weightedRow translatedConjugates translatedAverage
  apply tsum_congr
  intro i
  simp only [Int.cast_add, add_mul]
  exact (IsScalarTower.algebraMap_smul ℂ (weight n i) _).symm

noncomputable def discreteAverage (U : (E →L[ℂ] E)ˣ) (R : ℂ → E →L[ℂ] E)
    (lam a η β : ℝ) (n : ℕ) : E →L[ℂ] E :=
  weightedRow n fun k => conjugationPower U (-k) (R (parameter lam a (η+k*β)))

theorem discreteAverage_tendsto [CompleteSpace E] (U : (E →L[ℂ] E)ˣ)
    (R : ℂ → E →L[ℂ] E) (hr : HasResolventIdentity R) (lam η β : ℝ)
    (hlam : 0 < lam) (n : ℕ) :
    Tendsto (fun a => discreteAverage U R lam a η β n) atTop (𝓝 (freqAverage U R lam η β n)) := by
  simp only [discreteAverage, freqAverage, weightedRow_eq_sum, conjugationPower,
    ContinuousLinearMap.mulLeftRight_apply, neg_neg]
  have hcast (r : ℝ) (D : E →L[ℂ] E) : (r:ℂ) • D = r • D := IsScalarTower.algebraMap_smul ℂ r D
  simpa only [hcast] using
    resolvent_averages_tendsto R hr lam η β hlam (Finset.Icc (-(n:ℤ)) n) (weight n) U

noncomputable def coeff (Q : E →L[ℂ] E) (a : ℝ) (m : ℕ) : E →L[ℂ] E :=
  Q * ((a : ℂ) • Q)^m

noncomputable def filteredCoeff (U : (E →L[ℂ] E)ˣ) (Q : E →L[ℂ] E) (a β : ℝ) (n m : ℕ) :
    E →L[ℂ] E := (filterStep U (phase a β ^ m))^[n] (coeff Q a m)

theorem discreteAverage_hasSum [CompleteSpace E] (U : (E →L[ℂ] E)ˣ)
    (R : ℂ → E →L[ℂ] E) (hr : HasResolventIdentity R) (lam a η β : ℝ)
    (hlam : 0 < lam) (ha : 0 < a) (n : ℕ) (hD : spectralRadius ℂ ((a : ℂ) • R ((lam : ℂ)+a)) < 1) :
    HasSum (fun m => phase a η ^ m • filteredCoeff U (R ((lam:ℂ)+a)) a β n m)
      (discreteAverage U R lam a η β n) := by
  have h := averaged_coefficient_series R hr lam a η β hlam ha (Finset.Icc (-(n:ℤ)) n) (weight n) U hD
  simp only [discreteAverage, weightedRow_eq_sum, conjugationPower, ContinuousLinearMap.mulLeftRight_apply,
    neg_neg]
  convert h using 1
  · funext m
    congr 1
    unfold filteredCoeff
    rw [filterStep_eq_weightedRow U (by simp)]
    simp only [weightedRow_eq_sum, coeff, conjugationPower, ContinuousLinearMap.mulLeftRight_apply,
      neg_neg, phase_int_mul_pow]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← smul_smul]
    exact (IsScalarTower.algebraMap_smul ℂ _ _).symm
  · apply Finset.sum_congr rfl
    intro i hi
    exact (IsScalarTower.algebraMap_smul ℂ _ _).symm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [HasSolidNorm F]
  {j : F →ₗᵢ[ℝ] E}

omit [HasSolidNorm F] in
theorem IsTorsion.zpow_abs {hL : IsLatticeComplexification j} {U : (E →L[ℂ] E)ˣ}
    (hU : IsTorsion j hL U) (k : ℤ) (x : E) :
    latticeAbs j hL ((↑(U^k) : E →L[ℂ] E) x) = latticeAbs j hL x := by
  have hp (W : (E →L[ℂ] E)ˣ)
      (hw : ∀ y : E, latticeAbs j hL ((W : E →L[ℂ] E) y) = latticeAbs j hL y) (n : ℕ) (y : E) :
      latticeAbs j hL ((↑(W^n) : E →L[ℂ] E) y) = latticeAbs j hL y := by
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Units.val_mul]
      change latticeAbs j hL ((↑(W^n) : E →L[ℂ] E) ((W : E →L[ℂ] E) y)) = _
      rw [ih, hw]
  cases k with
  | ofNat n => exact hp U hU.preserves_abs n x
  | negSucc n => simpa only [zpow_negSucc, inv_pow] using hp U⁻¹ hU.inv_abs (n+1) x

theorem IsTorsion.zpow_norm_le {hL : IsLatticeComplexification j} {U : (E →L[ℂ] E)ˣ}
    (hU : IsTorsion j hL U) (k : ℤ) : ‖(↑(U^k) : E →L[ℂ] E)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul, ← norm_latticeAbs j hL, hU.zpow_abs, norm_latticeAbs]

theorem IsTorsion.dominated_conjugate {hL : IsLatticeComplexification j} {U : (E →L[ℂ] E)ˣ}
    (hU : IsTorsion j hL U) {S T : E →L[ℂ] E} (h : DominatedBy j hL S T) (k : ℤ) :
    DominatedBy j hL (conjugationPower U k S) T := by
  intro x
  obtain ⟨b,hb,hs⟩ := h ((↑(U^(-k)) : E →L[ℂ] E) x)
  rw [hU.zpow_abs] at hb
  refine ⟨b,hb,?_⟩
  change latticeAbs j hL ((↑(U^k) : E →L[ℂ] E) (S ((↑(U^(-k)) : E →L[ℂ] E) x))) ≤ b
  rwa [hU.zpow_abs]

/-- Norm convergence of the difference of the two integer translates of the same average. -/
theorem freqAverage_conjugate_difference_tendsto {hL : IsLatticeComplexification j}
    {U : (E →L[ℂ] E)ˣ} (hU : IsTorsion j hL U) (R : ℂ → E →L[ℂ] E)
    (lam β : ℝ) (k : ℤ) (M : ℝ)
    (hR : ∀ i : ℤ, ‖R ((lam:ℂ)+((i*β:ℝ):ℂ)*Complex.I)‖ ≤ M) :
    Tendsto (fun n => conjugationPower U k (freqAverage U R lam 0 β n) -
      freqAverage U R lam (k*β) β n) atTop (𝓝 0) := by
  have h₀ (n : ℕ) := freqAverage_translate U R lam β 0 n
  simp only [Int.cast_zero, zero_mul] at h₀
  simp only [h₀, freqAverage_translate, translatedConjugates]
  exact conjugationPower_average_difference_tendsto U hU.zpow_norm_le _ M hR k

omit [IsScalarTower ℝ ℂ E] [IsOrderedModule ℝ F] in
theorem cone_of_tendsto [CompleteSpace F] {ι : Type*} {l : Filter ι} [l.NeBot]
    {T : ι → E →L[ℂ] E} {t : E →L[ℂ] E} (hT : Tendsto T l (𝓝 t))
    (h : ∀ᶠ i in l, PreservesRealCone j (T i)) : PreservesRealCone j t := by
  intro u hu
  have hl : Tendsto (fun i => T i (j u)) l (𝓝 (t (j u))) :=
    ((continuous_eval_const _).tendsto _).comp hT
  obtain ⟨v,hv,he⟩ := (isClosed_embeddedPositiveCone (j := j)).mem_of_tendsto hl
    (h.mono fun i hi => by
      obtain ⟨v,hv,he⟩ := hi u hu
      exact ⟨v,hv,he.symm⟩)
  exact ⟨v,hv,he.symm⟩

theorem cone_hasSum [CompleteSpace F] {ι : Type*} {C : ι → E →L[ℂ] E}
    {T : E →L[ℂ] E} (hC : ∀ i, PreservesRealCone j (C i)) (h : HasSum C T) :
    PreservesRealCone j T := by
  apply cone_of_tendsto h
  apply Filter.Eventually.of_forall
  intro A
  classical
  induction A using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (cone_zero (j := j))
  | insert i A hi ih => simpa only [Finset.sum_insert hi] using cone_add (hC i) ih

omit [IsOrderedAddMonoid F] [HasSolidNorm F] in
theorem positive_coeff {Q : E →L[ℂ] E} (hQ : PreservesRealCone j Q) {a : ℝ} (ha : 0 ≤ a)
    (m : ℕ) : PreservesRealCone j (coeff Q a m) := by
  have haQ : PreservesRealCone j ((a:ℂ) • Q) := by
    intro u hu
    obtain ⟨v,hv,he⟩ := hQ u hu
    refine ⟨a • v, smul_nonneg ha hv, ?_⟩
    change (a:ℂ) • Q (j u) = j (a • v)
    rw [he, j.map_smul]
    exact IsScalarTower.algebraMap_smul ℂ a (j v)
  intro u hu
  obtain ⟨v,hv,he⟩ := haQ.pow m u hu
  obtain ⟨w,hw,hf⟩ := hQ v hv
  exact ⟨w,hw,by change Q ((((a:ℂ) • Q)^m) (j u)) = j w; rw [he,hf]⟩

variable [CompleteSpace E] [CompleteSpace F]

/-- The four estimates of Lemma 2.2 at each finite discretization parameter. -/
theorem discrete_filter_estimates {hL : IsLatticeComplexification j} {U : (E →L[ℂ] E)ˣ}
    (hU : IsTorsion j hL U) (R : ℂ → E →L[ℂ] E) (hr : HasResolventIdentity R)
    (lam a η β : ℝ) (hlam : 0 < lam) (ha : 0 < a) (n : ℕ)
    (hQ : PreservesRealCone j (R ((lam:ℂ)+a)))
    (hD : spectralRadius ℂ ((a:ℂ) • R ((lam:ℂ)+a)) < 1) :
    let H := discreteAverage U R lam a
    PreservesRealCone j (H 0 β (n+1)) ∧ OperatorLE j (H 0 β (n+1)) (H 0 β n) ∧
      OperatorLE j (H 0 β n) (R lam) ∧
      OperatorLE j (R lam - H 0 β n) (n • (R lam - H 0 β 1)) ∧
      DominatedBy j hL (H η β n) (H 0 β n) ∧
      DominatedBy j hL (R (parameter lam a η) - H η β n) (R lam - H 0 β n) := by
  let Q := R ((lam:ℂ)+a)
  let C := coeff Q a
  let D := filteredCoeff U Q a β
  let H := discreteAverage U R lam a
  have hC (m : ℕ) : PreservesRealCone j (C m) := positive_coeff hQ ha.le m
  have hpos (k m : ℕ) := filterStep_iterate hU (c := phase a β ^ m) (by simp) (hC m) k
  have hCF (t : ℝ) : HasSum (fun m => phase a t ^ m • C m) (R (parameter lam a t)) :=
    resolvent_fourier_series R hr lam a t hlam ha hD
  have hDF (t : ℝ) (k : ℕ) : HasSum (fun m => phase a t ^ m • D k m) (H t β k) :=
    discreteAverage_hasSum U R hr lam a t β hlam ha k hD
  have hC0 : HasSum C (R lam) := by simpa [phase, parameter] using hCF 0
  have hD0 (k : ℕ) : HasSum (D k) (H 0 β k) := by simpa [phase] using hDF 0 k
  have htel : HasSum (fun m => n • (C m - D 1 m)) (n • (R lam - H 0 β 1)) :=
    HasSum.const_smul n (hC0.sub (hD0 1))
  refine ⟨cone_hasSum (fun m => (hpos (n+1) m).1) (hD0 (n+1)), ?_, ?_, ?_, ?_, ?_⟩
  · exact cone_hasSum (fun m => (hpos n m).2.1) ((hD0 n).sub (hD0 (n+1)))
  · exact cone_hasSum (fun m => (hpos n m).2.2.1) (hC0.sub (hD0 n))
  · exact cone_hasSum (fun m => (hpos n m).2.2.2) (htel.sub (hC0.sub (hD0 n)))
  · exact dominatedBy_hasSum hL (fun m => (hpos n m).1) (fun m => by simp) (hDF η n) (hD0 n)
  · apply dominatedBy_hasSum hL (fun m => (hpos n m).2.2.1)
      (c := fun m => phase a η ^ m) (fun m => by simp) _ (hC0.sub (hD0 n))
    change HasSum (fun m => phase a η ^ m • (C m - D n m)) (R (parameter lam a η) - H η β n)
    simp only [smul_sub]
    exact (hCF η).sub (hDF η n)

/-- The full order, telescoping and lattice-domination estimates for the
binomial resolvent averages. -/
theorem resolvent_filter_estimates {hL : IsLatticeComplexification j} {U : (E →L[ℂ] E)ˣ}
    (hU : IsTorsion j hL U) (R : ℂ → E →L[ℂ] E) (hr : HasResolventIdentity R)
    (lam η β : ℝ) (hlam : 0 < lam) (n : ℕ)
    (hpos : ∀ a : ℝ, 0 < a → PreservesRealCone j (R ((lam:ℂ)+a)))
    (hrad : ∀ a : ℝ, 0 < a → spectralRadius ℂ ((a:ℂ) • R ((lam:ℂ)+a)) < 1) :
    let A := freqAverage U R lam
    PreservesRealCone j (A 0 β (n+1)) ∧ OperatorLE j (A 0 β (n+1)) (A 0 β n) ∧
      OperatorLE j (A 0 β n) (R lam) ∧
      OperatorLE j (R lam - A 0 β n) (n • (R lam - A 0 β 1)) ∧
      DominatedBy j hL (A η β n) (A 0 β n) ∧
      DominatedBy j hL (R ((lam:ℂ)+(η:ℂ)*Complex.I) - A η β n) (R lam - A 0 β n) := by
  have h (a : ℝ) (ha : 0 < a) :=
    discrete_filter_estimates hU R hr lam a η β hlam ha n (hpos a ha) (hrad a ha)
  have ht (t : ℝ) (k : ℕ) := discreteAverage_tendsto U R hr lam t β hlam k
  have hR : Tendsto (fun a => R (parameter lam a η)) atTop (𝓝 (R ((lam:ℂ)+(η:ℂ)*Complex.I))) :=
    (continuousAt_resolvent R hr (by simpa)).tendsto.comp (parameter_tendsto lam η)
  have h₀ := tendsto_const_nhds (f := atTop (α := ℝ)) (x := R (lam:ℂ))
  have large := eventually_gt_atTop (0:ℝ)
  refine ⟨cone_of_tendsto (ht 0 (n+1)) (large.mono fun a ha => (h a ha).1), ?_, ?_, ?_, ?_, ?_⟩
  · exact cone_of_tendsto ((ht 0 n).sub (ht 0 (n+1))) (large.mono fun a ha => (h a ha).2.1)
  · exact cone_of_tendsto (h₀.sub (ht 0 n)) (large.mono fun a ha => (h a ha).2.2.1)
  · exact cone_of_tendsto (((h₀.sub (ht 0 1)).const_smul n).sub (h₀.sub (ht 0 n)))
      (large.mono fun a ha => (h a ha).2.2.2.1)
  · exact dominatedBy_of_tendsto hL (ht η n) (ht 0 n) (large.mono fun a ha => (h a ha).2.2.2.2.1)
  · exact dominatedBy_of_tendsto hL (hR.sub (ht η n)) (h₀.sub (ht 0 n))
      (large.mono fun a ha => (h a ha).2.2.2.2.2)

end CyclicityFilter
