module

public import LatticeProofs

@[expose] public section

namespace CyclicityFilter

open CyclicityPalo

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]

/-- Real and imaginary coordinates in the given complexification. -/
noncomputable def parts (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j) (x : E) : F × F :=
  (hL.unique_parts x).choose

theorem parts_spec (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j) (x : E) :
    x = j (parts j hL x).1 + Complex.I • j (parts j hL x).2 :=
  (hL.unique_parts x).choose_spec.1

theorem parts_of_eq {j : F →ₗᵢ[ℝ] E} (hL : IsLatticeComplexification j) {x : E} {u v : F}
    (hx : x = j u + Complex.I • j v) : parts j hL x = (u, v) :=
  ((hL.unique_parts x).choose_spec.2 (u,v) hx).symm

/-- The least upper bound of all rotated real parts. -/
noncomputable def latticeAbs (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j) (x : E) : F :=
  (hL.modulus_norm (parts j hL x).1 (parts j hL x).2).choose

theorem latticeAbs_isLUB {j : F →ₗᵢ[ℝ] E} (hL : IsLatticeComplexification j) {x : E}
    {u v : F} (hx : x = j u + Complex.I • j v) :
    IsLUB (Set.range (fun θ : ℝ => Real.cos θ • u + Real.sin θ • v)) (latticeAbs j hL x) := by
  have h := (hL.modulus_norm (parts j hL x).1 (parts j hL x).2).choose_spec.1
  change IsLUB _ (latticeAbs j hL x) at h
  rwa [parts_of_eq hL hx] at h

theorem norm_latticeAbs (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j) (x : E) :
    ‖latticeAbs j hL x‖ = ‖x‖ :=
  (hL.modulus_norm (parts j hL x).1 (parts j hL x).2).choose_spec.2.symm.trans
    (congrArg norm (parts_spec j hL x).symm)

/-- Order between bounded complex operators, tested on the embedded positive cone. -/
def OperatorLE (j : F →ₗᵢ[ℝ] E) (S T : E →L[ℂ] E) : Prop :=
  PreservesRealCone j (T - S)

/-- Pointwise lattice domination of a complex operator by an operator on the real cone. -/
def DominatedBy (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j) (S T : E →L[ℂ] E) : Prop :=
  ∀ x : E, ∃ b : F, T (j (latticeAbs j hL x)) = j b ∧ latticeAbs j hL (S x) ≤ b

variable [IsOrderedAddMonoid F]

theorem latticeAbs_nonneg (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j) (x : E) :
    0 ≤ latticeAbs j hL x := by
  let u := (parts j hL x).1
  have h := latticeAbs_isLUB hL (parts_spec j hL x)
  have hp : u ≤ latticeAbs j hL x := by simpa [u] using h.1 (Set.mem_range_self 0)
  have hn : -u ≤ latticeAbs j hL x := by simpa [u] using h.1 (Set.mem_range_self Real.pi)
  exact (abs_nonneg u).trans (sup_le hp hn)

theorem latticeAbs_add_le (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j) (x y : E) :
    latticeAbs j hL (x + y) ≤ latticeAbs j hL x + latticeAbs j hL y := by
  obtain ⟨⟨u,v⟩, hx, _⟩ := hL.unique_parts x
  obtain ⟨⟨w,z⟩, hy, _⟩ := hL.unique_parts y
  have hxy : x + y = j (u+w) + Complex.I • j (v+z) := by rw [hx, hy]; simp [add_add_add_comm]
  apply (latticeAbs_isLUB hL hxy).2
  rintro _ ⟨θ, rfl⟩
  simpa only [smul_add, add_add_add_comm] using add_le_add
    ((latticeAbs_isLUB hL hx).1 (Set.mem_range_self θ))
    ((latticeAbs_isLUB hL hy).1 (Set.mem_range_self θ))

variable [IsOrderedModule ℝ F]

theorem latticeAbs_of_nonneg {j : F →ₗᵢ[ℝ] E} (hL : IsLatticeComplexification j)
    {u : F} (hu : 0 ≤ u) : latticeAbs j hL (j u) = u := by
  have h := latticeAbs_isLUB hL (show j u = j u + Complex.I • j (0 : F) by simp)
  apply le_antisymm (h.2 ?_)
  · simpa using h.1 (Set.mem_range_self 0)
  · rintro _ ⟨θ, rfl⟩
    simpa using smul_le_smul_of_nonneg_right (Real.cos_le_one θ) hu

variable [IsScalarTower ℝ ℂ E]

omit [IsOrderedAddMonoid F] in
theorem latticeAbs_smul_le (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j) (c : ℂ) (x : E) :
    latticeAbs j hL (c • x) ≤ ‖c‖ • latticeAbs j hL x := by
  obtain ⟨⟨u,v⟩, hx, _⟩ := hL.unique_parts x
  have hs := (congrArg (c • ·) hx).trans (scalar_times_parts c u v)
  apply (latticeAbs_isLUB hL hs).2
  rintro _ ⟨θ, rfl⟩
  dsimp only
  rw [rotate_scalar_parts]
  exact smul_le_smul_of_nonneg_left ((latticeAbs_isLUB hL hx).1 (Set.mem_range_self _)) (norm_nonneg _)

theorem latticeAbs_smul (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j) (c : ℂ) (x : E) :
    latticeAbs j hL (c • x) = ‖c‖ • latticeAbs j hL x := by
  apply le_antisymm (latticeAbs_smul_le j hL c x)
  by_cases hc : c = 0
  · simpa [hc] using latticeAbs_nonneg j hL (0 : E)
  · have h := smul_le_smul_of_nonneg_left (latticeAbs_smul_le j hL c⁻¹ (c • x)) (norm_nonneg c)
    simpa [smul_smul, hc, norm_ne_zero_iff.mpr hc] using h

theorem latticeAbs_neg (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j) (x : E) :
    latticeAbs j hL (-x) = latticeAbs j hL x := by simpa using latticeAbs_smul j hL (-1) x

omit [IsOrderedModule ℝ F] in
theorem dominatedBy_self {j : F →ₗᵢ[ℝ] E} (hL : IsLatticeComplexification j) {T : E →L[ℂ] E}
    (h : PreservesRealCone j T) : DominatedBy j hL T T := by
  intro x
  refine ⟨realAction h _, realAction_spec h _, ?_⟩
  obtain ⟨⟨u,v⟩, hx, _⟩ := hL.unique_parts x
  have hTx : T x = j (realAction h u) + Complex.I • j (realAction h v) := by
    rw [hx, map_add, map_smul, realAction_spec h u, realAction_spec h v]
  exact positive_modulus_le h u v _ _ (latticeAbs_isLUB hL hx) (latticeAbs_isLUB hL hTx)

theorem latticeAbs_sub_le (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j) (x y : E) :
    |latticeAbs j hL x - latticeAbs j hL y| ≤ latticeAbs j hL (x - y) := by
  have ha := latticeAbs_add_le j hL (x-y) y
  have hb := latticeAbs_add_le j hL (y-x) x
  rw [sub_add_cancel] at ha hb
  rw [← neg_sub x y, latticeAbs_neg] at hb
  apply sup_le (sub_le_iff_le_add.mpr ha)
  rw [neg_sub]
  exact sub_le_iff_le_add.mpr hb

theorem lipschitz_latticeAbs [HasSolidNorm F] (j : F →ₗᵢ[ℝ] E) (hL : IsLatticeComplexification j) :
    LipschitzWith 1 (latticeAbs j hL) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← norm_latticeAbs j hL (x-y)]
  apply norm_le_norm_of_abs_le_abs
  rw [abs_of_nonneg (latticeAbs_nonneg j hL _)]
  exact latticeAbs_sub_le j hL x y

omit [IsOrderedModule ℝ F] [IsScalarTower ℝ ℂ E] in
theorem dominatedBy_iff_cone {j : F →ₗᵢ[ℝ] E} (hL : IsLatticeComplexification j) {S T : E →L[ℂ] E} :
    DominatedBy j hL S T ↔ ∀ x : E, T (j (latticeAbs j hL x)) - j (latticeAbs j hL (S x))
      ∈ j '' Set.Ici 0 := by
  constructor
  · intro h x
    obtain ⟨b, hb, hle⟩ := h x
    exact ⟨b - _, sub_nonneg.mpr hle, by rw [map_sub, hb]⟩
  · intro h x
    obtain ⟨v, hv, he⟩ := h x
    refine ⟨v + _, ?_, le_add_of_nonneg_left hv⟩
    rw [map_add, he, sub_add_cancel]

open Filter Topology

theorem dominatedBy_of_tendsto [HasSolidNorm F] [CompleteSpace F] {ι : Type*}
    {l : Filter ι} [l.NeBot] {j : F →ₗᵢ[ℝ] E} (hL : IsLatticeComplexification j)
    {S T : ι → E →L[ℂ] E} {s t : E →L[ℂ] E} (hS : Tendsto S l (𝓝 s))
    (hT : Tendsto T l (𝓝 t)) (h : ∀ᶠ i in l, DominatedBy j hL (S i) (T i)) :
    DominatedBy j hL s t := by
  rw [dominatedBy_iff_cone]
  intro x
  have hTx : Tendsto (fun i => T i (j (latticeAbs j hL x))) l (𝓝 (t (j (latticeAbs j hL x)))) :=
    ((continuous_eval_const _).tendsto _).comp hT
  have hSx : Tendsto (fun i => S i x) l (𝓝 (s x)) :=
    ((continuous_eval_const _).tendsto _).comp hS
  apply (isClosed_embeddedPositiveCone (j := j)).mem_of_tendsto
    (hTx.sub (j.continuous.continuousAt.tendsto.comp
      ((lipschitz_latticeAbs j hL).continuous.continuousAt.tendsto.comp hSx)))
  filter_upwards [h] with i hi using (dominatedBy_iff_cone hL).mp hi x

omit [IsOrderedModule ℝ F] [IsScalarTower ℝ ℂ E] in
theorem dominatedBy_norm_le [HasSolidNorm F] {j : F →ₗᵢ[ℝ] E}
    {hL : IsLatticeComplexification j} {S T : E →L[ℂ] E} (h : DominatedBy j hL S T) :
    ‖S‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  obtain ⟨b, hb, hle⟩ := h x
  have hpos := latticeAbs_nonneg j hL (S x)
  calc
    ‖S x‖ = ‖latticeAbs j hL (S x)‖ := (norm_latticeAbs _ _ _).symm
    _ ≤ ‖b‖ := by
      apply norm_le_norm_of_abs_le_abs
      rwa [abs_of_nonneg hpos, abs_of_nonneg (hpos.trans hle)]
    _ = ‖T (j (latticeAbs j hL x))‖ := by rw [hb, j.norm_map]
    _ ≤ ‖T‖ * ‖j (latticeAbs j hL x)‖ := T.le_opNorm _
    _ = ‖T‖ * ‖x‖ := by rw [j.norm_map, norm_latticeAbs]

omit [IsOrderedModule ℝ F] [IsScalarTower ℝ ℂ E] in
theorem dominatedBy_add {j : F →ₗᵢ[ℝ] E} {hL : IsLatticeComplexification j}
    {S T S' T' : E →L[ℂ] E} (h : DominatedBy j hL S T) (h' : DominatedBy j hL S' T') :
    DominatedBy j hL (S + S') (T + T') := by
  intro x
  obtain ⟨b, hb, hle⟩ := h x
  obtain ⟨c, hc, hle'⟩ := h' x
  exact ⟨b+c, by simp [hb, hc], (latticeAbs_add_le j hL _ _).trans (add_le_add hle hle')⟩

omit [IsOrderedModule ℝ F] in
theorem dominatedBy_comp {j : F →ₗᵢ[ℝ] E} {hL : IsLatticeComplexification j}
    {S T S' T' : E →L[ℂ] E} (h : DominatedBy j hL S T) (h' : DominatedBy j hL S' T')
    (hT : PreservesRealCone j T) : DominatedBy j hL (S * S') (T * T') := by
  intro x
  obtain ⟨b, hb, hle⟩ := h' x
  obtain ⟨c, hc, hle'⟩ := h (S' x)
  have he : c = realAction hT (latticeAbs j hL (S' x)) :=
    j.injective (hc.symm.trans (realAction_spec hT _))
  refine ⟨realAction hT b, ?_, hle'.trans (he.le.trans (realAction_mono hT hle))⟩
  change T (T' _) = _
  rw [hb, realAction_spec hT]

theorem dominatedBy_unimodular {j : F →ₗᵢ[ℝ] E} {hL : IsLatticeComplexification j}
    {S T : E →L[ℂ] E} (h : DominatedBy j hL S T) {c : ℂ} (hc : ‖c‖ = 1) :
    DominatedBy j hL (c • S) T := by
  intro x
  obtain ⟨b, hb, hle⟩ := h x
  exact ⟨b, hb, by simpa [latticeAbs_smul, hc] using hle⟩

omit [IsOrderedModule ℝ F] [IsScalarTower ℝ ℂ E] in
theorem dominatedBy_mono {j : F →ₗᵢ[ℝ] E} {hL : IsLatticeComplexification j}
    {S T T' : E →L[ℂ] E} (h : DominatedBy j hL S T) (hle : OperatorLE j T T') :
    DominatedBy j hL S T' := by
  intro x
  obtain ⟨b, hb, hs⟩ := h x
  obtain ⟨v,hv,he⟩ := hle (latticeAbs j hL x) (latticeAbs_nonneg _ _ _)
  refine ⟨v+b, ?_, hs.trans (le_add_of_nonneg_left hv)⟩
  rw [map_add, ← he, ← hb]
  simp

omit [IsScalarTower ℝ ℂ E] in
theorem positive_majorant {j : F →ₗᵢ[ℝ] E} {hL : IsLatticeComplexification j}
    {S T : E →L[ℂ] E} (h : DominatedBy j hL S T) : PreservesRealCone j T := by
  intro u hu
  obtain ⟨b,hb,hs⟩ := h (j u)
  rw [latticeAbs_of_nonneg hL hu] at hb
  exact ⟨b,(latticeAbs_nonneg _ _ _).trans hs,hb⟩

theorem norm_le_of_positive_le [HasSolidNorm F] {j : F →ₗᵢ[ℝ] E} (hL : IsLatticeComplexification j)
    {S T : E →L[ℂ] E} (hS : PreservesRealCone j S) (hle : OperatorLE j S T) : ‖S‖ ≤ ‖T‖ :=
  dominatedBy_norm_le (dominatedBy_mono (dominatedBy_self hL hS) hle)

/-- A Fourier series with positive operator coefficients is dominated by its
value at zero frequency. The two operator series converge in norm. -/
theorem dominatedBy_hasSum [HasSolidNorm F] [CompleteSpace F] {ι : Type*}
    {j : F →ₗᵢ[ℝ] E} (hL : IsLatticeComplexification j) {C : ι → E →L[ℂ] E}
    {c : ι → ℂ} {s t : E →L[ℂ] E} (hC : ∀ i, PreservesRealCone j (C i))
    (hc : ∀ i, ‖c i‖ = 1) (hs : HasSum (fun i => c i • C i) s) (ht : HasSum C t) :
    DominatedBy j hL s t := by
  apply dominatedBy_of_tendsto hL hs ht
  apply Filter.Eventually.of_forall
  intro A
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact dominatedBy_self hL (fun _ _ => ⟨0, le_rfl, by simp⟩)
  | insert i A hi ih =>
    simp only [Finset.sum_insert hi]
    exact dominatedBy_add (dominatedBy_unimodular (dominatedBy_self hL (hC i)) (hc i)) ih

end CyclicityFilter
