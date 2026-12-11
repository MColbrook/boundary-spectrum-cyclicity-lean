module

public import BanLatPort.Operators.Extension.HahnBanach

/-!
# Extension of the real coordinates of a phase multiplier

A real coordinate of multiplication by a unimodular function satisfies
`|T x| ≤ |x|`. The vector-lattice Hahn–Banach theorem extends this
estimate to a Dedekind complete ambient lattice. The extension is unique
on an order-dense subspace. Order density is expressed directly as the
existence of a strictly positive subspace element below every positive element.
-/

@[expose] public section

namespace CyclicityPalo

open Set

variable {F : Type*} [AddCommGroup F] [ConditionallyCompleteLattice F]
  [IsOrderedAddMonoid F] [VectorLattice F]

/-- Real-coordinate domination is preserved in the extension from a linear subspace. -/
theorem exists_abs_dominated_extension (D : Submodule ℝ F) (T : D →ₗ[ℝ] F)
    (hT : ∀ x : D, |T x| ≤ |(x : F)|) :
    ∃ S : F →ₗ[ℝ] F, (∀ x : D, S x = T x) ∧ ∀ x : F, |S x| ≤ |x| := by
  obtain ⟨S, he, hS⟩ := LinearMap.exists_extension_of_le_sublinear D T (fun x : F => |x|)
    (fun r hr x => by rw [abs_smul' x r, abs_of_nonneg hr.le])
    (fun x y => abs_add_le x y) (fun x => (le_abs_self _).trans (hT x))
  refine ⟨S, he, fun x => ?_⟩
  rw [abs, sup_le_iff]
  exact ⟨hS x, by simpa only [map_neg, abs_neg] using hS (-x)⟩

/-- Positive approximants from an order-dense subspace have supremum the element
they approximate. The argument adapts the proof for sublattices by Raúl Enrique
Pariente-Martín in BanLat's `Operators.Extension.OrderContinuous` (Apache-2.0,
commit `c7b8f33e7666d5bc64aa2778383b464ad29e974c`). -/
theorem isLUB_subspace_positiveBelow [IsVLArchimedean F] (D : Submodule ℝ F)
    (hd : ∀ ⦃x : F⦄, 0 < x → ∃ w ∈ D, 0 < w ∧ w ≤ x) {x : F} (hx : 0 ≤ x) :
    IsLUB {y : F | y ∈ D ∧ 0 ≤ y ∧ y ≤ x} x := by
  refine ⟨fun _ h => h.2.2, ?_⟩
  intro b hb
  by_contra hxb
  have hgap : 0 < x - (b ⊓ x) := sub_pos.mpr <|
    (inf_le_right : b ⊓ x ≤ x).lt_of_not_ge (fun h => hxb (h.trans inf_le_left))
  obtain ⟨w, hw, hwpos, hwle⟩ := hd hgap
  have hmul : ∀ n : ℕ, n • w ≤ x := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n hn =>
      have hnb : n • w ≤ b := hb ⟨D.nsmul_mem hw n, nsmul_nonneg hwpos.le n, hn⟩
      rw [succ_nsmul]
      calc n • w + w ≤ b ⊓ x + (x - (b ⊓ x)) := add_le_add (le_inf hnb hn) hwle
           _ = x := by abel
  exact hwpos.not_ge (IsVLArchimedean.le_zero_of_forall_nsmul_le hmul)

/-- An operator with `|L x| ≤ |x|` that vanishes on an order-dense subspace is zero. -/
theorem eq_zero_of_abs_dominated_of_orderDense [IsVLArchimedean F]
    (D : Submodule ℝ F) (hd : ∀ ⦃x : F⦄, 0 < x → ∃ w ∈ D, 0 < w ∧ w ≤ x)
    (L : F →ₗ[ℝ] F) (hL : ∀ x : F, |L x| ≤ |x|)
    (hzero : ∀ y ∈ D, L y = 0) : L = 0 := by
  have hz (x : F) (hx : 0 ≤ x) : L x = 0 := by
    have h : x ≤ x - |L x| := (isLUB_subspace_positiveBelow D hd hx).2 (by
      intro y hy
      have h' := hL (x - y)
      rw [map_sub, hzero y hy.1, sub_zero, abs_of_nonneg (sub_nonneg.mpr hy.2.2)] at h'
      exact le_sub_comm.mp h')
    exact (abs_eq_zero_iff_zero _).mp
      (le_antisymm (by simpa using (le_sub_iff_add_le.mp h)) (abs_nonneg _))
  ext x
  rw [← posPart_sub_negPart x, map_sub, hz _ (posPart_nonneg x), hz _ (negPart_nonneg x)]
  simp

/-- In the order of the lattice, the distances to an order-dense subspace have
infimum zero. The subspace need not be norm dense. -/
theorem le_zero_of_le_abs_sub_orderDense [IsVLArchimedean F]
    (D : Submodule ℝ F) (hd : ∀ ⦃x : F⦄, 0 < x → ∃ w ∈ D, 0 < w ∧ w ≤ x)
    {x v : F} (h : ∀ y ∈ D, v ≤ |x - y|) : v ≤ 0 := by
  have positive_approx {a w : F} (ha : 0 ≤ a)
      (hw : ∀ y ∈ D, 0 ≤ y → y ≤ a → w ≤ a - y) : w ≤ 0 := by
    have hb : a ≤ a - w := (isLUB_subspace_positiveBelow D hd ha).2
      (fun y hy => le_sub_comm.mp (hw y hy.1 hy.2.1 hy.2.2))
    simpa using le_sub_iff_add_le.mp hb
  apply positive_approx (negPart_nonneg x)
  intro q hq hq0 hqb
  apply sub_nonpos.mp
  apply positive_approx (posPart_nonneg x)
  intro p hp hp0 hpb
  have hdist : x - (p - q) = (x⁺ - p) - (x⁻ - q) := by
    nth_rw 1 [← posPart_sub_negPart x]
    abel
  have he : |x - (p - q)| ≤ |x⁺ - p| + |x⁻ - q| := by
    rw [hdist, sub_eq_add_neg (x⁺ - p) (x⁻ - q)]
    simpa only [abs_neg] using abs_add_le (x⁺ - p) (-(x⁻ - q))
  have hbound := (h (p - q) (D.sub_mem hp hq)).trans he
  rw [abs_of_nonneg (sub_nonneg.mpr hpb), abs_of_nonneg (sub_nonneg.mpr hqb)] at hbound
  exact sub_le_iff_le_add.mpr hbound

/-- Order-Lipschitz estimates may be checked on pairs from an order-dense
subspace. This two-variable form applies to rotations and the complex modulus. -/
theorem le_zero_of_le_sum_abs_sub_orderDense [IsVLArchimedean F]
    (D : Submodule ℝ F) (hd : ∀ ⦃x : F⦄, 0 < x → ∃ w ∈ D, 0 < w ∧ w ≤ x)
    {x y v : F} (h : ∀ p ∈ D, ∀ q ∈ D, v ≤ |x - p| + |y - q|) : v ≤ 0 := by
  apply le_zero_of_le_abs_sub_orderDense D hd (x := y)
  intro q hq
  apply sub_nonpos.mp
  apply le_zero_of_le_abs_sub_orderDense D hd (x := x)
  exact fun p hp => sub_le_iff_le_add.mpr (h p hp q hq)

/-- A fixed positive real constant in an order-Lipschitz bound does not
affect passage from the subspace to the full lattice. -/
theorem le_zero_of_le_scaled_sum_abs_sub_orderDense [IsVLArchimedean F]
    (D : Submodule ℝ F) (hd : ∀ ⦃x : F⦄, 0 < x → ∃ w ∈ D, 0 < w ∧ w ≤ x)
    {x y v : F} {c : ℝ} (hc : 0 < c)
    (h : ∀ p ∈ D, ∀ q ∈ D, v ≤ c • (|x - p| + |y - q|)) : v ≤ 0 := by
  have hl : c⁻¹ • v ≤ 0 := by
    apply le_zero_of_le_sum_abs_sub_orderDense D hd (x := x) (y := y)
    intro p hp q hq
    have h' := smul_le_smul_of_nonneg_left (h p hp q hq) (inv_nonneg.mpr hc.le)
    simpa only [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] using h'
  simpa only [smul_smul, mul_inv_cancel₀ hc.ne', one_smul, smul_zero] using
    smul_le_smul_of_nonneg_left hl hc.le

/-- Any lattice-valued function of two real coordinates with an order-Lipschitz
bound has its values determined by an order-dense subspace. -/
theorem eq_zero_of_orderLipschitz_on_orderDense [IsVLArchimedean F]
    (D : Submodule ℝ F) (hd : ∀ ⦃x : F⦄, 0 < x → ∃ w ∈ D, 0 < w ∧ w ≤ x)
    (H : F → F → F) {c : ℝ} (hc : 0 < c)
    (hL : ∀ x y p q, |H x y - H p q| ≤ c • (|x - p| + |y - q|))
    (hD : ∀ p ∈ D, ∀ q ∈ D, H p q = 0) (x y : F) : H x y = 0 := by
  apply (abs_eq_zero_iff_zero _).mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_zero_of_le_scaled_sum_abs_sub_orderDense D hd (x := x) (y := y) hc
  intro p hp q hq
  simpa only [hD p hp q hq, sub_zero] using hL x y p q

/-- Every real linear map dominated by a multiple of the identity is
uniquely determined by restriction to an order-dense subspace. -/
theorem eq_zero_of_linear_abs_le_const_on_dense [IsVLArchimedean F]
    (D : Submodule ℝ F) (hd : ∀ ⦃x : F⦄, 0 < x → ∃ w ∈ D, 0 < w ∧ w ≤ x)
    (T : F →ₗ[ℝ] F) {c : ℝ} (hc : 0 < c) (hT : ∀ x : F, |T x| ≤ c • |x|)
    (hD : ∀ p ∈ D, T p = 0) : T = 0 := by
  ext x
  apply eq_zero_of_orderLipschitz_on_orderDense D hd (fun v _ => T v) hc
      (x := x) (y := 0)
  · intro v w p q
    rw [← T.map_sub]
    exact (hT _).trans (smul_le_smul_of_nonneg_left
      (le_add_of_nonneg_right (abs_nonneg (w - q))) hc.le)
  · intro p hp _ _
    exact hD p hp

omit [VectorLattice F] in
private theorem abs_sub_le_abs_sum (a b : F) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

/-- Commutation and the sum-of-squares identity extend from the order-dense
phase domain to the whole lattice. -/
theorem phase_inverse_identities_of_orderDense [IsVLArchimedean F]
    (D : Submodule ℝ F) (hd : ∀ ⦃x : F⦄, 0 < x → ∃ w ∈ D, 0 < w ∧ w ≤ x)
    (A B : F →ₗ[ℝ] F) (hA : ∀ x, |A x| ≤ |x|) (hB : ∀ x, |B x| ≤ |x|)
    (hC : ∀ p ∈ D, A (B p) = B (A p))
    (hS : ∀ p ∈ D, A (A p) + B (B p) = p) :
    (∀ x, A (B x) = B (A x)) ∧ ∀ x, A (A x) + B (B x) = x := by
  have hcomm : A.comp B - B.comp A = 0 := by
    apply eq_zero_of_linear_abs_le_const_on_dense D hd _ (c := 2) (by norm_num)
    · intro x
      calc |A (B x) - B (A x)| ≤ |A (B x)| + |B (A x)| := abs_sub_le_abs_sum _ _
           _ ≤ |x| + |x| := add_le_add ((hA _).trans (hB x)) ((hB _).trans (hA x))
           _ = (2 : ℝ) • |x| := by rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
    · exact fun p hp => sub_eq_zero.mpr (hC p hp)
  have hsquare : A.comp A + B.comp B - LinearMap.id = 0 := by
    apply eq_zero_of_linear_abs_le_const_on_dense D hd _ (c := 3) (by norm_num)
    · intro x
      calc |(A (A x) + B (B x)) - x| ≤ |A (A x) + B (B x)| + |x| := abs_sub_le_abs_sum _ _
           _ ≤ (|x| + |x|) + |x| := add_le_add
             ((abs_add_le _ _).trans (add_le_add ((hA _).trans (hA x)) ((hB _).trans (hB x))))
             (le_refl _)
           _ = (3 : ℝ) • |x| := by
             rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
    · exact fun p hp => sub_eq_zero.mpr (hS p hp)
  exact ⟨fun x => sub_eq_zero.mp (LinearMap.congr_fun hcomm x),
    fun x => sub_eq_zero.mp (LinearMap.congr_fun hsquare x)⟩

/-- Two order-contractive real multiplier coordinates preserve a lattice
modulus everywhere as soon as they do on pairs from an order-dense subspace.
The only property of the modulus used here is the reverse triangle estimate. -/
theorem modulus_preserved_of_orderDense [IsVLArchimedean F]
    (D : Submodule ℝ F) (hd : ∀ ⦃x : F⦄, 0 < x → ∃ w ∈ D, 0 < w ∧ w ≤ x)
    (A B : F →ₗ[ℝ] F) (hA : ∀ x, |A x| ≤ |x|) (hB : ∀ x, |B x| ≤ |x|)
    (M : F → F → F) (hM : ∀ x y p q, |M x y - M p q| ≤ |x - p| + |y - q|)
    (hD : ∀ p ∈ D, ∀ q ∈ D, M (A p - B q) (B p + A q) = M p q)
    (x y : F) : M (A x - B y) (B x + A y) = M x y := by
  let N := fun x y => M (A x - B y) (B x + A y)
  let H := fun x y => N x y - M x y
  apply sub_eq_zero.mp
  apply eq_zero_of_orderLipschitz_on_orderDense D hd H (c := 3) (by norm_num)
  · intro x y p q
    let d := |x - p| + |y - q|
    have h₁ : |(A x - B y) - (A p - B q)| ≤ d := by
      rw [show (A x - B y) - (A p - B q) = A (x - p) - B (y - q) by simp only [map_sub]; abel]
      exact (abs_sub_le_abs_sum _ _).trans (add_le_add (hA _) (hB _))
    have h₂ : |(B x + A y) - (B p + A q)| ≤ d := by
      rw [show (B x + A y) - (B p + A q) = B (x - p) + A (y - q) by simp only [map_sub]; abel]
      exact (abs_add_le _ _).trans (add_le_add (hB _) (hA _))
    have hN : |N x y - N p q| ≤ d + d := (hM _ _ _ _).trans (add_le_add h₁ h₂)
    calc
      |H x y - H p q| = |(N x y - N p q) - (M x y - M p q)| := by
        dsimp only [H]; congr 1; abel
      _ ≤ |N x y - N p q| + |M x y - M p q| := abs_sub_le_abs_sum _ _
      _ ≤ (d + d) + d := add_le_add hN (hM x y p q)
      _ = (3 : ℝ) • d := by
        rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  · intro p hp q hq
    exact sub_eq_zero.mpr (hD p hp q hq)

end CyclicityPalo
