module

public import P.PairingResidueWeights_M05742
public import P.SubmodulePreorder_M44948
public import P.ConstantRadiusFamilyEstimate_M39815

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.LocalMeasureChoice
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : local_measure_index W (m + 1)} {Z : Fin (r + 1) → characteristic_locus → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem sum_truncated_sub_succ {f : ℕ → ℝ≥0} (hf : Antitone f) (l : ℕ) : ∀ n : ℕ,
    ∑ j ∈ Finset.range n, (if l ≤ j then f j - f (j + 1) else 0) = f l - f (max l n)
  | 0 => by rw [Finset.sum_range_zero, max_eq_left (Nat.zero_le l), tsub_self]
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_truncated_sub_succ hf l n]
    by_cases h : l ≤ n
    · rw [if_pos h, max_eq_right h, max_eq_right (by omega : l ≤ n + 1)]
      exact tsub_add_tsub_cancel (hf h) (hf (Nat.le_succ n))
    · rw [if_neg h, max_eq_left (by omega : n ≤ l), max_eq_left (by omega : n + 1 ≤ l), tsub_self, add_zero]

theorem relation_row_recovers_coeff (hc : coefficient_level_condition (m + 1) c) (i : Fin (r + 1)) (l : ℕ) :
    Ari_102.number_field_zeta_condition.norm_kronecker_eq_mul (fun j : Fin (m + 1) => exi_102 (m + 1) c (i, j)) l = c i l := by
  have h := sum_truncated_sub_succ (hc.1 i) l (m + 1)
  rw [hc.2 i (max l (m + 1)) (le_max_right l (m + 1)), tsub_zero] at h
  exact (Fin.sum_univ_eq_sum_range (fun j => if l ≤ j then c i j - c i (j + 1) else 0) (m + 1)).trans h

theorem exists_positive_recursive_weight (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) : ∃ μ ∈ ima_100 p, 0 < recursive_weight_bound U μ := by
  by_contra eva_108
  push_neg at eva_108
  have h0 : recursive_weight_bound U = 0 := by
    funext μ
    by_cases hμ : μ ∈ U
    · exact le_antisymm (eva_108 μ (hUI hμ)) (by positivity)
    · simp [recursive_weight_bound, hμ]
  have h := ok.pos
  rw [h0] at h
  simp [pri_101] at h

theorem coordinate_relation_bound (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (hc : coefficient_level_condition (m + 1) c) (hic : prime_sign_condition p (eq_zero_of_forall_lie_eq_zero c U))
    (i : Fin r) (k : ℕ) :
    Ari_102.number_field_zeta_condition.norm_kronecker_eq_mul (fun j : Fin (m + 1) => exi_102 (m + 1) c (i.castSucc, j)) (k + 1) ≤
      Ari_102.number_field_zeta_condition.norm_kronecker_eq_mul (fun j : Fin (m + 1) => exi_102 (m + 1) c (i.succ, j)) k := by
  rw [relation_row_recovers_coeff hc, relation_row_recovers_coeff hc]
  obtain ⟨μ, hμ, hpos⟩ := exists_positive_recursive_weight hUI ok
  have h := hic.2 i k μ hμ
  simp only [eq_zero_of_forall_lie_eq_zero, Pi.smul_apply, smul_eq_mul] at h
  exact le_of_mul_le_mul_right h hpos

def witt_matrix_transform (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)) : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p) :=
  Matrix.of fun i l => (p : witt_vector_ring p) ^ ((l : ℕ) - i) * M i l

omit [NeZero p] in
theorem residue_matrix_triangular (i : Fin r) (y : witt_vector_ring p) :
    (transvection i.castSucc i.succ y : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)).BlockTriangular id := by
  intro j l hlj
  have hjl : j ≠ l := (ne_of_lt hlj).symm
  simp only [transvection, Matrix.add_apply, Matrix.one_apply_ne hjl, Matrix.single_apply, zero_add]
  rw [if_neg]
  rintro ⟨rfl, rfl⟩
  exact absurd hlj (lt_asymm ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)))

omit [NeZero p] in
theorem scaled_transvection_identity {M : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)} (hM : M.BlockTriangular id)
    (i : Fin r) (y : witt_vector_ring p) :
    witt_matrix_transform (transvection i.castSucc i.succ y * M) =
      transvection i.castSucc i.succ ((p : witt_vector_ring p) * y) * witt_matrix_transform M := by
  ext j l
  by_cases hj : j = i.castSucc
  · subst hj
    simp only [witt_matrix_transform, Matrix.of_apply, transvection_mul_apply_same]
    by_cases hl : (i.succ : ℕ) ≤ l
    · have e : (l : ℕ) - (i.castSucc : ℕ) = ((l : ℕ) - (i.succ : ℕ)) + 1 := by
        simp only [Fin.coe_castSucc, Fin.val_succ] at hl ⊢
        omega
      rw [e, pow_succ]
      ring
    · rw [hM (show id l < id i.succ from (Fin.lt_def.2 (by omega) : l < i.succ))]
      ring
  · simp only [witt_matrix_transform, Matrix.of_apply, transvection_mul_apply_of_ne, hj, ne_eq, not_false_eq_true]

omit [NeZero p] in
theorem matrix_transform_one_1 : witt_matrix_transform (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)) = 1 := by
  ext i l
  by_cases h : i = l
  · subst h
    simp [witt_matrix_transform]
  · simp [witt_matrix_transform, Matrix.one_apply_ne h]

omit [NeZero p] in
theorem matrix_transform_scalar_step (y : witt_vector_ring p) : witt_matrix_transform (scalar_step_matrix r y) = scalar_step_matrix r ((p : witt_vector_ring p) * y) := by
  ext i l
  simp only [witt_matrix_transform, scalar_step_matrix, Matrix.of_apply]
  ring

omit [NeZero p] in
theorem transvection_mul_eq_update_row (a b : Fin (r + 1)) (t : witt_vector_ring p) (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)) :
    transvection a b t * M = M.updateRow a (M a + t • M b) := by
  ext j l
  by_cases hj : j = a
  · subst hj
    simp [transvection_mul_apply_same, updateRow_self]
  · rw [transvection_mul_apply_of_ne (ha := hj), updateRow_ne hj]

omit [NeZero p] in
theorem lifted_basis_mul_scalar_step {M : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)} (hu : M.BlockTriangular id)
    (hd : ∀ j, M j j = 1) (x : witt_vector_ring p) : IntegralDifferentialBasis (witt_matrix_transform M * scalar_step_matrix r x) := by
  refine ExactFibreBounds.Fra_100.residue_ring_matrix_bound.lifted_basis_of_is_unit_det ?_
  have hs : (witt_matrix_transform M).BlockTriangular id := fun j l h => by simp only [witt_matrix_transform, Matrix.of_apply, hu h, mul_zero]
  rw [Matrix.det_mul, Matrix.det_of_upperTriangular hs, det_elementary_matrix_1]
  simp [witt_matrix_transform, hd]

theorem residue_matrix_affine_estimate (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hc : coefficient_level_condition (m + 1) c) (hic : prime_sign_condition p (eq_zero_of_forall_lie_eq_zero c U)) (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (x : witt_vector_ring p)
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (witt_vector_ring p)) (i : Fin r) (y : witt_vector_ring p)
    (hM : M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧
      ξ Z (witt_matrix_transform M * scalar_step_matrix r x) (exi_102 (m + 1) c) = ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) c)) :
    (transvection i.castSucc i.succ y * M).BlockTriangular id ∧
      (∀ j, (transvection i.castSucc i.succ y * M) j j = 1) ∧
      ξ Z (witt_matrix_transform (transvection i.castSucc i.succ y * M) * scalar_step_matrix r x) (exi_102 (m + 1) c) =
        ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) c) := by
  obtain ⟨hu, hd, hm⟩ := hM
  refine ⟨(residue_matrix_triangular i y).mul hu, fun j => ?_, ?_⟩
  · by_cases hj : j = i.castSucc
    · subst hj
      have h0 : M i.succ i.castSucc = 0 := hu (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      rw [transvection_mul_apply_same, h0, mul_zero, add_zero, hd]
    · rw [transvection_mul_apply_of_ne (ha := hj), hd]
  · have eva_108 : i.castSucc ≠ i.succ := ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)).ne
    have hw := lifted_basis_mul_scalar_step hu hd x
    have hs := hξ.2.finite_polynomial_system_estimate Z (witt_matrix_transform M * scalar_step_matrix r x) (exi_102 (m + 1) c) i.castSucc i.succ 1 y eva_108 int_109 hw
      (fun k => coordinate_relation_bound hUI ok hc hic i k)
    rw [pow_one] at hs
    rw [scaled_transvection_identity hu, Matrix.mul_assoc, transvection_mul_eq_update_row]
    exact hs.trans hm

theorem witt_coordinate_congr (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hc : coefficient_level_condition (m + 1) c) (hic : prime_sign_condition p (eq_zero_of_forall_lie_eq_zero c U)) (int_109 : siegel_uniformization_1 fun ω α => Z α ω) {x x' : witt_vector_ring p}
    (hx : x.coeff 0 = x'.coeff 0) :
    ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) c) = ξ Z (scalar_step_matrix r x') (exi_102 (m + 1) c) := by
  obtain ⟨y, hy⟩ := ExactFibreBounds.Fra_100.residue_matrix_condition_2.prime_dvd_of_zero_witt_coeff (x := x' - x) (by
    rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
      hx, sub_self])
  have hQ := scalar_step_induction r (fun M => M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧
      ξ Z (witt_matrix_transform M * scalar_step_matrix r x) (exi_102 (m + 1) c) = ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) c))
    ⟨Matrix.blockTriangular_one, fun j => Matrix.one_apply_eq j, by rw [matrix_transform_one_1, Matrix.one_mul]⟩
    (fun M i t hM => residue_matrix_affine_estimate S hUI ok hξ hc hic int_109 x M i t hM) y
  have hx' : x' = (p : witt_vector_ring p) * y + x := by rw [← hy]; ring
  rw [hx', ← matrix_family_mul, ← matrix_transform_scalar_step, hQ.2.2]

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.LocalMeasureChoice
