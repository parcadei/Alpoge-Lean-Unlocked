module

public import P.FieldRangeLeOfRatiosGenerate_M06834
public import P.AevalNeZeroOfInvariantSpecialization_M08206
public import P.CastTranslationMatrix_M36539
public import P.NatDegreeIndexedPolynomialLe_M19472

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminant_1

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial

variable {A : DenseRationalPlaceSystem} {k : ℕ}

theorem arithmetic_mem (z : A.M.F) (R : ℕ) (U : Matrix (Fin (2 * R)) (Fin (2 * R)) ℚ)
    (hU : ∀ i j, i < j → U i j = 0) (x : Fin (2 * R) → A.M.W) (hx : x ∈ (exists_common_integral_basis z R).1) :
    arithmeticAction_1 A.M.W U x ∈ (exists_common_integral_basis z R).1 := by
  unfold exists_common_integral_basis at hx ⊢
  rw [weighted_atlas_transform.mem_coordinate_product_iff] at hx ⊢
  intro i
  have e : (fun _ : Unit => arithmeticAction_1 A.M.W U x i) = ∑ j, U i j • (fun _ : Unit => x j) := by
    funext _
    simp [binary_map_apply_eq_sum, Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hij : i < j
  · rw [hU i j hij, zero_smul]
    exact Submodule.zero_mem _
  · have hle : ((R : ℝ) - (i : ℕ)) ≤ (R : ℝ) - (j : ℕ) := by
      have : (j : ℕ) ≤ (i : ℕ) := not_lt.mp hij
      have : ((j : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    exact Submodule.smul_mem _ _ (int_102.Sub.subobject_le_iff.mp (z.anti hle) _ (hx j))

theorem exists_lower_triangular_left_inverse {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (hM : ∀ i j, i < j → M i j = 0)
    (hd : ∀ i, M i i ≠ 0) : ∃ U : Matrix (Fin n) (Fin n) ℚ, (∀ i j, i < j → U i j = 0) ∧ U * M = 1 := by
  have hB : M.BlockTriangular OrderDual.toDual := fun i j h => hM i j (OrderDual.toDual_lt_toDual.mp h)
  have dif_105 : IsUnit M.det := by
    rw [Matrix.det_of_lowerTriangular M hB]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)
  letI := M.invertibleOfIsUnitDet dif_105
  refine ⟨M⁻¹, fun i j hij => ?_, Matrix.nonsing_inv_mul M dif_105⟩
  exact Matrix.blockTriangular_inv_of_blockTriangular hB (OrderDual.toDual_lt_toDual.mpr hij)

theorem map_coordinate_transform (F : IntegralNodeData A k) :
    (F.S.map (cast_int_matrix ℚ F.lie_coordinate_transform) : A.M.Sub (Fin (k * (2 * F.local_pair_relation)))) = F.E.map_111 (k * (2 * F.local_pair_relation)) := by
  have cast_int_matrix_mul : ∀ {m n o : Type} [Fintype n] (P : Matrix m n ℤ) (Q : Matrix n o ℤ),
      cast_int_matrix ℚ (P * Q) = cast_int_matrix ℚ P * cast_int_matrix ℚ Q := fun P Q => by
    ext i j
    simp [cast_int_matrix, Matrix.mul_apply]
  have cast_int_selection_matrix : ∀ v : Fin k,
      cast_int_matrix ℚ (complexity_select_option ℤ fun j : Fin (2 * F.local_pair_relation) => (j, v)) = complexity_select_option ℚ fun j : Fin (2 * F.local_pair_relation) => (j, v) := by
    intro v
    ext i j
    simp only [cast_int_matrix, Matrix.map_apply, complexity_select_option]
    split_ifs <;> simp
  have hs : ∀ c : ℤ, cast_int_matrix ℚ (ExtendedRiemannHypothesis_1.AdicLiftingConditions.gal_200 c) = !![1, -(c : ℚ); 0, 1] := by
    intro c
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ExtendedRiemannHypothesis_1.AdicLiftingConditions.gal_200, cast_int_matrix]
  have hG : F.E.map_111 (k * (2 * F.local_pair_relation)) = ⨅ v, (exists_common_integral_basis (F.E.z v) F.local_pair_relation).exi_108
      (cast_int_matrix ℚ (ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialPrimeFactors.integer_coefficient_matrix_1 (F.node v) (2 * F.local_pair_relation) (k * (2 * F.local_pair_relation)))) := by
    rw [weighted_atlas_transform.Data_1.rectangular_matrix_image_bound]
    refine iInf_congr fun v => ?_
    rw [F.r_eq_of_denominator_ne_zero v, F.E.cast v, F.node_value_eq v, hs, ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialPrimeFactors.cast_translation_matrix]
  obtain ⟨L, hL⟩ := ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialMatrix_2.exists_left_inverse_coordinate_transform F
  have hR : cast_int_matrix ℚ F.lie_coordinate_transform * L = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv
      ((finCongr (Nat.mul_comm k (2 * F.local_pair_relation))).trans finProdFinEquiv.symm).symm).mp hL
  choose T h_iff_20 h_loc_10579 h_loc_6248 using fun v => ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialSizeBounds_1.node_shift_matrix_identity F v
  have blo_104 : ∀ v, cast_int_matrix ℚ (ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialPrimeFactors.integer_coefficient_matrix_1 (F.node v) (2 * F.local_pair_relation) (k * (2 * F.local_pair_relation))) *
      cast_int_matrix ℚ F.lie_coordinate_transform = cast_int_matrix ℚ (T v) * complexity_select_option ℚ (fun j : Fin (2 * F.local_pair_relation) => (j, v)) := by
    intro v
    rw [← cast_int_matrix_mul, h_loc_6248 v, cast_int_matrix_mul, cast_int_selection_matrix]
  have h_loc_19859 : ∀ v (i j : Fin (2 * F.local_pair_relation)), i < j → cast_int_matrix ℚ (T v) i j = 0 := by
    intro v i j hij
    simp [cast_int_matrix, h_iff_20 v i j hij]
  rw [hG]
  apply le_antisymm
  · refine le_iInf fun v => ?_
    rw [int_102.Sub.subobject_le_iff]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.mp hy
    rw [int_102.Sub.mem_matrix_preimage_iff, ← matrix_mul_action_eq_comp_apply, blo_104 v, matrix_mul_action_eq_comp_apply, action_select_eq_comp]
    rw [IntegralNodeData.S, int_102.Sub.mem_weighted_product_iff] at hx
    exact arithmetic_mem _ _ _ (h_loc_19859 v) _ (hx v)
  · rw [int_102.Sub.subobject_le_iff]
    intro y hy
    refine int_102.Sub.variable_pow_eq_sum_iff_map.mpr ⟨arithmeticAction_1 A.M.W L y, ?_, by rw [← matrix_mul_action_eq_comp_apply, hR, one_matrix_action]⟩
    rw [IntegralNodeData.S, int_102.Sub.mem_weighted_product_iff]
    intro v
    have hyv := int_102.Sub.mem_matrix_preimage_iff.mp (int_102.Sub.subobject_le_iff.mp (iInf_le _ v) y hy)
    have hy' : y = arithmeticAction_1 A.M.W (cast_int_matrix ℚ F.lie_coordinate_transform) (arithmeticAction_1 A.M.W L y) := by rw [← matrix_mul_action_eq_comp_apply, hR, one_matrix_action]
    rw [hy', ← matrix_mul_action_eq_comp_apply, blo_104 v, matrix_mul_action_eq_comp_apply, action_select_eq_comp] at hyv
    obtain ⟨U, hle_119, h_loc_24473⟩ := exists_lower_triangular_left_inverse (cast_int_matrix ℚ (T v)) (h_loc_19859 v) fun i => by
      simp only [cast_int_matrix, Matrix.map_apply, h_loc_10579 v i]
      exact_mod_cast pow_ne_zero _ (ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialMatrix_2.aeval_ne_zero_of_invariant_specialization F v)
    have h := arithmetic_mem _ _ U hle_119 _ hyv
    rwa [← matrix_mul_action_eq_comp_apply, h_loc_24473, one_matrix_action] at h

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminant_1
