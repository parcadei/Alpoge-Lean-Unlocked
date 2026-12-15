module

public import P.RowEvalOfProductDvd_M20143
public import P.AevalNeZeroOfInvariantSpecialization_M08206
public import P.ArithmeticMem_M23710
public import P.DiagonalMatrixWeight_M43273
public import P.MatrixActionMemOfMapsLe_M07785
public import P.GeneratedSublatticeOfWeightParity_M54562
public import P.ExistsPeriodEndomorphism_M01150

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix Polynomial MetricCone

namespace IntegralNodeData

variable {A : DenseRationalPlaceSystem} {k : ℕ} (F : IntegralNodeData A k)

def polynomial_coordinate_weight (a : ℕ) (c : Fin k) (n : ℕ) : ℝ :=
  (a : ℝ) ^ (2 * n + 1 - n / k) *
    (∏ m ∈ (Finset.range n).filter (fun m => F.analytic_independence_of_injective_derivative c m ≠ F.analytic_independence_of_injective_derivative c n),
      |((F.node (F.analytic_independence_of_injective_derivative c n) - F.node (F.analytic_independence_of_injective_derivative c m) : ℤ) : ℝ)|) *
    ∏ v, |((F.u a (F.analytic_independence_of_injective_derivative c n) v : ℤ) : ℝ)| ^ (-((2 * F.local_pair_relation : ℕ) : ℤ))

theorem transformed_matrix_entry {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.local_pair_relation))) {degree_filtration_ideal : Matrix (Fin (2 * F.local_pair_relation) × Fin k) (Fin (k * (2 * F.local_pair_relation))) ℚ}
    (hPQ : (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) * degree_filtration_ideal = 1) : ∃ lam : ℚ,
      |lam| = (a : ℚ) ^ (2 * (n : ℕ) + 1 - ((n : ℕ) / k)) *
          (∏ m ∈ (Finset.range n).filter (fun m => F.analytic_independence_of_injective_derivative c m ≠ F.analytic_independence_of_injective_derivative c n),
            |((F.node (F.analytic_independence_of_injective_derivative c n) - F.node (F.analytic_independence_of_injective_derivative c m) : ℤ) : ℚ)|) *
          ∏ v, |((F.u a (F.analytic_independence_of_injective_derivative c n) v : ℤ) : ℚ)| ^ (-((2 * F.local_pair_relation : ℕ) : ℤ)) ∧ lam ≠ 0 ∧
      F.local_pair_row a c n * degree_filtration_ideal *
          rectangular_polynomial_matrix (∏ m ∈ Finset.range n, F.ParameterIdentities a c m) (k * (2 * F.local_pair_relation) - n) (k * (2 * F.local_pair_relation)) =
        lam • binary_monomial_row (F.polynomial_node_pair a (F.analytic_independence_of_injective_derivative c n)) (k * (2 * F.local_pair_relation) - n) ∧
      F.pair_reindex_matrix a c n * degree_filtration_ideal *
          rectangular_polynomial_matrix (∏ m ∈ Finset.range n, F.ParameterIdentities a c m) (k * (2 * F.local_pair_relation) - n) (k * (2 * F.local_pair_relation)) = 0 := by
  obtain ⟨lam, homogeneous_pred, height_bihomogeneous_le⟩ := F.exists_rational_node_multiplier ha hu c n
  have h_le_6593 : lam ≠ 0 := by
    rw [← abs_pos, homogeneous_pred]
    refine mul_pos (mul_pos (pow_pos (by exact_mod_cast (show 0 < a by omega)) _)
      (Finset.prod_pos fun m hm => ?_))
      (Finset.prod_pos fun v _ => zpow_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (hu _ v))) _)
    rw [abs_pos, Int.cast_ne_zero, sub_ne_zero]
    exact fun h => (Finset.mem_filter.mp hm).2 (F.inj h).symm
  refine ⟨lam, homogeneous_pred, h_le_6593, Matrix.ext_iff_mulVec.mpr fun f => ?_, Matrix.ext_iff_mulVec.mpr fun f => ?_⟩
  · have key := height_bihomogeneous_le f (degree_filtration_ideal *ᵥ (rectangular_polynomial_matrix (∏ m ∈ Finset.range n, F.ParameterIdentities a c m) (k * (2 * F.local_pair_relation) - n)
      (k * (2 * F.local_pair_relation)) *ᵥ f)) (by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec])
    funext u
    cases u
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul, ← key.2]
    rfl
  · have key := height_bihomogeneous_le f (degree_filtration_ideal *ᵥ (rectangular_polynomial_matrix (∏ m ∈ Finset.range n, F.ParameterIdentities a c m) (k * (2 * F.local_pair_relation) - n)
      (k * (2 * F.local_pair_relation)) *ᵥ f)) (by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec])
    funext m
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.zero_mulVec, Pi.zero_apply]
    by_cases hm : (m : ℕ) < n
    · rw [← key.1 m hm]
      simp only [Matrix.mulVec, dotProduct, IntegralNodeData.pair_reindex_matrix, Matrix.of_apply, if_pos hm]
    · simp only [Matrix.mulVec, dotProduct, IntegralNodeData.pair_reindex_matrix, Matrix.of_apply, if_neg hm, zero_mul,
        Finset.sum_const_zero]

theorem exists_filtration_matrices {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) {n : ℕ}
    (hn : n ≤ k * (2 * F.local_pair_relation)) :
    ∃ (G : Matrix (Fin (k * (2 * F.local_pair_relation) - n)) (Fin (k * (2 * F.local_pair_relation))) ℚ)
      (H : Matrix (Fin (k * (2 * F.local_pair_relation))) (Fin (k * (2 * F.local_pair_relation))) ℚ),
      G * rectangular_polynomial_matrix (∏ m ∈ Finset.range n, F.ParameterIdentities a c m) (k * (2 * F.local_pair_relation) - n) (k * (2 * F.local_pair_relation)) = 1 ∧
      (1 - rectangular_polynomial_matrix (∏ m ∈ Finset.range n, F.ParameterIdentities a c m) (k * (2 * F.local_pair_relation) - n) (k * (2 * F.local_pair_relation)) * G) *
        (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) = H * F.pair_reindex_matrix a c n := by
  obtain ⟨s, hs⟩ := PolynomialMatrix_2.coefficient_matrix_product_inverse F (a := a) c n (k * (2 * F.local_pair_relation) - n)
    (k * (2 * F.local_pair_relation)) (by omega)
  have hG : cast_int_matrix ℚ s *
      rectangular_polynomial_matrix (∏ m ∈ Finset.range n, F.ParameterIdentities a c m) (k * (2 * F.local_pair_relation) - n) (k * (2 * F.local_pair_relation)) = 1 := by
    rw [← PolynomialMatrix_2.coefficient_matrix_product_eq, ← has_hilbert_growth.rat_cast_matrix_mul, hs, has_hilbert_growth.map_int_cast_one_matrix]
  obtain ⟨H, hH⟩ := PolynomialMatrix_2.exists_matrix_factor_of_ker_le (F.pair_reindex_matrix a c n)
    ((1 - rectangular_polynomial_matrix (∏ m ∈ Finset.range n, F.ParameterIdentities a c m) (k * (2 * F.local_pair_relation) - n) (k * (2 * F.local_pair_relation)) *
      cast_int_matrix ℚ s) * (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a)) fun x hx => by
    obtain ⟨f, hf⟩ := F.initial_rows_kernel_condition ha hu c hn x fun m hm => by
      have := congrFun hx m
      simpa [IntegralNodeData.pair_reindex_matrix, Matrix.mulVec, dotProduct, hm] using this
    rw [← Matrix.mulVec_mulVec, hf, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, hG, Matrix.mul_one, sub_self, Matrix.zero_mulVec]
  exact ⟨cast_int_matrix ℚ s, H, hG, hH⟩

theorem coordinate_inverse_monomial_bound {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) {n : ℕ}
    (hn : n ≤ k * (2 * F.local_pair_relation)) {degree_filtration_ideal : Matrix (Fin (2 * F.local_pair_relation) × Fin k) (Fin (k * (2 * F.local_pair_relation))) ℚ}
    (hQP : degree_filtration_ideal * (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) = 1) :
    (int_102.Sub.exi_108 (F.pair_reindex_matrix a c n) ⊥ : A.M.Sub (Fin (2 * F.local_pair_relation) × Fin k)) ≤
      int_102.Sub.map (degree_filtration_ideal * rectangular_polynomial_matrix (∏ m ∈ Finset.range n, F.ParameterIdentities a c m) (k * (2 * F.local_pair_relation) - n)
        (k * (2 * F.local_pair_relation))) ⊤ := by
  obtain ⟨G, H, -, hH⟩ := exists_filtration_matrices F ha hu c hn
  rw [int_102.Sub.subobject_le_iff]
  intro x hx
  rw [int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.mem_bot_of_empty_variables] at hx
  have h1 : arithmeticAction_1 A.M.W (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) x =
      arithmeticAction_1 A.M.W (rectangular_polynomial_matrix (∏ m ∈ Finset.range n, F.ParameterIdentities a c m) (k * (2 * F.local_pair_relation) - n) (k * (2 * F.local_pair_relation)) * G)
        (arithmeticAction_1 A.M.W (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) x) := by
    have h2 := congrArg (arithmeticAction_1 A.M.W H) hx
    rw [map_zero, ← matrix_mul_action_eq_comp_apply, ← hH, matrix_mul_action_eq_comp_apply, matrix_action_sub, one_matrix_action] at h2
    exact sub_eq_zero.mp h2
  refine int_102.Sub.variable_pow_eq_sum_iff_map.mpr ⟨arithmeticAction_1 A.M.W (G * (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a)) x, int_102.Sub.subfield_condition_top _, ?_⟩
  rw [matrix_mul_action_eq_comp_apply degree_filtration_ideal, matrix_mul_action_eq_comp_apply G, ← matrix_mul_action_eq_comp_apply _ G, ← h1, ← matrix_mul_action_eq_comp_apply degree_filtration_ideal, hQP, one_matrix_action]

theorem coordinate_row_inverse_formula {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : Fin (k * (2 * F.local_pair_relation)))
    {degree_filtration_ideal : Matrix (Fin (2 * F.local_pair_relation) × Fin k) (Fin (k * (2 * F.local_pair_relation))) ℚ}
    (hQP : degree_filtration_ideal * (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) = 1) (hPQ : (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) * degree_filtration_ideal = 1) :
    F.coordinate_pair_subspace a c n = F.S ⊓ int_102.Sub.map (degree_filtration_ideal * rectangular_polynomial_matrix (∏ m ∈ Finset.range n, F.ParameterIdentities a c m)
      (k * (2 * F.local_pair_relation) - n) (k * (2 * F.local_pair_relation))) ⊤ := by
  obtain ⟨lam, -, -, -, hb⟩ := transformed_matrix_entry F ha hu c n hPQ
  unfold IntegralNodeData.coordinate_pair_subspace
  congr 1
  refine le_antisymm (coordinate_inverse_monomial_bound F ha hu c n.2.le hQP) ?_
  rw [int_102.Sub.map_le_iff_le_comap_2, int_102.Sub.matrix_pullback_comp, ← Matrix.mul_assoc, hb, int_102.Sub.matrix_preimage_zero]

theorem coordinate_inverse_monomial_entry {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : Fin (k * (2 * F.local_pair_relation)))
    {degree_filtration_ideal : Matrix (Fin (2 * F.local_pair_relation) × Fin k) (Fin (k * (2 * F.local_pair_relation))) ℚ}
    (hQP : degree_filtration_ideal * (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) = 1) (hPQ : (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) * degree_filtration_ideal = 1) :
    (F.coordinate_pair_subspace a c n).map (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) = (F.E.map_111 (k * (2 * F.local_pair_relation) - n)).map
      (rectangular_polynomial_matrix (∏ m ∈ Finset.range n, F.ParameterIdentities a c m) (k * (2 * F.local_pair_relation) - n) (k * (2 * F.local_pair_relation))) := by
  have hn := n.2
  have e1 : (F.S.map (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) : A.M.Sub (Fin (k * (2 * F.local_pair_relation)))) =
      F.E.map_111 (k * (2 * F.local_pair_relation)) := by
    rw [← int_102.Sub.ring_map_comp_compatible, PolynomialMatrix_2.column_span_eq F ha, PolynomialDeterminant_1.map_coordinate_transform]
  have e2 : (int_102.Sub.map (degree_filtration_ideal * rectangular_polynomial_matrix (∏ m ∈ Finset.range n, F.ParameterIdentities a c m) (k * (2 * F.local_pair_relation) - n)
      (k * (2 * F.local_pair_relation))) ⊤).map (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) = int_102.Sub.map (rectangular_polynomial_matrix (∏ m ∈ Finset.range n,
        F.ParameterIdentities a c m) (k * (2 * F.local_pair_relation) - n) (k * (2 * F.local_pair_relation))) (⊤ : A.M.Sub (Fin (k * (2 * F.local_pair_relation) - n))) := by
    rw [int_102.Sub.ring_map_comp_compatible, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  have spe_100 := PolynomialMatrix_2.map_product_coefficient_matrix F ha hu c n (k * (2 * F.local_pair_relation) - n) (k * (2 * F.local_pair_relation)) (by omega)
  rw [coordinate_row_inverse_formula F ha hu c n hQP hPQ, int_102.Sub.map_eq_comap_of_inverse_2 hPQ hQP, int_102.Sub.comap_inf_1,
    ← int_102.Sub.map_eq_comap_of_inverse_2 hPQ hQP, ← int_102.Sub.map_eq_comap_of_inverse_2 hPQ hQP, e1, e2, ← spe_100, int_102.Sub.map_inf_preimage_eq,
    inf_comm]

theorem coordinate_pair_subspace_succ (a : ℕ) (c : Fin k) (n : Fin (k * (2 * F.local_pair_relation))) :
    F.coordinate_pair_subspace a c ((n : ℕ) + 1) = F.coordinate_pair_subspace a c n ⊓ int_102.Sub.exi_108 (F.local_pair_row a c n) ⊥ := by
  have key : ∀ (j : ℕ) (x : Fin (2 * F.local_pair_relation) × Fin k → A.M.W), arithmeticAction_1 A.M.W (F.pair_reindex_matrix a c j) x = 0 ↔
      ∀ m : Fin (k * (2 * F.local_pair_relation)), (m : ℕ) < j → arithmeticAction_1 A.M.W (F.residue_basis_lifts_of_injective_matrix a c) x m = 0 := by
    intro j x
    rw [funext_iff]
    refine forall_congr' fun m => ?_
    by_cases hm : (m : ℕ) < j
    · simp only [binary_map_apply_eq_sum, IntegralNodeData.pair_reindex_matrix, Matrix.of_apply, if_pos hm, Pi.zero_apply]
      exact ⟨fun h _ => h, fun h => h hm⟩
    · simp only [binary_map_apply_eq_sum, IntegralNodeData.pair_reindex_matrix, Matrix.of_apply, if_neg hm, zero_smul,
        Finset.sum_const_zero, Pi.zero_apply]
      exact ⟨fun _ h => absurd h hm, fun _ => trivial⟩
  have h_loc_5021 : ∀ x : Fin (2 * F.local_pair_relation) × Fin k → A.M.W,
      arithmeticAction_1 A.M.W (F.local_pair_row a c n) x = 0 ↔ arithmeticAction_1 A.M.W (F.residue_basis_lifts_of_injective_matrix a c) x n = 0 := by
    intro x
    simp only [funext_iff, Unique.forall_iff, Pi.zero_apply, binary_map_apply_eq_sum, IntegralNodeData.local_pair_row, Matrix.of_apply]
  unfold IntegralNodeData.coordinate_pair_subspace
  rw [inf_assoc]
  congr 1
  ext x
  simp only [int_102.Sub.mem_inf_iff_1, int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.mem_bot_of_empty_variables, key, h_loc_5021]
  constructor
  · intro h
    exact ⟨fun m hm => h m (by omega), h n (by omega)⟩
  · rintro ⟨h1, h2⟩ m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | hm
    · exact h1 m hm
    · rw [show m = n from Fin.ext hm]
      exact h2

theorem node_specialization_criterion {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (w : Fin k) :
    F.E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin (F.field_range_le_of_ratios_generate a w)) := by
  have h := PolynomialMatrix_2.polynomial_criterion_scaled_node F ha hu w (s := 1) one_ne_zero
  simpa [eventually_bounded_family_relation_of_mem_adjoin, IntegralNodeData.field_range_le_of_ratios_generate] using h

theorem binary_monomial_row_image {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.local_pair_relation))) :
    ((F.coordinate_pair_subspace a c n).map (F.local_pair_row a c n) : A.M.Sub Unit) =
      (F.E.map_111 (k * (2 * F.local_pair_relation) - n)).map (binary_monomial_row (eventually_bounded_family_relation_of_mem_adjoin (F.field_range_le_of_ratios_generate a (F.analytic_independence_of_injective_derivative c n))) (k * (2 * F.local_pair_relation) - n)) := by
  obtain ⟨degree_filtration_ideal, hQP, hPQ⟩ := PolynomialMatrix_2.coordinate_tuple_matrix_right_inverse F ha
  obtain ⟨lam, -, h_le_6593, height_bihomogeneous_le, -⟩ := transformed_matrix_entry F ha hu c n hPQ
  calc ((F.coordinate_pair_subspace a c n).map (F.local_pair_row a c n) : A.M.Sub Unit)
      = (F.E.map_111 (k * (2 * F.local_pair_relation) - n)).map (binary_monomial_row (F.polynomial_node_pair a (F.analytic_independence_of_injective_derivative c n)) (k * (2 * F.local_pair_relation) - n)) := by
        rw [show F.local_pair_row a c n = F.local_pair_row a c n * degree_filtration_ideal * (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) by
            rw [Matrix.mul_assoc, hQP, Matrix.mul_one], ← int_102.Sub.ring_map_comp_compatible,
          coordinate_inverse_monomial_entry F ha hu c n hQP hPQ, int_102.Sub.ring_map_comp_compatible, height_bihomogeneous_le,
          int_102.Sub.map_unit_smul (IsUnit.mk0 lam h_le_6593)]
    _ = _ := rfl

theorem map_coordinate_pair_row {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) (n : Fin (k * (2 * F.local_pair_relation))) :
    ((F.coordinate_pair_subspace a c n).map (F.local_pair_row a c n) : A.M.Sub Unit) =
        (F.E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (F.field_range_le_of_ratios_generate a (F.analytic_independence_of_injective_derivative c n)))).step ((F.E.arithmetic_compatibility_of_three_comparisons : ℝ) - (((k * (2 * F.local_pair_relation)) - n - 1 : ℕ) : ℝ)) ∧
      Fin_101.eta_100 ((F.coordinate_pair_subspace a c n).map (F.local_pair_row a c n) : A.M.Sub Unit) = F.E.lie_representation_of_adjoint_generation ((k * (2 * F.local_pair_relation)) - n) := by
  have hp := node_specialization_criterion F ha hu (F.analytic_independence_of_injective_derivative c n)
  have hidx : F.E.exists_common_coordinate_indexing ((F.E.arithmetic_compatibility_of_three_comparisons : ℝ) - (((k * (2 * F.local_pair_relation)) - n - 1 : ℕ) : ℝ)) = k * (2 * F.local_pair_relation) - n := by
    have hn := n.2
    unfold weighted_atlas_transform.Data_1.exists_common_coordinate_indexing
    rw [show ((F.E.arithmetic_compatibility_of_three_comparisons : ℝ) - (((k * (2 * F.local_pair_relation)) - n - 1 : ℕ) : ℝ)) =
        (((F.E.arithmetic_compatibility_of_three_comparisons : ℤ) - ((k * (2 * F.local_pair_relation) - n - 1 : ℕ) : ℤ) : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  refine ⟨?_, ?_⟩
  · rw [binary_monomial_row_image F ha hu c n, F.E.step_eq_map_binary_monomial hp, hidx]
  · rw [binary_monomial_row_image F ha hu c n, F.E.rank_map_eval_eq hp]

theorem tor_coordinate_change (d : SubspaceDegree A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    {degree_filtration_ideal : Matrix (Fin (2 * F.local_pair_relation) × Fin k) (Fin (k * (2 * F.local_pair_relation))) ℚ}
    (hQP : degree_filtration_ideal * (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) = 1) (hPQ : (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) * degree_filtration_ideal = 1)
    (n : Fin (k * (2 * F.local_pair_relation))) :
    tor d (F.coordinate_pair_subspace a c n) (F.local_pair_row a c n) =
      tor d (F.coordinate_pair_subspace a c n) (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) - tor d (F.coordinate_pair_subspace a c ((n : ℕ) + 1)) (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) +
        (F.E.lie_representation_of_adjoint_generation ((k * (2 * F.local_pair_relation)) - n) * Real.log (F.polynomial_coordinate_weight a c n) +
          A.local_component_lifting (binary_monomial_row (F.field_range_le_of_ratios_generate a (F.analytic_independence_of_injective_derivative c n)) ((k * (2 * F.local_pair_relation)) - n)) (F.E.map_111 ((k * (2 * F.local_pair_relation)) - n))) := by
  have hn := n.2
  obtain ⟨lam, homogeneous_pred, h_le_6593, height_bihomogeneous_le, -⟩ := transformed_matrix_entry F ha hu c n hPQ
  have hp : F.E.uniform_polynomial_criterion (F.polynomial_node_pair a (F.analytic_independence_of_injective_derivative c n)) := node_specialization_criterion F ha hu (F.analytic_independence_of_injective_derivative c n)
  have hW : A.GeneratedSublattice (F.coordinate_pair_subspace a c n) := generated_sublattice_inf (PolynomialMatrix_2.generated_sublattice_of_family F) (generated_sublattice_comap _ generated_sublattice_bot_1)
  have hG : A.GeneratedSublattice (F.E.map_111 (k * (2 * F.local_pair_relation) - n)) := generated_sublattice_of_weight_parity F.E.toData_1 F.E.fin _
  have t1 := torsion_composition d hW (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) (F.local_pair_row a c n * degree_filtration_ideal)
  rw [show F.local_pair_row a c n * degree_filtration_ideal * (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) = F.local_pair_row a c n by
      rw [Matrix.mul_assoc, hQP, Matrix.mul_one], ← coordinate_pair_subspace_succ F a c n,
    coordinate_inverse_monomial_entry F ha hu c n hQP hPQ] at t1
  have t2 := torsion_composition d hG (rectangular_polynomial_matrix (∏ m ∈ Finset.range n, F.ParameterIdentities a c m) (k * (2 * F.local_pair_relation) - n)
    (k * (2 * F.local_pair_relation))) (F.local_pair_row a c n * degree_filtration_ideal)
  have map_zeta_ratio_inv_action := PolynomialMatrix_2.coefficient_matrix_product_vanishes F d (a := a) c n (k * (2 * F.local_pair_relation) - n) (k * (2 * F.local_pair_relation)) (by omega) hG
  have determinant_product_equations_of_fintype := PolynomialMatrix_2.coefficient_matrix_product_vanishes F d (a := a) c n (k * (2 * F.local_pair_relation) - n) (k * (2 * F.local_pair_relation)) (by omega)
    (generated_sublattice_inf hG (generated_sublattice_comap (F.local_pair_row a c n * degree_filtration_ideal * rectangular_polynomial_matrix (∏ m ∈ Finset.range n, F.ParameterIdentities a c m)
      (k * (2 * F.local_pair_relation) - n) (k * (2 * F.local_pair_relation))) generated_sublattice_bot_1))
  have e1 : tor d (F.E.map_111 (k * (2 * F.local_pair_relation) - n)) (F.local_pair_row a c n * degree_filtration_ideal *
      rectangular_polynomial_matrix (∏ m ∈ Finset.range n, F.ParameterIdentities a c m) (k * (2 * F.local_pair_relation) - n) (k * (2 * F.local_pair_relation))) =
        tor d (F.E.map_111 (k * (2 * F.local_pair_relation) - n)) (binary_monomial_row (F.polynomial_node_pair a (F.analytic_independence_of_injective_derivative c n)) (k * (2 * F.local_pair_relation) - n)) +
          F.E.lie_representation_of_adjoint_generation (k * (2 * F.local_pair_relation) - n) * Real.log |(lam : ℝ)| := by
    rw [height_bihomogeneous_le, PolynomialMatrix_2.tor_smul d hG _ h_le_6593, F.E.rank_map_eval_eq hp]
  have e2 : tor d (F.E.map_111 (k * (2 * F.local_pair_relation) - n)) (binary_monomial_row (F.polynomial_node_pair a (F.analytic_independence_of_injective_derivative c n)) (k * (2 * F.local_pair_relation) - n)) =
      A.local_component_lifting (binary_monomial_row (F.field_range_le_of_ratios_generate a (F.analytic_independence_of_injective_derivative c n)) (k * (2 * F.local_pair_relation) - n)) (F.E.map_111 (k * (2 * F.local_pair_relation) - n)) := by
    have h := tor_cast_int_matrix d hG (binary_monomial_row (F.field_range_le_of_ratios_generate a (F.analytic_independence_of_injective_derivative c n)) (k * (2 * F.local_pair_relation) - n))
    rwa [PrimeMatrixConstructions.cast_binary_monomial_row] at h
  have spe_100 : |(lam : ℝ)| = F.polynomial_coordinate_weight a c n := by
    rw [← Rat.cast_abs, homogeneous_pred, IntegralNodeData.polynomial_coordinate_weight]
    push_cast
    ring
  rw [spe_100] at e1
  linarith

theorem tor_ideal_tuple (d : SubspaceDegree A) {a : ℕ} (ha : 1 ≤ a) :
    tor d F.S (F.ideal_tuple_condition a) = -(Real.log a * ∑ v, ∑ j : Fin (2 * F.local_pair_relation),
      ((2 * F.local_pair_relation - j : ℕ) : ℝ) * Fin_101.eta_100 ((F.E.z v).step ((F.local_pair_relation : ℝ) - j))) := by
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have exists_det_difference_representation : F.S ⊓ int_102.Sub.exi_108 (F.ideal_tuple_condition a) ⊥ = ⊥ := by
    refine le_antisymm (le_trans inf_le_right ?_) bot_le
    calc int_102.Sub.exi_108 (F.ideal_tuple_condition a) ⊥ ≤ int_102.Sub.exi_108 (F.ideal_tuple_condition a) (int_102.Sub.exi_108 (PolynomialMatrix_2.rational_block_matrix F a) ⊥) :=
          int_102.Sub.monotone_setoid_comap _ bot_le
      _ = ⊥ := by rw [int_102.Sub.matrix_pullback_comp, PolynomialMatrix_2.tuple_matrix_left_inverse F ha, int_102.Sub.comap_valuation_eq_one_iff_3]
  have h_loc_11788 : F.ideal_tuple_condition a = blockDiagonal fun _ : Fin k =>
      diagonal fun j : Fin (2 * F.local_pair_relation) => (a : ℚ) ^ (-((2 * F.local_pair_relation - j : ℕ) : ℤ)) := by
    ext ⟨j, v⟩ ⟨j', v'⟩
    simp only [IntegralNodeData.ideal_tuple_condition, diagonal_apply, blockDiagonal_apply, Prod.mk.injEq]
    by_cases wed_100 : v = v' <;> by_cases hj : j = j' <;> simp [wed_100, hj]
  have wed_100 : ∀ v, d.rational_matrix_weight_1 (exists_common_integral_basis (F.E.z v) F.local_pair_relation)
      (diagonal fun j : Fin (2 * F.local_pair_relation) => (a : ℚ) ^ (-((2 * F.local_pair_relation - j : ℕ) : ℤ))) =
      -(Real.log a * ∑ j : Fin (2 * F.local_pair_relation),
        ((2 * F.local_pair_relation - j : ℕ) : ℝ) * Fin_101.eta_100 ((F.E.z v).step ((F.local_pair_relation : ℝ) - j))) := by
    intro v
    unfold exists_common_integral_basis
    rw [LogMatrixNonvanishing.diagonal_matrix_weight d (fun i => (F.E.fin v).2 _) _ (fun j => zpow_ne_zero _ ha0),
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h_lt_942 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    push_cast
    rw [abs_of_pos (zpow_pos h_lt_942 _), Real.log_zpow]
    push_cast
    ring
  have hvol : d.rational_matrix_weight_1 F.S (F.ideal_tuple_condition a) = -(Real.log a * ∑ v, ∑ j : Fin (2 * F.local_pair_relation),
      ((2 * F.local_pair_relation - j : ℕ) : ℝ) * Fin_101.eta_100 ((F.E.z v).step ((F.local_pair_relation : ℝ) - j))) := by
    rw [h_loc_11788]
    unfold IntegralNodeData.S
    rw [IntegralMatrices.rational_matrix_weight_block_diagonal d (fun v => by unfold exists_common_integral_basis; exact generated_sublattice_product fun i => (F.E.fin v).2 _),
      Finset.sum_congr rfl fun v _ => wed_100 v, Finset.sum_neg_distrib, Finset.mul_sum]
  unfold tor
  rw [exists_det_difference_representation, PolynomialMatrix_2.column_span_eq F ha, d.degree_bound_of_coordinates_mem, hvol]
  ring

theorem sum_tor_coordinate_rows (d : SubspaceDegree A) {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) :
    ∑ n : Fin (k * (2 * F.local_pair_relation)), tor d (F.coordinate_pair_subspace a c n) (F.local_pair_row a c n) =
      A.local_component_lifting F.lie_coordinate_transform F.S - Real.log a * ∑ v, ∑ j : Fin (2 * F.local_pair_relation),
          ((2 * F.local_pair_relation - j : ℕ) : ℝ) * Fin_101.eta_100 ((F.E.z v).step ((F.local_pair_relation : ℝ) - j)) +
        ∑ n : Fin (k * (2 * F.local_pair_relation)), (F.E.lie_representation_of_adjoint_generation ((k * (2 * F.local_pair_relation)) - n) * Real.log (F.polynomial_coordinate_weight a c n) +
          A.local_component_lifting (binary_monomial_row (F.field_range_le_of_ratios_generate a (F.analytic_independence_of_injective_derivative c n)) ((k * (2 * F.local_pair_relation)) - n)) (F.E.map_111 ((k * (2 * F.local_pair_relation)) - n))) := by
  obtain ⟨degree_filtration_ideal, hQP, hPQ⟩ := PolynomialMatrix_2.coordinate_tuple_matrix_right_inverse F ha
  have h_loc_10887 := PolynomialMatrix_2.generated_sublattice_of_family F
  have h_mem_1115 : ∑ n : Fin (k * (2 * F.local_pair_relation)), (tor d (F.coordinate_pair_subspace a c n) (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) -
      tor d (F.coordinate_pair_subspace a c ((n : ℕ) + 1)) (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a)) =
      tor d (F.coordinate_pair_subspace a c 0) (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) -
        tor d (F.coordinate_pair_subspace a c (k * (2 * F.local_pair_relation))) (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) :=
    (Fin.sum_univ_eq_sum_range (fun j => tor d (F.coordinate_pair_subspace a c j) (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) -
      tor d (F.coordinate_pair_subspace a c (j + 1)) (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a)) _).trans (Finset.sum_range_sub' _ _)
  have hS0 : F.coordinate_pair_subspace a c 0 = F.S := by
    unfold IntegralNodeData.coordinate_pair_subspace
    rw [show F.pair_reindex_matrix a c 0 = 0 by ext m transform_germ_unique; simp [IntegralNodeData.pair_reindex_matrix], int_102.Sub.matrix_preimage_zero,
      inf_top_eq]
  have h_loc_15685 : F.coordinate_pair_subspace a c (k * (2 * F.local_pair_relation)) = ⊥ := by
    refine le_antisymm ?_ bot_le
    haveI : IsEmpty (Fin (k * (2 * F.local_pair_relation) - k * (2 * F.local_pair_relation))) := by rw [Nat.sub_self]; infer_instance
    calc F.coordinate_pair_subspace a c (k * (2 * F.local_pair_relation)) ≤ int_102.Sub.exi_108 (F.pair_reindex_matrix a c (k * (2 * F.local_pair_relation))) ⊥ := inf_le_right
      _ ≤ int_102.Sub.map (degree_filtration_ideal * rectangular_polynomial_matrix (∏ m ∈ Finset.range (k * (2 * F.local_pair_relation)), F.ParameterIdentities a c m)
            (k * (2 * F.local_pair_relation) - k * (2 * F.local_pair_relation)) (k * (2 * F.local_pair_relation))) ⊤ :=
          coordinate_inverse_monomial_bound F ha hu c le_rfl hQP
      _ = ⊥ := by
          rw [int_102.Sub.sub_eq_of_is_empty (⊤ : A.M.Sub (Fin (k * (2 * F.local_pair_relation) - k * (2 * F.local_pair_relation)))) ⊥,
            int_102.Sub.map_bot_1]
  have adj_101 : tor d F.S (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) = A.local_component_lifting F.lie_coordinate_transform F.S + tor d F.S (F.ideal_tuple_condition a) := by
    have t0 := torsion_composition d h_loc_10887 (F.ideal_tuple_condition a) (cast_int_matrix ℚ F.lie_coordinate_transform)
    have exists_det_difference_representation : F.S ⊓ int_102.Sub.exi_108 (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) ⊥ = ⊥ := by
      refine le_antisymm (le_trans inf_le_right ?_) bot_le
      calc int_102.Sub.exi_108 (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) ⊥ ≤
            int_102.Sub.exi_108 (cast_int_matrix ℚ F.lie_coordinate_transform * F.ideal_tuple_condition a) (int_102.Sub.exi_108 degree_filtration_ideal ⊥) := int_102.Sub.monotone_setoid_comap _ bot_le
        _ = ⊥ := by rw [int_102.Sub.matrix_pullback_comp, hQP, int_102.Sub.comap_valuation_eq_one_iff_3]
    rw [exists_det_difference_representation, PolynomialMatrix_2.tor_bot, PolynomialMatrix_2.column_span_eq F ha, tor_cast_int_matrix d h_loc_10887] at t0
    linarith
  rw [Finset.sum_congr rfl fun n _ => tor_coordinate_change F d ha hu c hQP hPQ n, Finset.sum_add_distrib,
    h_mem_1115, hS0, h_loc_15685, PolynomialMatrix_2.tor_bot, adj_101, tor_ideal_tuple F d ha]
  ring

end IntegralNodeData

end ExtendedRiemannHypothesis_1.AdicLiftingConditions
