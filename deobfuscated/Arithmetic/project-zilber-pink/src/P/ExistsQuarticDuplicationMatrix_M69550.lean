import P.ExistsIntermediateFieldWithIndepGenera_M47350
import P.BlockDiagonalAdjoint_M24996
import P.EvalProductCoeffRelation_M08029
import P.EvalWeightedHomogeneousScale_M59189

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.T
open Matrix Complex SiegelGeometry
open SiegelGeometry.number_field_prime_condition_16 hiding com_124 bifiltration_and_deriv_compatibility_of_over prime_dvd_of_deriv_eq_zero_of_residue_eq_zero
open W (BoundedAlgebraicInteger bounded_complex_family)
open W.IntegralLinearIndependence ClosedProjectiveEmbedding
open Polynomial (aeval)
variable {g G r : ℕ} {τ τ' : WittCoordinateLift g} (ε : Fin G ≃ Fin g × Fin r)

theorem complex_transform_of_lift (hτ : τ ∈ exi_130 g) (y : power_series_order_ideal G → ℂ) : period_point_functional (det_linear_evaluations_eq_det_mul_det ε ℂ τ) y = ∏ k, period_point_functional τ (is_algebraic_of_mem_adjoin_1 (eval_product_coeff_relation ε) y k) := by
  let e : (Fin G → ℤ) ≃ (Fin r → Fin g → ℤ) := ⟨is_algebraic_of_mem_adjoin_1 ε, fun n i => n (ε i).2 (ε i).1, fun n => by ext; simp [is_algebraic_of_mem_adjoin_1],
    fun n => by ext; simp [is_algebraic_of_mem_adjoin_1]⟩
  simp only [period_point_functional]
  rw [← (summable_and_tsum_fin_product _ fun k => summable_norm_theta_term hτ (is_algebraic_of_mem_adjoin_1 (eval_product_coeff_relation ε) y k)).2, ← e.tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [term, ← ex_sum_le_sum, dot_product_eq_sum_block_products ε, block_projection_mul_vec_2, Finset.sum_add_distrib, Finset.sum_div]
  rfl
theorem lifted_relation_estimate (hτ : τ ∈ exi_130 g) (M : ℕ) (c : FiniteRelationWitnesses G M) : number_field_evaluation_estimate M (det_linear_evaluations_eq_det_mul_det ε ℂ τ) c = ∏ k, number_field_evaluation_estimate M τ (is_algebraic_of_mem_adjoin_1 (eval_product_coeff_relation ε) c k) := by
  simp only [number_field_evaluation_estimate, theta_translate_eq_exp_mul, complex_transform_of_lift ε hτ]
  rfl
theorem coordinate_map_eq_block_diagonal {ι κ μ R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] [CommRing R]
    (e : μ ≃ ι × κ) (A : Matrix ι ι R) : det_linear_evaluations_eq_det_mul_det e R A = block_diagonal_adjoint e R (diagonal fun _ => A) := by
  ext i j
  rw [block_matrix_apply, block_diagonal_adjoint_apply_1, diagonal_apply]
  split_ifs <;> rfl
theorem det_coordinate_map_eq_pow (A : WittCoordinateLift g) : (det_linear_evaluations_eq_det_mul_det ε ℂ A).det = A.det ^ r := by
  rw [det_transform_identity, det_submatrix_equiv_self, det_kronecker]
  simp

def weighted_derivative_sequence (τ : WittCoordinateLift g) : upper_half_plane_relation g ℂ := fromBlocks 0 τ 0 1
theorem weighted_intertwining_of_period {X : upper_half_plane_relation g ℂ} {W : WittCoordinateLift g} (h : X * stacked_period_matrix τ = stacked_period_matrix τ' * W) : X * weighted_derivative_sequence τ = weighted_derivative_sequence τ' * fromBlocks 0 0 0 W := by
  rw [weighted_derivative_sequence, ← fromCols_fromRows_eq_fromBlocks, mul_fromCols, ← stacked_period_matrix, h, stacked_period_matrix, fromRows_mul, fromRows_zero, Matrix.mul_zero,
    ← fromRows_zero, fromCols_fromRows_eq_fromBlocks, weighted_derivative_sequence, fromBlocks_multiply]
  simp
theorem period_intertwining_of_weighted {X Y : upper_half_plane_relation g ℂ} (h : X * weighted_derivative_sequence τ = weighted_derivative_sequence τ' * Y) : X * stacked_period_matrix τ = stacked_period_matrix τ' * Y.toBlocks₂₂ := by
  rw [weighted_derivative_sequence, ← fromCols_fromRows_eq_fromBlocks, mul_fromCols, ← stacked_period_matrix, ← fromBlocks_toBlocks Y, weighted_derivative_sequence, fromBlocks_multiply,
    ← fromCols_fromRows_eq_fromBlocks, fromCols_ext_iff] at h
  rw [h.2, stacked_period_matrix, fromRows_mul]
  simp
theorem weighted_sequence_coordinate_map (τ : WittCoordinateLift g) : det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation ε) ℂ (weighted_derivative_sequence τ) = weighted_derivative_sequence (det_linear_evaluations_eq_det_mul_det ε ℂ τ) := by rw [weighted_derivative_sequence, block_matrix_reindex_1, map_zero, map_one, weighted_derivative_sequence]
theorem period_intertwining_equivariant {X : upper_half_plane_relation g ℂ} {W : WittCoordinateLift g} (h : X * stacked_period_matrix τ = stacked_period_matrix τ' * W) :
    det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation ε) ℂ X * stacked_period_matrix (det_linear_evaluations_eq_det_mul_det ε ℂ τ) = stacked_period_matrix (det_linear_evaluations_eq_det_mul_det ε ℂ τ') * det_linear_evaluations_eq_det_mul_det ε ℂ W := by
  have := congrArg (det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation ε) ℂ) (weighted_intertwining_of_period h)
  rw [map_mul, map_mul, weighted_sequence_coordinate_map, weighted_sequence_coordinate_map, block_matrix_reindex_1] at this
  exact period_intertwining_of_weighted this
theorem stacked_period_mul_injective {W W' : WittCoordinateLift g} (h : stacked_period_matrix τ * W = stacked_period_matrix τ * W') : W = W' := by
  simpa [stacked_period_matrix, fromRows_mul] using congrArg toRows₂ h
theorem upper_half_plane_action_of_period_eq {α : upper_half_plane_relation g ℚ} {Δ : WittCoordinateLift g} (h : com_124 α * stacked_period_matrix τ = stacked_period_matrix τ' * Δ) (h0 : Δ.det ≠ 0) :
    upper_half_plane_action α τ = τ' ∧ (com_124 α).toBlocks₂₁ * τ + (com_124 α).toBlocks₂₂ = Δ := by
  rw [← fromBlocks_toBlocks (com_124 α), stacked_period_matrix, stacked_period_matrix, fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff, Matrix.mul_one,
    Matrix.mul_one, Matrix.one_mul] at h
  refine ⟨?_, h.2⟩
  change ((com_124 α).toBlocks₁₁ * τ + (com_124 α).toBlocks₁₂) * ((com_124 α).toBlocks₂₁ * τ + (com_124 α).toBlocks₂₂)⁻¹ = _
  rw [h.1, h.2, mul_nonsing_inv_cancel_right _ _ h0.isUnit]
theorem exists_period_matrix_intertwiner (h : τ.IsSymm) (h' : τ'.IsSymm) {X : upper_half_plane_relation g ℂ} {Λ : WittCoordinateLift g} (e : derivation_to_triples τ' * X = Λ * derivation_to_triples τ) :
    -(J (Fin g) ℂ * Xᵀ * J (Fin g) ℂ) * stacked_period_matrix τ' = stacked_period_matrix τ * Λᵀ ∧ ∃ W : WittCoordinateLift g, X * stacked_period_matrix τ = stacked_period_matrix τ' * W := by
  have k : ∀ σ : WittCoordinateLift g, σ.IsSymm → J (Fin g) ℂ * (derivation_to_triples σ)ᵀ = stacked_period_matrix σ := fun σ h => by
    rw [derivation_to_triples, transpose_fromCols, J, fromBlocks_mul_fromRows, stacked_period_matrix, transpose_neg, h.eq]
    simp
  refine ⟨?_, (X * stacked_period_matrix τ).toRows₂, ?_⟩
  · rw [← k _ h', ← Matrix.mul_assoc, neg_mul, mul_assoc, J_squared, mul_neg, neg_neg, mul_one, Matrix.mul_assoc,
      ← transpose_mul, e, transpose_mul, ← Matrix.mul_assoc, k _ h]
  · have : derivation_to_triples τ' * (X * stacked_period_matrix τ) = 0 := by
      rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, derivation_to_triples, stacked_period_matrix, fromCols_mul_fromRows]
      simp
    generalize X * stacked_period_matrix τ = Y at this ⊢
    rw [← fromRows_toRows Y, derivation_to_triples, fromCols_mul_fromRows, Matrix.one_mul, neg_mul, add_neg_eq_zero] at this
    refine Eq.trans ?_ (fromRows_mul _ _ _).symm
    rw [Matrix.one_mul, ← this, fromRows_toRows]

theorem exists_quartic_duplication_matrix (F F' : upper_half_plane_relation g ℤ) (hF : F' = -(J (Fin g) ℤ * Fᵀ * J (Fin g) ℤ)) (d0 : F'.det ≠ 0) {Λ W : WittCoordinateLift g}
    (h1 : number_field_prime_condition_16.com_124 F' * stacked_period_matrix τ' = stacked_period_matrix τ * Λ) (h2 : number_field_prime_condition_16.com_124 F * stacked_period_matrix τ = stacked_period_matrix τ' * W) (h3 : (Λ * W).det ≠ 0)
    (T : transform_compatible r (Polynomial ℤ)) {q : ℕ} (hq : 0 < q) (t1 : Tᵀ = T) (t2 : (T * T).map (aeval (F' * F)) = diagonal fun _ => q ^ 2 • (F' * F)) :
    ∃ α ∈ symplecticGroup (Fin G) ℚ, (∀ i j, (α i j).den ∣ q * F'.det.natAbs) ∧ upper_half_plane_action α (det_linear_evaluations_eq_det_mul_det ε ℂ τ) = det_linear_evaluations_eq_det_mul_det ε ℂ τ' ∧
      (Λ.det ^ r * ((com_124 α).toBlocks₂₁ * det_linear_evaluations_eq_det_mul_det ε ℂ τ + (com_124 α).toBlocks₂₂).det) ^ 2 = (Λ * W).det ^ r := by
  have evr_100 : number_field_prime_condition_16.com_124 (F' * F) * stacked_period_matrix τ = stacked_period_matrix τ * (Λ * W) := by
    rw [map_mul, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
  have f1 : F * J (Fin g) ℤ = J (Fin g) ℤ * F'ᵀ := by
    simp only [hF, transpose_neg, transpose_mul, J_transpose, transpose_transpose, mul_neg, neg_mul, neg_neg, ← mul_assoc,
      J_squared, one_mul]
  have blm_100 : F' * F * J (Fin g) ℤ = J (Fin g) ℤ * (F' * F)ᵀ := by
    rw [transpose_mul, mul_assoc, f1, ← mul_assoc, ← mul_assoc, hF, neg_mul, mul_assoc _ (J _ _), J_squared, mul_neg, neg_neg,
      mul_one]
  obtain ⟨U, hU⟩ : ∃ U, U = block_diagonal_adjoint (eval_product_coeff_relation ε) ℤ (T.map (aeval (F' * F))) := ⟨_, rfl⟩
  have u1 : U * U = (q : ℤ) ^ 2 • det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation ε) ℤ (F' * F) := by
    rw [hU, ← map_mul, ← Matrix.map_mul, t2, ← coordinate_map_eq_block_diagonal, ← map_smul, ← Nat.cast_pow, natCast_zsmul]
  have mem_subfield_of_algebraic_sequence : J (Fin G) ℤ * Uᵀ = U * J (Fin G) ℤ := by
    have : Uᵀ = block_diagonal_adjoint (eval_product_coeff_relation ε) ℤ (T.map (aeval (F' * F)ᵀ)) := by
      ext i j
      rw [hU, transpose_apply, block_diagonal_adjoint_apply_1, block_diagonal_adjoint_apply_1, map_apply, map_apply, ← transpose_aeval, transpose_apply, ← transpose_apply T, t1]
    rw [this, hU, ← reindex_symplectic_form ε, coordinate_map_eq_block_diagonal, ← map_mul, ← map_mul]
    congr 1
    ext1 k l
    rw [diagonal_mul, mul_diagonal, map_apply, map_apply, map_aeval_eq_aeval_map_of_compatible blm_100]
  obtain ⟨Y, triple_sub_one_mul_eq_zero⟩ : ∃ Y : WittCoordinateLift G, number_field_prime_condition_16.com_124 U * stacked_period_matrix (det_linear_evaluations_eq_det_mul_det ε ℂ τ) = stacked_period_matrix (det_linear_evaluations_eq_det_mul_det ε ℂ τ) * Y := by
    refine ⟨_, period_intertwining_of_weighted (Y := block_diagonal_adjoint (eval_product_coeff_relation ε) ℂ (T.map (aeval (fromBlocks 0 0 0 (Λ * W))))) ?_⟩
    have : number_field_prime_condition_16.com_124 U = block_diagonal_adjoint (eval_product_coeff_relation ε) ℂ (T.map (aeval (number_field_prime_condition_16.com_124 (F' * F)))) := by
      ext i j
      rw [hU, number_field_prime_condition_16.complexify_quadratic_matrix_apply, block_diagonal_adjoint_apply_1, block_diagonal_adjoint_apply_1, map_apply, map_apply, ← number_field_prime_condition_16.complexify_quadratic_matrix_apply, aeval_map_equiv]
    rw [this, ← weighted_sequence_coordinate_map, coordinate_map_eq_block_diagonal, ← map_mul, ← map_mul]
    congr 1
    ext1 k l
    rw [diagonal_mul, mul_diagonal, map_apply, map_apply, map_aeval_eq_aeval_map_of_compatible (weighted_intertwining_of_period evr_100)]
  have u4 : Y * Y = (q : ℂ) ^ 2 • det_linear_evaluations_eq_det_mul_det ε ℂ (Λ * W) := stacked_period_mul_injective (τ := det_linear_evaluations_eq_det_mul_det ε ℂ τ) (by
    rw [← Matrix.mul_assoc, ← triple_sub_one_mul_eq_zero, Matrix.mul_assoc, ← triple_sub_one_mul_eq_zero, ← Matrix.mul_assoc, ← map_mul, u1, number_field_prime_condition_16.complexify_matrix_rat_smul_1, complexify_block_matrix_1, Matrix.smul_mul,
      period_intertwining_equivariant ε evr_100, Matrix.mul_smul]
    norm_cast)
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have d1 : (F'.det : ℂ) ≠ 0 := by exact_mod_cast d0
  have analytic_at_of_local_condition : (det_linear_evaluations_eq_det_mul_det ε ℂ Λ).det ≠ 0 := by rw [det_coordinate_map_eq_pow]; exact pow_ne_zero _ (left_ne_zero_of_mul (det_mul Λ W ▸ h3))
  have e1 : (Λ.det ^ r * ((q : ℂ)⁻¹ • ((det_linear_evaluations_eq_det_mul_det ε ℂ Λ)⁻¹ * Y)).det) ^ 2 = (Λ * W).det ^ r := by
    rw [← det_coordinate_map_eq_pow ε, ← det_mul, mul_smul_comm, mul_nonsing_inv_cancel_left _ _ analytic_at_of_local_condition.isUnit, sq, ← det_mul, smul_mul_smul_comm, u4,
      smul_smul, ← det_coordinate_map_eq_pow ε]
    congr 1
    convert one_smul ℂ _
    field_simp
  obtain ⟨a1, a2⟩ := upper_half_plane_action_of_period_eq (α := ((q * F'.det : ℤ) : ℚ)⁻¹ • exists_derivation_over_algebraic_extension (det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation ε) ℤ F'.adjugate * U)) (τ := det_linear_evaluations_eq_det_mul_det ε ℂ τ)
    (τ' := det_linear_evaluations_eq_det_mul_det ε ℂ τ') (Δ := (q : ℂ)⁻¹ • ((det_linear_evaluations_eq_det_mul_det ε ℂ Λ)⁻¹ * Y)) (by
      rw [complexify_matrix_rat_smul_1, complexify_matrix_eq, map_mul, Matrix.smul_mul, Matrix.mul_assoc, triple_sub_one_mul_eq_zero, ← mul_nonsing_inv_cancel_left _ Y analytic_at_of_local_condition.isUnit,
        ← Matrix.mul_assoc (stacked_period_matrix _), ← period_intertwining_equivariant ε h1, ← complexify_block_matrix_1, ← Matrix.mul_assoc, ← Matrix.mul_assoc (number_field_prime_condition_16.com_124 _), ← map_mul, ← map_mul,
        adjugate_mul, map_smul, map_one, number_field_prime_condition_16.complexify_matrix_rat_smul_1, map_one, nonsing_inv_mul_cancel_left _ _ analytic_at_of_local_condition.isUnit, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul]
      congr 1
      generalize F'.det = d at d1
      push_cast
      field_simp) (fun h0 => pow_ne_zero r h3 (by rw [← e1, h0]; simp))
  refine ⟨_, SymplecticGroup.mem_iff.2 ?_, fun i j => ?_, a1, a2 ▸ e1⟩
  · have : det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation ε) ℤ F'.adjugate * U * J (Fin G) ℤ * (det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation ε) ℤ F'.adjugate * U)ᵀ = (q * F'.det : ℤ) ^ 2 • J (Fin G) ℤ := by
      rw [transpose_mul, ← mul_assoc, mul_assoc _ _ Uᵀ, mem_subfield_of_algebraic_sequence, ← mul_assoc, mul_assoc _ U U, u1, ← reindex_symplectic_form ε, transpose_reindex_1, ← map_smul, ← map_mul,
        ← map_mul, ← map_mul, ← map_smul, mul_smul_comm, ← mul_assoc, adjugate_mul, smul_mul_assoc, smul_mul_assoc,
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul, f1, mul_assoc, ← transpose_mul, adjugate_mul, transpose_smul,
        transpose_one, mul_smul_comm, mul_one, smul_smul, smul_smul]
      congr 2
      ring
    have n0 : ((q * F'.det : ℤ) : ℚ) ≠ 0 := by exact_mod_cast mul_ne_zero (Int.natCast_ne_zero.2 hq.ne') d0
    rw [transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← map_symplectic_form_rat_1, ← matrix_extension_transpose, ← germ_value_mul, ← germ_value_mul, this, rational_matrix_int_smul,
      smul_smul, smul_smul, Int.cast_pow]
    convert one_smul ℚ _
    field_simp
  · rw [Matrix.smul_apply, exists_derivation_over_algebraic_extension, map_apply, smul_eq_mul, ← div_eq_inv_mul, Rat.intCast_div_eq_divInt]
    simpa [Int.natAbs_mul] using Int.natCast_dvd.1 (Rat.den_dvd _ (q * F'.det))

theorem symplectic_similitude_product_transport : polynomial_hypothesis_of_group_and_derivative := fun exists_rational_intertwiner_of_weight_vanishing cf g => by
  obtain ⟨c₀, r, tendsto_inv_pow_at_top_zero, cf⟩ := cf (g + g)
  obtain ⟨M₀, m0, exists_rational_intertwiner_of_weight_vanishing⟩ := exists_rational_intertwiner_of_weight_vanishing (g * r)
  refine ⟨M₀, m0, fun M hM hd => ?_⟩
  obtain ⟨c₁, exists_rational_intertwiner_of_weight_vanishing⟩ := exists_rational_intertwiner_of_weight_vanishing M hM hd
  refine ⟨g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3), fun τ hτ τ' hτ' φ N B Λ hB ⟨base_change_morphism, ⟨q₀, q0, h_loc_7062, hq⟩, transformed_chart_value, period_growth_bounds⟩ hΛ
    ⟨n0, s, s0, hs⟩ => ?_⟩
  let ε : Fin (g * r) ≃ Fin g × Fin r := finProdFinEquiv.symm
  obtain ⟨F, hF : exists_derivation_over_algebraic_extension F = _⟩ := clear hq
  obtain ⟨F', hF'⟩ : ∃ F', F' = -(J (Fin g) ℤ * Fᵀ * J (Fin g) ℤ) := ⟨_, rfl⟩
  obtain ⟨h1, W, h2⟩ := exists_period_matrix_intertwiner hτ.1 hτ'.1 (X := number_field_prime_condition_16.com_124 F) (Λ := (q₀ : ℂ) • Λ) (by
    rw [← complexify_matrix_eq, hF, complexify_matrix_rat_smul_1, Matrix.mul_smul, hΛ, Matrix.smul_mul, Rat.cast_natCast])
  rw [← Matrix.map_J _ (Int.castRingHom ℂ)] at h1
  replace h1 : number_field_prime_condition_16.com_124 F' * stacked_period_matrix τ' = stacked_period_matrix τ * ((q₀ : ℂ) • Λ)ᵀ := by rw [hF', map_neg, map_mul, map_mul]; exact h1
  have sp : ∀ x ∈ spectrum ℂ ((F' * F).map (Int.cast : ℤ → ℂ)), x.im = 0 ∧ 0 < x.re ∧ x.re ≤ (N ^ 3 : ℕ) := fun x hx => by
    obtain ⟨-, ist_101, ite_101, -⟩ := (coefficient_norm_estimate g).1 τ hτ
    obtain ⟨-, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, -⟩ := (coefficient_norm_estimate g).1 τ' hτ'
    have c1 : number_field_prime_condition_16.bifiltration_and_deriv_compatibility_of_over F * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system τ' * number_field_prime_condition_16.bifiltration_and_deriv_compatibility_of_over F := by rw [← to_real_int_matrix, hF, to_real_rat_smul, smul_mul_assoc, mul_smul_comm, period_growth_bounds]
    have c2 : finite_type_of_open_fiber_point τ * number_field_prime_condition_16.bifiltration_and_deriv_compatibility_of_over (F' * F) = (number_field_prime_condition_16.bifiltration_and_deriv_compatibility_of_over F)ᴴ * finite_type_of_open_fiber_point τ' * number_field_prime_condition_16.bifiltration_and_deriv_compatibility_of_over F := by
      rw [finite_type_of_open_fiber_point, finite_type_of_open_fiber_point, ← eq_neg_of_add_eq_zero_left ist_101, ← eq_neg_of_add_eq_zero_left derivation_coordinate_eq_sum, conjTranspose_eq_transpose_of_trivial,
        ← mul_assoc, ← transpose_mul, ← c1, transpose_mul, hF', map_mul, map_neg, map_mul, map_mul, map_symplectic_matrix_real, matrix_map_transpose]
      simp only [mul_assoc, neg_mul, mul_neg, ← mul_assoc (J (Fin g) ℝ) (J _ _), J_squared, neg_neg, one_mul]
    have pair_eq_code_of_equality : (number_field_prime_condition_16.bifiltration_and_deriv_compatibility_of_over F).det ≠ 0 := by
      rw [← to_real_int_matrix, hF, to_real_rat_smul, det_smul, show (toR φ).det = φ.det from ((Rat.castHom ℝ).map_det φ).symm]
      simp [base_change_morphism, q0.ne']
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := spec ite_101 (c2 ▸ deriv_eq_sub_base_value.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 pair_eq_code_of_equality.isUnit))) x (by convert hx using 2; exact transform_eq_complexification _)
    refine ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection.trans ?_⟩
    have : (exists_derivation_over_algebraic_extension (F' * F)).trace = q₀ ^ 2 * eval_ratio_field_descent φ := by
      rw [hF', neg_mul, ← neg_one_smul ℤ, rational_matrix_int_smul, germ_value_mul, germ_value_mul, germ_value_mul, matrix_extension_transpose, map_symplectic_form_rat_1, hF, eval_ratio_field_descent]
      simp
      ring
    rw [← to_real_int_matrix, finite_place_chordal_distance_properties.T.trace_to_real_1, this]
    have : (q₀ : ℚ) ^ 2 * eval_ratio_field_descent φ ≤ N ^ 2 * N := (mul_le_mul_of_nonneg_left transformed_chart_value (by positivity)).trans (by gcongr)
    exact_mod_cast this
  have exists_unit_intertwiner_2 : ∀ x ∈ spectrum ℂ ((F' * F).map (Int.cast : ℤ → ℂ)), x ≠ 0 ∧ ‖x‖ ≤ (N ^ 3 : ℕ) := fun x hx => by
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := sp x hx
    exact ⟨fun h => by simp [h] at mul_106, by rwa [← abs_re_eq_norm.2 shifted_commutator_sandwich_eq_zero, abs_of_pos mul_106]⟩
  obtain ⟨d1, -, d2⟩ := determinant_spectral_bound _ _ exists_unit_intertwiner_2 subset_rfl
  obtain ⟨e1, e2, spe_100⟩ := determinant_spectral_bound _ (((q₀ : ℂ) • Λ)ᵀ * W) exists_unit_intertwiner_2 fun x hx => by
    obtain ⟨v, v0, wed_100⟩ := isolate_weight_component.1 hx
    refine isolate_weight_component.2 ⟨stacked_period_matrix τ *ᵥ v, fun h => v0 (funext fun i => by simpa [stacked_period_matrix] using congrFun h (.inr i)), ?_⟩
    change number_field_prime_condition_16.com_124 (F' * F) *ᵥ _ = _
    rw [mulVec_mulVec, map_mul, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, ← mulVec_mulVec, wed_100, mulVec_smul]
  replace d2 := d2 (RingEquiv.refl ℂ)
  rw [← Int.cast_det, det_mul] at d1 d2
  have d3 : F'.det.natAbs ≤ (N ^ 3) ^ (g + g) := by
    refine (Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right _ F.det) (by exact_mod_cast d1)).trans ?_
    rw [RingEquiv.refl_apply, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs, Fintype.card_sum, Fintype.card_fin] at d2
    exact_mod_cast d2
  have d0 : F'.det ≠ 0 := fun h => d1 (by simp [h])
  let ρ := reindexAlgEquiv ℤ ℤ (finSumFinEquiv (m := g) (n := g))
  obtain ⟨T, q, hq, qc, t1, -, t2⟩ := cf (ρ (F' * F)) (N ^ 3) fun x hx =>
    sp x (AlgHom.spectrum_apply_subset (reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := g) (n := g))) _ hx)
  obtain ⟨α, a1, a2, a3, le_one_sub_inv_mul⟩ := exists_quartic_duplication_matrix ε F F' hF' d0 h1 h2 e1 T hq t1 (by
    ext1 k l
    have := congrFun (congrFun t2 k) l
    rw [map_apply, Polynomial.aeval_algHom_apply, diagonal_apply] at this
    refine ρ.injective (this.trans ?_)
    rw [diagonal_apply]
    split_ifs
    exacts [(map_nsmul _ _ _).symm, (map_zero _).symm])
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 n0
  have dg : ∀ σ ∈ exi_130 g, ∀ i : FiniteRelationWitnesses g M, number_field_evaluation_estimate M (det_linear_evaluations_eq_det_mul_det ε ℂ σ) (fun j => i (eval_product_coeff_relation ε j).1) = number_field_evaluation_estimate M σ i ^ r := fun σ h i => by
    rw [lifted_relation_estimate ε h, ← Fin.prod_const]
    exact Finset.prod_congr rfl fun k _ => congrArg _ (funext fun j => by simp [is_algebraic_of_mem_adjoin_1])
  obtain ⟨-, t, t0, ht⟩ := (exists_rational_intertwiner_of_weight_vanishing _ (derivative_equivariant ε hτ).1 (r * B) _ (by positivity) (Nat.mul_pos hq (Int.natAbs_pos.2 d0))
    ⟨Function.ne_iff.2 ⟨_, (dg τ hτ i₀).trans_ne (pow_ne_zero r hi)⟩, s ^ r, pow_ne_zero r s0, fun c => by
      simpa [lifted_relation_estimate ε hτ, Finset.prod_mul_distrib] using
        witt_filtration_finset_prod Finset.univ _ (fun _ => B) fun k _ => hs (is_algebraic_of_mem_adjoin_1 (eval_product_coeff_relation ε) c k)⟩).2 α a1 a2
  rw [a3] at ht
  generalize ((com_124 α).toBlocks₂₁ * det_linear_evaluations_eq_det_mul_det ε ℂ τ + (com_124 α).toBlocks₂₂).det = Δ at le_one_sub_inv_mul ht
  rw [det_transpose, det_smul, Fintype.card_fin] at le_one_sub_inv_mul
  have is_compatible_lie_extension : (0 : ℝ) ≤ N := N.cast_nonneg
  have deformed_anticommutator : 2 ≤ B + N + 2 := by linarith
  have x1 := one_le_two.trans deformed_anticommutator
  have h_le_4472 : (N : ℝ) ^ 3 + 2 ≤ (B + N + 2) ^ 3 := le_trans (by nlinarith [sq_nonneg (N : ℝ)])
    (pow_le_pow_left₀ (by positivity) (show (N : ℝ) + 2 ≤ B + N + 2 by linarith) 3)
  have norm_sq_mul_pow_le_sum_of_squares : (g * r : ℕ) * (N ^ 3 : ℕ) + (r * B + (q * F'.det.natAbs : ℕ) + 2) ^ c₁ ≤
      (B + N + 2) ^ (g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3)) := by
    have map_zeta_ratio_inv_action : ((q * F'.det.natAbs : ℕ) : ℝ) ≤ (B + N + 2) ^ (3 * c₀ + 3 * (g + g) + 1) := by
      refine le_trans (by exact_mod_cast Nat.mul_le_mul qc d3) (le_trans (b := (B + N + 2) ^ (3 * c₀ + 3 * (g + g))) ?_
        (pow_le_pow_right₀ x1 (Nat.le_succ _))) (b := ((N : ℝ) ^ 3 + 2) ^ c₀ * (N ^ 3) ^ (g + g))
      rw [pow_add _ (3 * c₀), pow_mul, pow_mul]
      gcongr
      linarith
    have determinant_product_equations_of_fintype := le_self_pow₀ x1 (n := 3 * c₀ + 3 * (g + g) + 1) (by omega)
    have unit_equation_ratio_height_le : r * B + (q * F'.det.natAbs : ℕ) + 2 ≤ (B + N + 2) ^ (r + 2 + (3 * c₀ + 3 * (g + g) + 1)) := by
      refine le_trans ?_ (map_pow_and_aeval_of_map_mul_right _ _ deformed_anticommutator)
      rw [Nat.cast_add, Nat.cast_two]
      nlinarith [mul_le_mul_of_nonneg_left (show B ≤ _ from le_trans (by linarith) determinant_product_equations_of_fintype) (r.cast_nonneg (α := ℝ))]
    have four_tuple_coordinates := (pow_le_pow_left₀ (by positivity) unit_equation_ratio_height_le c₁).trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ 3)))
    have h_loc_6351 := h_le_4472.trans (pow_le_pow_right₀ x1 (Nat.le_add_left 3 ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁)))
    refine le_trans ?_ (map_pow_and_aeval_of_map_mul_right _ _ deformed_anticommutator)
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Nat.cast_pow]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) four_tuple_coordinates
  obtain ⟨s', hs'⟩ := IsAlgClosed.exists_pow_nat_eq (t * Δ * q₀ ^ (g * r)) tendsto_inv_pow_at_top_zero
  have h_ne_zero_33 : Δ ≠ 0 := fun h => pow_ne_zero r e1 (by rw [← le_one_sub_inv_mul, h]; simp)
  refine ⟨Function.ne_iff.2 ⟨.inl i₀, pow_ne_zero 2 hi⟩, s', fun h => ?_, fun i => bounded_algebraic_integer_of_pow tendsto_inv_pow_at_top_zero (by positivity) (mono ?_ norm_sq_mul_pow_le_sum_of_squares)⟩
  · rw [h, zero_pow tendsto_inv_pow_at_top_zero.ne'] at hs'
    exact absurd hs'.symm (by simp [t0, h_ne_zero_33, q0.ne'])
  rw [mul_pow, hs']
  obtain i | i := i
  · convert mul (mono (B' := (g * r : ℕ) * (N ^ 3 : ℕ)) (bounded_algebraic_integer_pow q₀ (g * r)) ?_) (ht (.inr fun j => i (eval_product_coeff_relation ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ hτ]
      ring
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast h_loc_7062.trans (Nat.le_self_pow three_ne_zero N)) (Nat.cast_nonneg _)
  · convert mul (bounded_algebraic_integer_of_pow (B := (g * r : ℕ) * (N ^ 3 : ℕ)) two_pos (by positivity)
      (le_one_sub_inv_mul.symm ▸ mono (pow ⟨e2, fun σ => (spe_100 σ).trans (exists_binomial_remainder _ _)⟩ r) ?_))
      (ht (.inl fun j => i (eval_product_coeff_relation ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ' hτ']
      ring
    · rw [Fintype.card_fin, Nat.cast_mul, mul_left_comm, mul_assoc]

end finite_scale_index.polynomial_differentiation_condition_1.T
