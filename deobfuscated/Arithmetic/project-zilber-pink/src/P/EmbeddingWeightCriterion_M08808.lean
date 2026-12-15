import P.ExistsConjugatePreservingSubspace_M25843
import P.ArithmeticBoundOfSiegelGeometry_M82020
import P.EmbeddingWeightHypotheses_M35156

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.SubexponentialWeightedAction
open Matrix Module finite_scale_index finite_scale_index.L finite_scale_index.IsHypersurfacePresentation finite_scale_index.fib_100
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 definable_coordinate_bounds ht field_height_constant DifferentialHeightData matrix_subspace_map_condition FiniteVariableFamily integral_differential_tensor_lattice)
open descends_to_subfield (add_le_pow_add_succ_1 pow_le_pow_mul_of_le_pow_1)

open IntermediateField in
theorem exists_level_fixing_number_field : number_field_valuation_condition_145 := fun ζ hζ => by
  have := adjoin.finiteDimensional hζ.isIntegral
  have : NumberField ℚ⟮ζ⟯ := NumberField.of_module_finite ℚ _
  obtain ⟨N, is_compatible_lie_extension, h⟩ := is_admissible_matrix.galois_equivariant_correspondence_growth.PowerSeriesFrobeniusLift.exists_level_fixing_number_field ℚ⟮ζ⟯
  exact ⟨N, is_compatible_lie_extension, fun O σ a => (((O.valuation_le_one_iff _).2 (natCast_mem O N)).lt_or_eq).imp_right fun e =>
    h O σ e a _ (mem_adjoin_simple_self _ _)⟩

theorem intermediate_field_of_polynomial_condition (wt : FiniteVariableFamily) (h0 : integral_differential_tensor_lattice) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (weighted_monomial_mem : tagged_matrix_inverse_separation_condition) : even_theta_compatibility_of_relation_conditions := by
  intro re separating_coordinates_smul exists_alg_equiv_of_fixed_values m0 hK pt t1 t2 matrix_submodule_bound_combined integral_base_of_positive_level _ _ first_factor_relation_of_product differential_system_pairing S inv_product_pos_and_le_inv_mul_pow sz D
  obtain ⟨κ, R, hR, exists_factorial_unit_bound⟩ := block_perturbation_estimate re separating_coordinates_smul m0 pt t1 t2 matrix_submodule_bound_combined (S.C D)
  obtain ⟨c₁, inv_product_pos_and_le_inv_mul_pow⟩ := inv_product_pos_and_le_inv_mul_pow D
  obtain ⟨W, la⟩ := valuation_specialization wt h0 f1 exists_level_fixing_number_field exists_alg_equiv_of_fixed_values m0 hK first_factor_relation_of_product differential_system_pairing sz D
  have key : ∀ j a : ℕ, ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ y ∈ R, ∀ y' (k₀ k : Equ_100) [NumberField k₀] [NumberField k],
      (S.C D).GeneratedFunctionAlgebra k₀ y → k₀ ≤ k → (S.C D).GeneratedFunctionAlgebra k y' → ∀ b (N : ℕ), D.ultrafilter_bounded b y → b ≤ D.subobject_of_weighted_submodule y → D.subalgebra_compatibility b N → (N : ℝ) ≤ A ^ a →
      finrank ℚ (complex_coordinate_condition D.n ℚ) < finrank ℚ b + j → ScaleDominates D (A ^ c) y y' ∨
        DifferentialHeightData k (matrix_subspace_map_condition (definable_coordinate_bounds ((S.C D).θ 3 y)) (definable_coordinate_bounds ((S.C D).θ 3 y'))) (field_height_constant k₀ / A + (A + finrank ℚ k) ^ c) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ b _ _ _ _ _ h => absurd h (not_lt.2 (Submodule.finrank_le b))⟩
    | succ j ih =>
      intro a
      obtain ⟨q, hq⟩ : ∃ q, q = (a + 1 + 1) * κ + 0 + 1 := ⟨_, rfl⟩
      obtain ⟨e, he⟩ : ∃ e, e = W + q * 3 + 1 := ⟨_, rfl⟩
      obtain ⟨c, ih⟩ := ih (a + e * c₁)
      refine ⟨c + a + (W + q * 3 + (2 + e * c₁ + 1)), fun A A2 y hy y' k₀ k _ _ i₀ transfer_of_algebraic_independent_images i' b N tb lb pulled_back_operator_condition hN hj => ?_⟩
      obtain ⟨x, w, t, p, Q, differential_coefficient_eval, hQ⟩ := exists_factorial_unit_bound y hy b N tb pulled_back_operator_condition
      have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
      have A1 : 1 ≤ A := by linarith
      have p2 : 2 ≤ A + finrank ℚ k := by linarith
      by_cases cont_diff_at_smul_fderiv_apply : H.projective_point_field_condition D x ((A ^ e) ^ c₁)
      · obtain ⟨U, N', ne, h_mem_1071, h_loc_318, matrix_relation_complexity_bound, hN'⟩ := cont_diff_at_smul_fderiv_apply
        obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := con_101 count_le_succ_height_mul_pi lie_normalizer_reduction_1 weighted_monomial_mem tb lb w p h_mem_1071 h_loc_318 ne pulled_back_operator_condition matrix_relation_complexity_bound
        refine (ih A A2 y hy y' k₀ k i₀ transfer_of_algebraic_independent_images i' _ _ s1 s2 determinant_product_equations_of_pos ?_ (by have := Submodule.finrank_lt_finrank_of_lt mul_vec_eq_zero_of_det_ne_zero; omega)).imp
          (fun ⟨V, M, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ => ⟨V, M, a1, a2, a3, le_one_sub_inv_mul.trans (pow_le_pow_right₀ A1 (by omega)), iterate_two_pow_le_ack⟩)
          fun h => differential_height_data_mono h (fun _ => id) (add_le_add le_rfl (pow_le_pow_right₀ (by linarith) (by omega)))
        rw [Nat.cast_mul, pow_add, pow_mul]
        exact mul_le_mul hN hN' (Nat.cast_nonneg _) (by positivity)
      have h_loc_9225 : ∀ z : ℝ, 2 ≤ z → (W : ℝ) ≤ z ^ W := fun z h =>
        le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two h W)
      refine (la y y' x k₀ k b Q A (A ^ e) ((A ^ e) ^ c₁) (A ^ q) i₀ transfer_of_algebraic_independent_images i' (((lie_normalizer_reduction_1 D b y).2 tb).1 x w)
        (local_approximation_bound.chart_fiber_eq w.2 ▸ local_approximation_bound.mem_analytic_sequence_of_transform tb.1.1) hQ (fun x' E _ ξ h h' => (inv_product_pos_and_le_inv_mul_pow _ (A2.trans (le_self_pow₀ A1 (by omega))) x x' E ξ h h').resolve_left cont_diff_at_smul_fderiv_apply)
        A1 (by positivity) (by positivity) ?_ ?_).imp
          (fun h => ⟨b, N, tb, lb, pulled_back_operator_condition, hN.trans (pow_le_pow_right₀ A1 (by omega)), local_approximation_bound.chart_fiber_eq w.2 ▸ h⟩)
          fun h => differential_height_data_mono h (fun _ => id) (add_le_add le_rfl (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))))
      · exact hq ▸ add_le_pow_add_succ_1 A2 (le_trans (by exact_mod_cast differential_coefficient_eval) (pow_le_pow_mul_of_le_pow_1 (by positivity)
          (add_le_pow_add_succ_1 A2 hN (A2.trans_eq (pow_one A).symm)) κ)) (pow_zero A).ge
      · rw [he, pow_succ A, pow_add, pow_mul]
        have := h_loc_9225 A A2
        gcongr
      · have l : A ≤ A + finrank ℚ k := by linarith
        rw [pow_add, pow_add, pow_mul]
        exact mul_le_mul (mul_le_mul (h_loc_9225 _ p2) (by gcongr) (by positivity) (by positivity)) (add_le_pow_add_succ_1 p2
          (pow_le_pow_left₀ d0 (by linarith) 2) (pow_le_pow_mul_of_le_pow_1 (by positivity) (pow_le_pow_left₀ (by linarith) l e) c₁))
          (by positivity) (by positivity)
  obtain ⟨c, key⟩ := key (finrank ℚ (complex_coordinate_condition D.n ℚ) + 1) 0
  refine ⟨c, fun A A2 y y' k₀ k _ _ i₀ transfer_of_algebraic_independent_images i' => ?_⟩
  obtain ⟨γ, hγ, r⟩ := hR y i₀.1
  have i₁ := (integral_base_of_positive_level D _ k₀ y i₀).1 γ hγ
  have := key A A2 _ r y' k₀ k i₁ transfer_of_algebraic_independent_images i' ⊥ 1 ⟨local_approximation_bound.bot_lie_subspace_properties i₁.1, fun _ _ _ => bot_le⟩ bot_le
    ⟨one_pos, fun a => ⟨0, funext fun _ => Int.cast_zero, fun x (h : x = 0) => by rw [h, mulVec_zero, dotProduct_zero]⟩⟩
    (by simp) (by omega)
  rw [(theta_eq_iff_mem_orbit i₀.1 i₁.1).2 ⟨γ, hγ, _, rfl, rfl⟩] at this
  refine this.imp_left fun h => ?_
  have := scale_dominates_arithmetic_action lv lie_compatible_arithmetic_action (inv_mem hγ) h
  rwa [← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel, local_approximation_bound.one_matrix_action] at this

theorem intermediate_field_of_embedding_weights (a : EmbeddingWeightHypotheses) : field_height_constant_le_finrank_sq_add_sum := arithmetic_bound_of_siegel_geometry a.G.f.siegel_algebra_condition
theorem embedding_weight_criterion (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (y : FiberAnalyticHypotheses) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) : even_theta_compatibility_of_relation_conditions := intermediate_field_of_polynomial_condition a.wt a.h0 f1 x.lv x.count_le_succ_height_mul_pi x.lie_normalizer_reduction_1 x.lie_compatible_arithmetic_action y.weighted_monomial_mem
end ArithmeticMatrix.SubexponentialWeightedAction
