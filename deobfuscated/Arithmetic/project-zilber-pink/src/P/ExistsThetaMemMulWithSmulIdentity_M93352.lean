module

public import P.ArithmeticCompatibilityOfThreeComparis_M89657
public import P.LatticeProductComparison_M55782
public import P.ExistsKernelVectorOrBoundedMultiplier_M27654
public import P.EvalWeightedHomogeneousScale_M94683

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
namespace IntegralMatrices
open MetricCone DenseRationalPlaceSystem Matrix int_102.Sub
variable {A : DenseRationalPlaceSystem}

def filtration_data_of_injective_cast : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![1, !![-1, 1; -1, 0], !![0, 1; -1, 0]]

theorem marked_embedding_det_ne_zero (v : Fin 3) : (filtration_data_of_injective_cast v).det = 1 := by
  fin_cases v <;> simp [filtration_data_of_injective_cast, Matrix.det_fin_two]
theorem rational_matrix_det_ne_zero (v : Fin 3) : (cast_int_matrix ℚ (filtration_data_of_injective_cast v)).det ≠ 0 := by
  rw [cast_int_matrix, ← Int.cast_det, marked_embedding_det_ne_zero]
  simp
theorem matrix_value_le_one (v : Fin 3) : valued_linear_size (filtration_data_of_injective_cast v) ≤ 1 := by
  fin_cases v <;> decide
namespace CoprimeSumHypotheses
variable {a b c : ℕ} {E : weighted_atlas_transform.Data_1 A.M 4} {R₀ R₁ : ℕ} {ν : LocalDivisorSpaces A} (h : CoprimeSumHypotheses a b c E R₀ R₁ ν)
include h

theorem marked_embedding_zero (v : Fin 3) : cast_int_matrix ℚ (filtration_data_of_injective_cast v) 0 = E.g v.castSucc 0 := by
  rw [show E.g v.castSucc 0 = _ from congrFun h.exists_complementary_rank_minor v.castSucc]
  fin_cases v <;> ext i <;> fin_cases i <;> simp [filtration_data_of_injective_cast]
theorem exists_uniform_weight_relation : Pairwise fun v w : Fin 3 => cast_int_matrix ℚ (filtration_data_of_injective_cast v) 0 0 * cast_int_matrix ℚ (filtration_data_of_injective_cast w) 0 1 ≠
    cast_int_matrix ℚ (filtration_data_of_injective_cast v) 0 1 * cast_int_matrix ℚ (filtration_data_of_injective_cast w) 0 0 := by
  intro v w hvw
  fin_cases v <;> fin_cases w <;> simp [filtration_data_of_injective_cast] at hvw ⊢
def prime_power_modulus_comparison : IntegralUnimodularTuple A 3 :=
  ⟨⟨fun v => cast_int_matrix ℚ (filtration_data_of_injective_cast v), rational_matrix_det_ne_zero, h.exists_uniform_weight_relation, fun v => E.z v.castSucc, fun _ => R₀, h.int⟩,
    filtration_data_of_injective_cast, fun _ => rfl, marked_embedding_det_ne_zero, fun _ => h.fin _, 1, matrix_value_le_one⟩

theorem valuation_bound_eq_triple : h.prime_power_modulus_comparison.arithmetic_compatibility_of_three_comparisons = 3 * R₀ := by
  simp [prime_power_modulus_comparison, weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons]
theorem step_map_symmetric_power (e : ℕ) (v : Fin 3) :
    h.prime_power_modulus_comparison.map_111 e ≤ prime_ideal_extension_step (cast_int_matrix ℚ (filtration_data_of_injective_cast v)) (E.z v.castSucc) R₀ e :=
  iInf_le _ v
theorem filtration_eq_inf_matrix {e : ℕ} (he : 2 * R₁ ≤ e) :
    E.map_111 e =
      h.prime_power_modulus_comparison.map_111 e ⊓ (weighted_atlas_transform.exists_common_integral_basis (E.z 3) R₁).exi_108 (cast_int_matrix ℚ (exists_eval_sub_eq_sum (a : ℤ) c (2 * R₁) e)) := by
  have hR : E.R (Fin.last 3) = R₁ := by rw [h.range]; rfl
  rw [degree_filtration_successor E h.prime_power_modulus_comparison.toData_1 h.marked_embedding_zero (fun _ => rfl)
      (fun v => by fin_cases v <;> simp [prime_power_modulus_comparison, h.range]) e, cast_integer_evaluation_matrix he, hR,
    extension_step_eq_evaluation_pullback (Nat.cast_ne_zero.2 h.map_c_four_cube_ne_c_six_sq) (E.det _) (congrFun h.exists_complementary_rank_minor (Fin.last 3))
      (hR ▸ h.bounded_integral_filtration_at_three) he]
  rfl
theorem effective_bound_of_prime_power_window : 2 * R₁ ≤ 2 * E.arithmetic_compatibility_of_three_comparisons := by
  rw [h.arithmetic_compatibility_of_three_comparisons]
  omega
theorem exists_theta_mem_mul_with_smul_identity :
    prime_degree_bounds_map_cast_int_matrix (fromCols (exists_eval_sub_eq_sum (a : ℤ) c (2 * R₁) (2 * E.arithmetic_compatibility_of_three_comparisons))
      (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
    (is_big_o_finset_sum (h.prime_power_modulus_comparison.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) (weighted_atlas_transform.exists_common_integral_basis (E.z 3) R₁)) = ⊤ := by
  refine augmented_matrix_space_eq_top _ ?_
  rw [← h.filtration_eq_inf_matrix h.effective_bound_of_prime_power_window, local_radius_pairing_bound _ le_rfl, local_radius_pairing_bound _ (by rw [h.valuation_bound_eq_triple, h.arithmetic_compatibility_of_three_comparisons]; omega),
    integral_basis_rank_formula h.bounded_integral_filtration_at_three, h.valuation_bound_eq_triple]
  simp [Fin.sum_univ_four, Fin.sum_univ_three, prime_power_modulus_comparison, h.range, h.arithmetic_compatibility_of_three_comparisons, A.mass]
  ring
variable (d : SubspaceDegree A)

include d in
theorem logarithmic_weight_estimate :
    A.local_exponent_sum_sub_correction a (E.z 3) (E.z 0) + A.local_exponent_sum_sub_correction b (E.z 3) (E.z 1) + A.local_exponent_sum_sub_correction c (E.z 3) (E.z 2) +
      (Real.log a * ((R₀ - (E.z 0).mul_volume_ball_le_lintegral_of_circle_average) * (R₁ - (E.z 3).mul_volume_ball_le_lintegral_of_circle_average) - exists_eq_of_mixed_moments (E.z 3) R₁) +
        Real.log b * ((R₀ - (E.z 1).mul_volume_ball_le_lintegral_of_circle_average) * (R₁ - (E.z 3).mul_volume_ball_le_lintegral_of_circle_average) - exists_eq_of_mixed_moments (E.z 3) R₁) +
        Real.log c * ((R₀ - (E.z 2).mul_volume_ball_le_lintegral_of_circle_average) * (R₁ - (E.z 3).mul_volume_ball_le_lintegral_of_circle_average) - exists_eq_of_mixed_moments (E.z 3) R₁)) ≤
    ∑ ℓ ∈ finite_place_sum_bound a ∪ finite_place_sum_bound b ∪ finite_place_sum_bound c, Real.log ℓ * A.prime_subspace_weight ℓ
      (fromCols (exists_eval_sub_eq_sum (a : ℤ) c (2 * R₁) (2 * E.arithmetic_compatibility_of_three_comparisons)) (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (is_big_o_finset_sum (h.prime_power_modulus_comparison.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) (weighted_atlas_transform.exists_common_integral_basis (E.z 3) R₁)) := by
  have key (v : Fin 3) (u : ℕ) (hu : u ≠ 0) (wed_100 : filtration_data_of_injective_cast v 0 0 * a + filtration_data_of_injective_cast v 0 1 * c = (u : ℤ)) := by
    have := generated_lattice_block_estimate d (generated_sublattice_of_weight_parity _ h.prime_power_modulus_comparison.fin _) (h.fin _) (h.fin 3) h.bounded_integral_filtration_at_three (marked_embedding_det_ne_zero v)
      (h.step_map_symmetric_power _ v) h.exists_theta_mem_mul_with_smul_identity hu fun j i => by rw [← wed_100]; exact power_dvd_symmetric_matrix_entry h.effective_bound_of_prime_power_window _ _ j i
    rwa [weighted_sum_affine_identity h.bounded_integral_filtration_at_three (R₀ - (E.z v.castSucc).mul_volume_ball_le_lintegral_of_circle_average) 1
      (f := fun j => (R₀ : ℝ) - j - (E.z v.castSucc).mul_volume_ball_le_lintegral_of_circle_average) fun j => by ring, one_mul] at this
  have ha := key 0 a h.modular_entry_ne_zero (by simp [filtration_data_of_injective_cast])
  have hb := key 1 b h.quadratic_expression_ne_zero (by simp [filtration_data_of_injective_cast]; have := h.add; omega)
  have hc := key 2 c h.map_c_four_cube_ne_c_six_sq (by simp [filtration_data_of_injective_cast])
  simp only [Fin.reduceCastSucc] at ha hb hc
  rw [Finset.sum_union (Finset.disjoint_union_left.2 ⟨eventually_disjoint_of_place_ne h.modular_entry_ne_zero h.map_c_four_cube_ne_c_six_sq h.coprime_outer_terms,
    eventually_disjoint_of_place_ne h.quadratic_expression_ne_zero h.map_c_four_cube_ne_c_six_sq h.coprime_components⟩),
    Finset.sum_union (eventually_disjoint_of_place_ne h.modular_entry_ne_zero h.quadratic_expression_ne_zero h.eventually_distance_bound_of_rationality)]
  linarith
theorem rank_preserving_evaluation_bound {m : ℝ} (h_loc_12558 : d.rational_matrix_weight_1 (odd_block_subobject (E.z 0) R₀) (rational_row_matrix (c / a) R₀) ≤
      (E.z 0).mul_volume_ball_le_lintegral_of_circle_average * Real.log (c / a) + m) :
    d.local_divisor_weight_1 ν (h.prime_power_modulus_comparison.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) - d.local_divisor_weight ν (E.z 3) + A.local_exponent_sum_sub_correction a (E.z 3) (E.z 0) +
        A.local_exponent_sum_sub_correction b (E.z 3) (E.z 1) + A.local_exponent_sum_sub_correction c (E.z 3) (E.z 2) + d.leading_derivative_estimate (E.z 3) (E.z 0) R₁ R₀ (c / a) -
        Real.log c * ((E.arithmetic_compatibility_of_three_comparisons + ∑ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * (R₁ - (E.z 3).mul_volume_ball_le_lintegral_of_circle_average) + 8 * R₁ ^ 2) -
        (Real.log 2 * (4 * R₁ * (E.arithmetic_compatibility_of_three_comparisons + R₀)) + scaled_observable_preserves_invariant_tensors (2 * E.arithmetic_compatibility_of_three_comparisons + 2 * R₁) +
          2 * R₁ * (m + 3 * scaled_observable_preserves_invariant_tensors (4 * R₀ + 3)) +
          3 * scaled_observable_preserves_invariant_tensors ((2 * R₀ + 2) * (2 * R₁) + (2 * E.arithmetic_compatibility_of_three_comparisons + 2 * R₁))) ≤
      d.local_divisor_weight_1 ν (E.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) := by
  have hΓ := generated_sublattice_of_weight_parity _ h.prime_power_modulus_comparison.fin (2 * E.arithmetic_compatibility_of_three_comparisons)
  have hS : A.GeneratedSublattice (weighted_atlas_transform.exists_common_integral_basis (E.z 3) R₁) := generated_sublattice_product fun j => (h.fin 3).2 _
  have hs := Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨h.ideal_sheaf_local_coordinate_form (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right a b) c) _) h.modular_entry_ne_zero,
      h.ideal_sheaf_local_coordinate_form (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left b a) c) _) h.quadratic_expression_ne_zero⟩,
      h.ideal_sheaf_local_coordinate_form (dvd_mul_of_dvd_left (dvd_mul_left c _) _) h.map_c_four_cube_ne_c_six_sq⟩
  have mem_102 := h.step_map_symmetric_power (2 * E.arithmetic_compatibility_of_three_comparisons) 0
  rw [show cast_int_matrix ℚ (filtration_data_of_injective_cast 0) = 1 by simp [filtration_data_of_injective_cast], extension_step_one] at mem_102
  have top := h.exists_theta_mem_mul_with_smul_identity
  rw [prime_degree_bounds_map_cast_int_matrix, cast_from_cols_one, map_sum_index_from_cols, int_102.Sub.map_one_1, cast_integer_evaluation_matrix h.effective_bound_of_prime_power_window] at top
  obtain ⟨q, hq, wed_100⟩ := subgroup_image_bound d h.a_pos (by have := h.add; omega) h.effective_bound_of_prime_power_window hΓ (h.fin 0) (h.int 0)
    (h.fin 3) mem_102 top h_loc_12558
  have h_loc_16718 := local_divisor_weight_sum d _ ν hΓ hS h.exists_theta_mem_mul_with_smul_identity _ hs hq
  rw [← h.filtration_eq_inf_matrix h.effective_bound_of_prime_power_window, cast_integer_evaluation_matrix h.effective_bound_of_prime_power_window] at h_loc_16718
  have h_loc_23671 : d.local_divisor_weight_1 ν (weighted_atlas_transform.exists_common_integral_basis (E.z 3) R₁) = -d.local_divisor_weight ν (E.z 3) := by
    rw [weighted_atlas_transform.exists_common_integral_basis, d.local_weight_generated_sum ν fun j => (h.fin 3).2 _, d.divisor_weight_eq_neg_sum ν (h.fin 3) h.bounded_integral_filtration_at_three, neg_neg,
      sum_int_ioc_eq_sum_range_reverse R₁ fun x => d.local_divisor_weight_1 ν ((E.z 3).step x)]
  have loc := h.logarithmic_weight_estimate d
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero h.quadratic_expression_ne_zero
  have hc0 : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero h.map_c_four_cube_ne_c_six_sq
  rw [Real.log_div hc0.ne' (Nat.cast_ne_zero.2 h.modular_entry_ne_zero)] at wed_100
  have hsum : ∑ j, prime_coordinate_weight_1 (E.z 3) R₁ j * ((2 * E.arithmetic_compatibility_of_three_comparisons : ℕ) * Real.log 2 +
      ((2 * E.arithmetic_compatibility_of_three_comparisons : ℕ) - 1 - j) * Real.log c -
        (R₀ - j - (E.z 0).mul_volume_ball_le_lintegral_of_circle_average) * (Real.log c - Real.log a)) = _ :=
    weighted_sum_affine_identity h.bounded_integral_filtration_at_three ((2 * E.arithmetic_compatibility_of_three_comparisons : ℕ) * Real.log 2 + ((2 * E.arithmetic_compatibility_of_three_comparisons : ℕ) - 1) * Real.log c -
      (R₀ - (E.z 0).mul_volume_ball_le_lintegral_of_circle_average) * (Real.log c - Real.log a)) (Real.log a) fun j => by ring
  rw [hsum] at wed_100
  have h_le_1740 : Real.log b ≤ Real.log c :=
    Real.log_le_log analytic_polynomial_condition_of_special_linear (Nat.cast_le.2 (by have := h.add; omega))
  have h_le_1502 : Real.log c ≤ Real.log 2 + Real.log b := by
    rw [← Real.log_mul two_ne_zero analytic_polynomial_condition_of_special_linear.ne']
    exact Real.log_le_log hc0
      (by exact_mod_cast (by have := h.le; have := h.add; omega : c ≤ 2 * b))
  have L2 := Real.log_nonneg one_le_two
  have local_pair_relation : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  have maximal_valuation_difference : (0 : ℝ) ≤ R₁ := Nat.cast_nonneg _
  have CompatibleTorsionAction := Real.log_natCast_nonneg c
  have μ1 := abs_le.1 (abs_projection_le_of_bounded (h.int 1) : |(E.z 1).mul_volume_ball_le_lintegral_of_circle_average| ≤ R₀)
  have h_loc_14053 := abs_le.1 (abs_projection_le_of_bounded h.bounded_integral_filtration_at_three)
  have M0 := mixed_moment_quantity_nonneg (z := E.z 3) (R := R₁)
  have FreeGradedGenerators := mixed_moment_le_twice_radius_sq (z := E.z 3) (R := R₁)
  have padic_field_derivation := sub_nonneg.2 h_loc_14053.2
  have D1 : (R₁ : ℝ) - (E.z 3).mul_volume_ball_le_lintegral_of_circle_average ≤ 2 * R₁ := by linarith
  have first_variable_not_mem_ideal := sub_nonneg.2 μ1.2
  have constraint_indicator_product := mul_le_mul_of_nonneg_right (by linarith : Real.log c - Real.log 2 ≤ Real.log b)
    (mul_nonneg first_variable_not_mem_ideal padic_field_derivation)
  have joint_observable_filtration := mul_le_mul_of_nonneg_right h_le_1740 M0
  have binary_cubic_value_1 := mul_le_mul_of_nonneg_left FreeGradedGenerators CompatibleTorsionAction
  have dedekind_weierstrass_of_integrality :=
    mul_le_mul_of_nonneg_left (by nlinarith : ((R₁ : ℝ) - (E.z 3).mul_volume_ball_le_lintegral_of_circle_average) ^ 2 ≤ 4 * R₁ ^ 2) CompatibleTorsionAction
  have analytic_polynomial_hypothesis_1 := mul_nonneg CompatibleTorsionAction padic_field_derivation
  have analytic_mv_polynomial_condition_2 := mul_le_mul_of_nonneg_left (mul_le_mul D1
    (by linarith : 7 * (R₀ : ℝ) + 2 * R₁ - (E.z 1).mul_volume_ball_le_lintegral_of_circle_average ≤ 8 * R₀ + 2 * R₁) (by linarith)
    (by positivity)) L2
  push_cast [h.arithmetic_compatibility_of_three_comparisons, Fintype.card_fin, Fin.sum_univ_four] at wed_100 h_loc_16718 ⊢
  linarith
end CoprimeSumHypotheses
end IntegralMatrices
end Ari_102
