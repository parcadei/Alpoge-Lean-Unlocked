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

theorem marked_embedding_det_ne_zero (v : Fin 3) : (filtration_data_of_injective_cast v).det = 1 := by fin_cases v <;> simp [filtration_data_of_injective_cast]

theorem rational_matrix_det_ne_zero (v : Fin 3) : (cast_int_matrix ℚ (filtration_data_of_injective_cast v)).det ≠ 0 := by
  rw [cast_int_matrix, ← Int.cast_det, marked_embedding_det_ne_zero]
  simp

theorem matrix_value_le_one (v : Fin 3) : valued_linear_size (filtration_data_of_injective_cast v) ≤ 1 :=
  Finset.sup_le fun ⟨i, j⟩ _ => by fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [filtration_data_of_injective_cast]

namespace CoprimeSumHypotheses
variable {a b c : ℕ} {E : weighted_atlas_transform.Data_1 A.M 4} {R₀ R₁ : ℕ} {ν : LocalDivisorSpaces A} (h : CoprimeSumHypotheses a b c E R₀ R₁ ν)
include h

theorem marked_embedding_zero (v : Fin 3) : cast_int_matrix ℚ (filtration_data_of_injective_cast v) 0 = E.g v.castSucc 0 := by
  rw [congrFun h.exists_complementary_rank_minor v.castSucc]
  ext i
  fin_cases v <;> fin_cases i <;> simp [filtration_data_of_injective_cast]

theorem exists_uniform_weight_relation : Pairwise fun v w : Fin 3 => cast_int_matrix ℚ (filtration_data_of_injective_cast v) 0 0 * cast_int_matrix ℚ (filtration_data_of_injective_cast w) 0 1 ≠
    cast_int_matrix ℚ (filtration_data_of_injective_cast v) 0 1 * cast_int_matrix ℚ (filtration_data_of_injective_cast w) 0 0 := fun v w hvw => by
  simpa only [h.marked_embedding_zero] using E.exists_uniform_weight_relation ((Fin.castSucc_injective 3).ne hvw)

def prime_power_modulus_comparison : IntegralUnimodularTuple A 3 :=
  ⟨⟨fun v => cast_int_matrix ℚ (filtration_data_of_injective_cast v), rational_matrix_det_ne_zero, h.exists_uniform_weight_relation, fun v => E.z v.castSucc, fun _ => R₀, h.int⟩, filtration_data_of_injective_cast,
    fun _ => rfl, marked_embedding_det_ne_zero, fun _ => h.fin _, 1, matrix_value_le_one⟩

theorem valuation_bound_eq_triple : h.prime_power_modulus_comparison.arithmetic_compatibility_of_three_comparisons = 3 * R₀ := by simp [prime_power_modulus_comparison, weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons]

theorem step_map_symmetric_power (e : ℕ) (v : Fin 3) : h.prime_power_modulus_comparison.map_111 e ≤ prime_ideal_extension_step (cast_int_matrix ℚ (filtration_data_of_injective_cast v)) (E.z v.castSucc) R₀ e := iInf_le _ v

theorem filtration_eq_inf_matrix {e : ℕ} (he : 2 * R₁ ≤ e) :
    E.map_111 e = h.prime_power_modulus_comparison.map_111 e ⊓ (weighted_atlas_transform.exists_common_integral_basis (E.z 3) R₁).exi_108 (cast_int_matrix ℚ (exists_eval_sub_eq_sum (a : ℤ) c (2 * R₁) e)) := by
  rw [degree_filtration_successor E h.prime_power_modulus_comparison.toData_1 h.marked_embedding_zero (fun _ => rfl) (fun v => by rw [h.range]; fin_cases v <;> rfl),
    cast_integer_evaluation_matrix he, ← extension_step_eq_evaluation_pullback (Nat.cast_ne_zero.2 h.map_c_four_cube_ne_c_six_sq) (E.det 3) (congrFun h.exists_complementary_rank_minor 3) h.bounded_integral_filtration_at_three he, h.range]
  rfl

theorem effective_bound_of_prime_power_window : 2 * R₁ ≤ 2 * E.arithmetic_compatibility_of_three_comparisons := by rw [h.arithmetic_compatibility_of_three_comparisons]; omega

theorem exists_theta_mem_mul_with_smul_identity : prime_degree_bounds_map_cast_int_matrix (fromCols (exists_eval_sub_eq_sum (a : ℤ) c (2 * R₁) (2 * E.arithmetic_compatibility_of_three_comparisons)) (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
    (is_big_o_finset_sum (h.prime_power_modulus_comparison.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) (weighted_atlas_transform.exists_common_integral_basis (E.z 3) R₁)) = ⊤ := by
  refine augmented_matrix_space_eq_top _ ?_
  rw [← h.filtration_eq_inf_matrix h.effective_bound_of_prime_power_window, local_radius_pairing_bound E le_rfl, local_radius_pairing_bound h.prime_power_modulus_comparison.toData_1 (by rw [h.valuation_bound_eq_triple, h.arithmetic_compatibility_of_three_comparisons]; omega),
    integral_basis_rank_formula h.bounded_integral_filtration_at_three, h.valuation_bound_eq_triple, A.mass, h.arithmetic_compatibility_of_three_comparisons]
  simp [prime_power_modulus_comparison, Fin.sum_univ_four, Fin.sum_univ_three, h.range]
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
  have one := fun (v : Fin 3) {u : ℕ} (hu : u ≠ 0) (e : filtration_data_of_injective_cast v 0 0 * a + filtration_data_of_injective_cast v 0 1 * c = u) =>
    generated_lattice_block_estimate d (generated_sublattice_of_weight_parity h.prime_power_modulus_comparison.toData_1 h.prime_power_modulus_comparison.fin _) (h.fin v.castSucc) (h.fin 3) h.bounded_integral_filtration_at_three (marked_embedding_det_ne_zero v)
      (h.step_map_symmetric_power _ v) h.exists_theta_mem_mul_with_smul_identity hu fun j i => e ▸ power_dvd_symmetric_matrix_entry h.effective_bound_of_prime_power_window _ _ j i
  have h₀ := one 0 h.modular_entry_ne_zero (by simp [filtration_data_of_injective_cast])
  have h₁ := one 1 h.quadratic_expression_ne_zero (by simp [filtration_data_of_injective_cast, ← h.add])
  have h₂ := one 2 h.map_c_four_cube_ne_c_six_sq (by simp [filtration_data_of_injective_cast])
  rw [weighted_sum_affine_identity h.bounded_integral_filtration_at_three (R₀ - Mri_100.mul_volume_ball_le_lintegral_of_circle_average _) 1 fun _ => by rw [one_mul, sub_right_comm]] at h₀ h₁ h₂
  rw [Finset.sum_union (Finset.disjoint_union_left.2 ⟨eventually_disjoint_of_place_ne h.modular_entry_ne_zero h.map_c_four_cube_ne_c_six_sq h.coprime_outer_terms,
    eventually_disjoint_of_place_ne h.quadratic_expression_ne_zero h.map_c_four_cube_ne_c_six_sq h.coprime_components⟩), Finset.sum_union (eventually_disjoint_of_place_ne h.modular_entry_ne_zero h.quadratic_expression_ne_zero h.eventually_distance_bound_of_rationality)]
  simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc] at h₀ h₁ h₂
  linarith

theorem rank_preserving_evaluation_bound {m : ℝ} (h_loc_12558 : d.rational_matrix_weight_1 (odd_block_subobject (E.z 0) R₀) (rational_row_matrix (c / a) R₀) ≤
      (E.z 0).mul_volume_ball_le_lintegral_of_circle_average * Real.log (c / a) + m) :
    d.local_divisor_weight_1 ν (h.prime_power_modulus_comparison.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) - d.local_divisor_weight ν (E.z 3) + A.local_exponent_sum_sub_correction a (E.z 3) (E.z 0) + A.local_exponent_sum_sub_correction b (E.z 3) (E.z 1) +
        A.local_exponent_sum_sub_correction c (E.z 3) (E.z 2) + d.leading_derivative_estimate (E.z 3) (E.z 0) R₁ R₀ (c / a) -
        Real.log c * ((E.arithmetic_compatibility_of_three_comparisons + ∑ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * (R₁ - (E.z 3).mul_volume_ball_le_lintegral_of_circle_average) + 8 * R₁ ^ 2) -
        (Real.log 2 * (4 * R₁ * (E.arithmetic_compatibility_of_three_comparisons + R₀)) + scaled_observable_preserves_invariant_tensors (2 * E.arithmetic_compatibility_of_three_comparisons + 2 * R₁) + 2 * R₁ * (m + 3 * scaled_observable_preserves_invariant_tensors (4 * R₀ + 3)) +
          3 * scaled_observable_preserves_invariant_tensors ((2 * R₀ + 2) * (2 * R₁) + (2 * E.arithmetic_compatibility_of_three_comparisons + 2 * R₁))) ≤
      d.local_divisor_weight_1 ν (E.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) := by
  have hΓ := generated_sublattice_of_weight_parity h.prime_power_modulus_comparison.toData_1 h.prime_power_modulus_comparison.fin (2 * E.arithmetic_compatibility_of_three_comparisons)
  have hS : ∀ j : Fin (2 * R₁), A.GeneratedSublattice ((E.z 3).step (R₁ - j)) := fun _ => (h.fin 3).2 _
  have exists_theta_mem_mul_with_smul_identity := h.exists_theta_mem_mul_with_smul_identity
  rw [prime_degree_bounds_map_cast_int_matrix, cast_from_cols_one, map_sum_index_from_cols, int_102.Sub.map_one_1, cast_integer_evaluation_matrix h.effective_bound_of_prime_power_window] at exists_theta_mem_mul_with_smul_identity
  have first : h.prime_power_modulus_comparison.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons) ≤ exists_nonzero_coeff_expansion (E.z 0) R₀ (2 * E.arithmetic_compatibility_of_three_comparisons) := by
    simpa [filtration_data_of_injective_cast, extension_step_one] using h.step_map_symmetric_power (2 * E.arithmetic_compatibility_of_three_comparisons) 0
  obtain ⟨q, hq, real⟩ := subgroup_image_bound d h.a_pos (h.add ▸ Nat.le_add_right a b) h.effective_bound_of_prime_power_window hΓ (h.fin 0) (h.int 0)
    (h.fin 3) first exists_theta_mem_mul_with_smul_identity h_loc_12558
  have h_loc_16718 := local_divisor_weight_sum d _ ν hΓ (generated_sublattice_product hS) h.exists_theta_mem_mul_with_smul_identity (finite_place_sum_bound a ∪ finite_place_sum_bound b ∪ finite_place_sum_bound c)
    (by
      simp only [Finset.disjoint_union_left]
      exact ⟨⟨h.ideal_sheaf_local_coordinate_form ⟨b * c * (a + c), by ring⟩ h.modular_entry_ne_zero, h.ideal_sheaf_local_coordinate_form ⟨a * c * (a + c), by ring⟩ h.quadratic_expression_ne_zero⟩,
        h.ideal_sheaf_local_coordinate_form ⟨a * b * (a + c), by ring⟩ h.map_c_four_cube_ne_c_six_sq⟩) hq
  have star : d.local_divisor_weight_1 ν (weighted_atlas_transform.exists_common_integral_basis (E.z 3) R₁) = -d.local_divisor_weight ν (E.z 3) := by
    rw [d.divisor_weight_eq_neg_sum ν (h.fin 3) h.bounded_integral_filtration_at_three, neg_neg, sum_int_ioc_eq_sum_range_reverse R₁ fun i => d.local_divisor_weight_1 ν ((E.z 3).step i)]
    exact d.local_weight_generated_sum ν hS
  have loc := h.logarithmic_weight_estimate d
  rw [← weighted_atlas_transform.exists_common_integral_basis, ← h.filtration_eq_inf_matrix h.effective_bound_of_prime_power_window, star, cast_integer_evaluation_matrix h.effective_bound_of_prime_power_window, Fintype.card_fin, Fintype.card_fin] at h_loc_16718
  have ha : (0 : ℝ) < a := Nat.cast_pos.2 h.a_pos
  have hb : (0 : ℝ) < b := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.quadratic_expression_ne_zero)
  have hc : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.map_c_four_cube_ne_c_six_sq)
  have low : Real.log b ≤ Real.log c := Real.log_le_log hb (by exact_mod_cast h.add ▸ Nat.le_add_left b a)
  have high : Real.log c ≤ Real.log 2 + Real.log b := by
    rw [← Real.log_mul two_ne_zero hb.ne']
    exact Real.log_le_log hc (by exact_mod_cast (by have := h.add; have := h.le; omega : c ≤ 2 * b))
  rw [Real.log_div hc.ne' ha.ne', weighted_sum_affine_identity h.bounded_integral_filtration_at_three (((2 * E.arithmetic_compatibility_of_three_comparisons : ℕ) : ℝ) * Real.log 2 +
    (((2 * E.arithmetic_compatibility_of_three_comparisons : ℕ) : ℝ) - 1) * Real.log c - (R₀ - (E.z 0).mul_volume_ball_le_lintegral_of_circle_average) * (Real.log c - Real.log a)) (Real.log a)
    fun _ => by ring] at real
  obtain ⟨m₃, m₃'⟩ := abs_le.1 (abs_projection_le_of_bounded h.bounded_integral_filtration_at_three)
  obtain ⟨m₁, m₁'⟩ := abs_le.1 (abs_projection_le_of_bounded (h.int 1))
  simp only [Fin.castSucc_one] at m₁ m₁'
  have Υ : 0 ≤ Real.log c := Real.log_natCast_nonneg c
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have W : (R₀ - (E.z 1).mul_volume_ball_le_lintegral_of_circle_average) * (R₁ - (E.z 3).mul_volume_ball_le_lintegral_of_circle_average) - exists_eq_of_mixed_moments (E.z 3) R₁ ≤ 2 * R₀ * (2 * R₁) := by
    have := mul_le_mul (show R₀ - (E.z 1).mul_volume_ball_le_lintegral_of_circle_average ≤ 2 * R₀ by linarith) (show R₁ - (E.z 3).mul_volume_ball_le_lintegral_of_circle_average ≤ 2 * R₁ by linarith)
      (by linarith) (by positivity)
    linarith [mixed_moment_quantity_nonneg (z := E.z 3) (R := R₁)]
  have e₁ := mul_le_mul_of_nonneg_left W (sub_nonneg.2 low)
  have e₂ := mul_le_mul_of_nonneg_right (show Real.log c - Real.log b ≤ Real.log 2 by linarith)
    (show (0 : ℝ) ≤ 2 * R₀ * (2 * R₁) by positivity)
  have e₃ := mul_le_mul_of_nonneg_left (show R₁ - (E.z 3).mul_volume_ball_le_lintegral_of_circle_average ≤ 2 * R₁ by linarith)
    (show (0 : ℝ) ≤ 2 * E.arithmetic_compatibility_of_three_comparisons * Real.log 2 by positivity)
  have e₄ := mul_le_mul_of_nonneg_left (mixed_moment_le_twice_radius_sq (z := E.z 3) (R := R₁)) Υ
  have e₅ := mul_le_mul_of_nonneg_left
    (show (R₁ - (E.z 3).mul_volume_ball_le_lintegral_of_circle_average) * (R₁ - 1 - (E.z 3).mul_volume_ball_le_lintegral_of_circle_average) ≤ 4 * R₁ ^ 2 by nlinarith) Υ
  have arithmetic_compatibility_of_three_comparisons : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = 3 * R₀ + R₁ := by exact_mod_cast h.arithmetic_compatibility_of_three_comparisons
  rw [Fin.sum_univ_four]
  push_cast at real
  rw [arithmetic_compatibility_of_three_comparisons] at real e₃ ⊢
  linarith

end CoprimeSumHypotheses
end IntegralMatrices
end Ari_102
