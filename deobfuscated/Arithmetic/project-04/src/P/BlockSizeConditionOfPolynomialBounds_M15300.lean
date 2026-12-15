module
public import P.NumberFieldPolynomialHypothesis_M09399
public import P.PolynomialCoordinateEndomorphism_M93498
public import P.FieldExtensionCondition_M12133

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField

theorem block_size_condition_of_polynomial_bounds (h1 : number_field_polynomial_hypothesis_7) (h2 : polynomial_height_condition_8) (h3 : integral_polynomial_power_basis_expansion) (h4 : witt_embedding_product_norm_condition) (h5 : number_field_degree_condition_1) (abv_100 : arithmetic_coordinate_condition_1) :
    block_size_condition blockSize_1 := by
  classical
  refine ⟨square_le_block_size, ?_⟩
  intro d ι κ _ _ n s k J₀ Q hι hκ hd form_nonneg_of_mem hn hs hC
  intro F _ _ hF J z ρ u g τ γ M hJ₀ h_loc_10616 hz hρ hu hM h_loc_21204
  obtain ⟨θ, f, Δ, co, hT⟩ := h1 F d hF
  obtain ⟨Nf, h_loc_1758, h_le_2560, hNe⟩ := h2 F d θ f Δ co hT
  have h_lt_421 : (0 : ℝ) < (((Q + 1) * blockSize_1 k : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.mul_pos (Nat.succ_pos Q) (block_size_pos k))
  obtain ⟨ρ', h_loc_11599, h_loc_19504, h_loc_4956⟩ := h3 F d k θ f Δ co hT ι κ ρ (J / (((Q + 1) * blockSize_1 k : ℕ) : ℝ))
    (fun i => (hρ i).1) (fun i a => (le_div_iff₀' h_lt_421).2 ((hρ i).2.1 a))
  obtain ⟨p, hp, h_loc_1467, hpk, h_mem_816⟩ := h5 F d ι κ n s k J₀ Q θ f Δ co Nf ρ' J z ρ u g τ γ M hT hι hκ hd form_nonneg_of_mem hn hs
    h_loc_1758 h_le_2560 hNe h_loc_11599 h_loc_19504 h_loc_4956 hC hJ₀ h_loc_10616 hz hρ hu hM h_loc_21204
  have hΔ : ¬ (p : ℤ) ∣ Δ := fun h => h_loc_1467 (dvd_mul_of_dvd_right h M)
  obtain ⟨σ, hσ⟩ := h4 F d θ f Δ co hT p hΔ
  refine ⟨p, hp, σ, fun h => h_loc_1467 (dvd_mul_of_dvd_left h Δ),
    lt_of_le_of_lt (le_trans (Nat.le_self_pow two_ne_zero k) (square_le_block_size k)) hpk, hσ, ?_⟩
  exact abv_100 F d ι κ n s k θ f Δ co Nf ρ' z ρ u g τ γ p σ hT hd form_nonneg_of_mem hNe (fun i => (hρ i).1) h_loc_4956 hΔ hσ h_mem_816

theorem polynomial_system_of_cubic_bound (t0 : arithmetic_evaluation_bound_1) (t1 : field_extension_condition_9) (t2 : arithmetic_height_condition_6) (matrix_submodule_bound_combined : number_field_embedding_condition) (integral_base_of_positive_level : bounded_discriminant_condition)
    (n1 : polynomial_height_condition_8) (r1 : integral_polynomial_power_basis_expansion) (e0 : witt_norm_factorization_of_polynomial_condition) (e1 : simple_root_lifts_to_witt_vector) (a1 : number_field_degree_condition_1)
    (x0 : arithmetic_coordinates_of_polynomial_bounds) (x1 : coordinate_endomorphism_monomial_mem_weight_space) (deformed_anticommutator : number_field_polynomial_condition_18) (cubic_parameter_bound : arithmetic_polynomial_degree_condition_1) (delta_le_initial_mul_pow_two : map_null_le_of_span_compatibility) (differential_criterion_of_chordal_bounds : arithmetic_polynomial_system_condition) (index_le_threshold : map_associated_submodule_le_of_coeff_eq)
    (scaled_height_le_dyadic_bound : witt_coeff_coordinate_change_formula) (scaled_sq_le_base_constant : norm_polynomial_eq_product_condition) : block_size_condition blockSize_1 :=
  block_size_condition_of_polynomial_bounds (t0 t1 t2 matrix_submodule_bound_combined integral_base_of_positive_level) n1 r1 (e0 e1) a1 (x0 x1 deformed_anticommutator cubic_parameter_bound delta_le_initial_mul_pow_two differential_criterion_of_chordal_bounds index_le_threshold scaled_height_le_dyadic_bound scaled_sq_le_base_constant)

end w_arith
