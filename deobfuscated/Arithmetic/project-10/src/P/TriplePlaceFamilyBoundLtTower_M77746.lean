module
public import P.Bounded_M62184
public import P.PolynomialComplexityOfMatrixBound_M02071
public import P.ValuationCriterionOfPolynomialBounds_M03307
public import P.FgAdjoinAndIsTranscendenceBasis_M08033

@[expose] public section

namespace w_arith.exists_symplectic_action_with_shift.four_term_bounds
open w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.weighted_degree_descent

def auxiliary_degree_cutoff_1 (g : ℕ) : ℕ := 2 * g * g + 1
def polynomial_genus_bound (g : ℕ) : ℕ := g * (g * ((2 * g + g * g + 1) * auxiliary_degree_cutoff_1 g) + 1)
def kernel_vector_bound (exists_kernel_vector_detecting_rows : ℕ → ℕ → ℕ) (g : ℕ) : ℕ := exists_kernel_vector_detecting_rows (g * g) ((polynomial_genus_bound g + auxiliary_degree_cutoff_1 g) * g)
def polynomial_family_degree (g : ℕ) : ℕ := pullback_elimination_degree_bound g g (auxiliary_degree_cutoff_1 g) (polynomial_genus_bound g) + degree_weight_bound_1 g g (auxiliary_degree_cutoff_1 g) (polynomial_genus_bound g)
def polynomial_index_count (κ g : ℕ) : ℕ := finite_place_index_1 g g (auxiliary_degree_cutoff_1 g) (polynomial_genus_bound g) + polynomial_degree_bound_7 g g (auxiliary_degree_cutoff_1 g) (polynomial_genus_bound g) +
  polynomial_degree_parameter g g (auxiliary_degree_cutoff_1 g) (polynomial_genus_bound g) + g * polynomial_family_degree g + κ
def polynomial_system_bound (κ g m : ℕ) : ℕ :=
  substitution_degree_bound g κ (polynomial_family_degree g) (polynomial_index_count κ g) (m + 1) (factorial_add_self ((κ + 1) ^ g)) (polynomial_genus_bound g) +
    recursive_complexity_bound ((κ + 1) ^ g) (m + 1) + 3 * ((κ + 1) ^ g * (κ + 1) ^ g) + g * g + g + 3
def kernel_vector_bound_1 (exists_kernel_vector_detecting_rows : ℕ → ℕ → ℕ) (g m : ℕ) : ℕ := 4 * polynomial_system_bound (kernel_vector_bound exists_kernel_vector_detecting_rows g) g m ^ 2

theorem negligible_height_mono {ι : Type} {k Q Q' : ℕ} {J : ℝ} {F : MvPolynomial ι ℤ} (hQ : Q ≤ Q') (h : has_negligible_height k Q' J F) : has_negligible_height k Q J F :=
  ⟨h.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (PolynomialLogSize.arithmetic_product_nonneg _)).trans (h.2 a)⟩

theorem specialization_of_uniform_tuple_estimate (hRE : univariate_specialization_condition) (h_loc_22387 : polynomial_model_le_weight_filtration) (special_linear : filtered_congruence_after_clearing_denominators) (hSC : cleared_pull_mem_filtered_product)
    (h_loc_5202 : exists_homogeneous_filtered_witness) (h_mem_1968 : polynomial_interpolation_condition) (hT : GrowthDualityHypotheses) (hSM : logarithmic_field_height_error_bound) (h3 : null_membership_of_filtered_product_conditions) (h_arg_5862 : negligible_height_homogeneous_relation)
    (contains_special_linear_2 : polynomial_coordinate_hypothesis_1) (uniform_number_field_tuple_estimate : matrix_image_polynomial_specialization_condition) {exists_kernel_vector_detecting_rows : ℕ → ℕ → ℕ}
    (hE : ∀ S N S' N', S ≤ S' → N ≤ N' → homogeneous_witness_in_threshold_ideal S N (exists_kernel_vector_detecting_rows S' N')) : height_bound_composition (kernel_vector_bound exists_kernel_vector_detecting_rows) (kernel_vector_bound_1 exists_kernel_vector_detecting_rows) := by
  classical
  intro B hB α β σ φ _ _ _ _ _ n k g m hn hk hg
  have polynomial_family_relation_of_det_bound : n ≤ g := by omega
  have group_preserves_bilinear_form : k ≤ g := by omega
  have sg : Fintype.card σ ≤ g := by omega
  have h_le_707 : pullback_polynomial_size_bound (Fintype.card σ) n ≤ auxiliary_degree_cutoff_1 g := by
    have : n - 1 ≤ g := by omega
    unfold pullback_polynomial_size_bound auxiliary_degree_cutoff_1
    gcongr
  generalize hθ : pullback_polynomial_size_bound (Fintype.card σ) n = θ at h_le_707
  have integral_projection_criterion : k * (k * ((2 * k + n * k + 1) * θ) + 1) ≤ polynomial_genus_bound g := by
    unfold polynomial_genus_bound
    gcongr
  have hA := polynomial_bound_of_specialization hRE h_loc_22387 special_linear hSC h_loc_5202 h_mem_1968 hT (Fintype.card σ) n k (k * (k * ((2 * k + n * k + 1) * θ) + 1))
    (kernel_vector_bound exists_kernel_vector_detecting_rows g) hn (hE _ _ _ _ (Nat.mul_le_mul sg (by omega)) (by rw [hθ]; gcongr))
  rw [hθ] at hA
  simp only [kernel_vector_bound_1]
  generalize kernel_vector_bound exists_kernel_vector_detecting_rows g = κ at hA ⊢
  have := finite_polynomial_variable_index σ κ
  let : Fintype (polynomial_variable_index_1 σ κ) := Fintype.ofFinite _
  have scaled_observable_family : Fintype.card (polynomial_variable_index_1 σ κ) ≤ (κ + 1) ^ g := (card_polynomial_variable_index_le σ κ).trans (Nat.pow_le_pow_right κ.succ_pos sg)
  have h_loc_9539 := Nat.mul_le_mul scaled_observable_family scaled_observable_family
  have cM' := scaled_observable_family.trans (Nat.le_mul_self _)
  have h_loc_18274 := Nat.mul_le_mul group_preserves_bilinear_form (by omega : Fintype.card α ≤ g)
  obtain ⟨weighted_coefficient_identity_1, det_ne_zero_1⟩ : ∃ weighted_coefficient_identity_1, weighted_coefficient_identity_1 = polynomial_system_bound κ g m := ⟨_, rfl⟩
  rw [← det_ne_zero_1]
  rw [polynomial_system_bound] at det_ne_zero_1
  have sq : 2 * weighted_coefficient_identity_1 ≤ 4 * weighted_coefficient_identity_1 ^ 2 := by nlinarith
  have hC := hB (FilteredNilpotentSystem α β σ κ) (CanonicalAnticommutationRelations β σ κ) (Option φ) n 3 (4 * weighted_coefficient_identity_1 ^ 2)
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
    (by rw [Fintype.card_option]; omega) hn (by omega) (by omega)
  have hM := finite_index_criterion_9 hT h3 h_arg_5862 contains_special_linear_2 uniform_number_field_tuple_estimate α β σ φ n k _ κ _ _ (m + 1) _ _ weighted_coefficient_identity_1 _ _ hn hk m.succ_pos hA
    (polynomial_complexity_of_matrix_bound hSM σ κ (m + 1) k _ m.succ_pos scaled_observable_family) (differential_polynomial_bound_1 (by omega) hC) (by
      generalize k * (k * ((2 * k + n * k + 1) * θ) + 1) = a at integral_projection_criterion
      have eg : pullback_elimination_degree_bound n k θ a + degree_weight_bound_1 n k θ a ≤ polynomial_family_degree g := by
        unfold polynomial_family_degree pullback_elimination_degree_bound degree_weight_bound_1
        gcongr
      generalize pullback_elimination_degree_bound n k θ a + degree_weight_bound_1 n k θ a = E at eg
      have dg : finite_place_index_1 n k θ a + polynomial_degree_bound_7 n k θ a + polynomial_degree_parameter n k θ a + k * E + κ ≤ polynomial_index_count κ g := by
        unfold polynomial_index_count finite_place_index_1 polynomial_degree_bound_7 polynomial_degree_parameter
        gcongr
      refine le_trans ?_ (show substitution_degree_bound g κ (polynomial_family_degree g) (polynomial_index_count κ g) (m + 1) (factorial_add_self ((κ + 1) ^ g)) (polynomial_genus_bound g) ≤ weighted_coefficient_identity_1
        by omega)
      unfold substitution_degree_bound
      gcongr)
  generalize B (4 * weighted_coefficient_identity_1 ^ 2) = T at hM ⊢
  have exi_138 : T * 5 ≤ T * (4 * weighted_coefficient_identity_1 ^ 2) := Nat.mul_le_mul_left T (by omega)
  have hQ : 2 * T + 1 ≤ (T + 1) * (4 * weighted_coefficient_identity_1 ^ 2) := by rw [add_mul]; omega
  intro J z den num e u τ γ M h1 h2 h4 h5 abv_100 h7 h_loc_9582 h_loc_102 hlo_156 h_loc_5274 h12 h13 h_le_3817 h_lt_190
  obtain ⟨H, H0, bounded_field_representation, finite_place_sum, lattice_hermite_polynomial⟩ := hM J z den num e u τ γ M (le_trans (Nat.cast_le.2 (by rw [add_mul]; omega)) h1) h2 h4
    (negligible_height_mono hQ h5) (fun l => negligible_height_mono hQ (abv_100 l)) h7 h_loc_9582 h_loc_102 hlo_156 h_loc_5274 h12 h13 h_le_3817 h_lt_190
  exact ⟨H, H0, bounded_field_representation, negligible_height_mono m.le_succ finite_place_sum, lattice_hermite_polynomial⟩

def triple_place_family_bound_lt_tower (g : ℕ) : ℕ := period_growth_bound_1 g g (PrimePolynomialFamily.bound g g g) g g g g
def genus_degree_bound_1 (g : ℕ) : ℕ := triple_place_family_bound_lt_tower g * (g + 3) + 2 * g * g ^ 2 + (g + 1) * g + 8 * g + 4

theorem dedekind_bound_of_uniform_tuple_estimate (hT : GrowthDualityHypotheses) (h_loc_122 : arithmetic_parameters_of_finite_height) (h_loc_18302 : polynomial_coordinate_conclusion) (h_le_1859 : witt_weight_filtration_membership) (hCD : multivariate_polynomial_condition_1) (h_arg_318 : ParameterFamilyControl)
    (hPR : polynomial_evaluation_condition_5) (h_loc_5647 : matrix_image_polynomial_specialization_condition) : size_growth_condition genus_degree_bound_1 := by
  classical
  intro exists_integral_lift_of_integer intertwining_operator_comparison hM σ ν ζ φ _ _ _ _ n k g m hn hk hg
  have polynomial_family_relation_of_det_bound : n ≤ g := by omega
  have group_preserves_bilinear_form : k ≤ g := by omega
  have c1 : Fintype.card σ ≤ g := by omega
  have c2 : Fintype.card ν ≤ g := by omega
  have curve_point_vanishing_of_fiber_hypotheses : Fintype.card ζ ≤ g := by omega
  have integer_ring_criterion_of_saturation : Fintype.card φ ≤ g := by omega
  have pos : 0 < triple_place_family_bound_lt_tower g := Nat.succ_pos _
  have p1 : (Fintype.card φ + 1) * Fintype.card ζ ≤ (g + 1) * g := by gcongr
  have p2 : 2 * n * k ^ 2 ≤ 2 * g * g ^ 2 := by gcongr
  have projection_eq_of_bracket_eq_zero : triple_place_family_bound_lt_tower g * (Fintype.card σ + Fintype.card ν + Fintype.card ζ + Fintype.card φ + 2) + triple_place_family_bound_lt_tower g ≤
      triple_place_family_bound_lt_tower g * (g + 3) := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have hP := h_loc_122 h_loc_18302 h_le_1859 hCD h_arg_318 hPR h_loc_5647 σ ν ζ φ n k _ (triple_place_family_bound_lt_tower g) _ m _ _ hn hk
    (fun _ _ D b bi Q₀ R => PrimePolynomialFamily.positive_degree_polynomial_family hT h_loc_18302 hn hk D b bi Q₀ R)
    (hM (IndependentTriple σ ν φ) (linear_transform_condition ζ φ) (Option σ) φ n (triple_place_family_bound_lt_tower g) (genus_degree_bound_1 g) m hn pos (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, genus_degree_bound_1]
      omega))
    (by
      unfold triple_place_family_bound_lt_tower period_growth_bound_1 PrimePolynomialFamily.bound
      gcongr)
  simp only [comparison_size_bound, Function.comp]
  generalize intertwining_operator_comparison (genus_degree_bound_1 g) m = T at hP ⊢
  obtain ⟨S, hS⟩ : ∃ S, S = genus_degree_bound_1 g := ⟨_, rfl⟩
  rw [← hS] at hP ⊢
  rw [genus_degree_bound_1] at hS
  have exi_138 : T * 4 ≤ T * S := Nat.mul_le_mul_left T (by omega)
  have hQ : 3 * T + 2 * n * k ^ 2 + 1 ≤ (T + 1) * S := by rw [add_mul]; omega
  intro J t D b bi cls M h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582
  exact hP J t D b bi cls M (le_trans (Nat.cast_le.2 (by rw [add_mul]; omega)) h1) h2 (negligible_height_mono hQ h3)
    (fun f w => negligible_height_mono hQ (h4 f w)) h5 abv_100 h7 fun w =>
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (Real.log_nonneg (le_max_left _ _))).trans (h_loc_9582 w)

end w_arith.exists_symplectic_action_with_shift.four_term_bounds
