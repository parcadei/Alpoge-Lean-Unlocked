module
public import P.PolynomialCutoff_M19553
public import P.PolynomialDegreeConditionHolds_M83496
public import P.ContinuousPolynomialBound_M10795

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.RealPolynomialCoordinates

theorem polynomial_degree_of_matrix_bound {c : ℕ → ℝ} (h : polynomial_constant_bound_1 c) :
    mv_polynomial_degree_condition_6 := fun g => ⟨c g, h g⟩

theorem polynomial_condition_of_continuity {c : ℕ → ℝ} (h : continuous_polynomial_bound_1 c) : multivariate_polynomial_condition_70 :=
  fun g => ⟨c g, h g⟩

theorem finite_matrix_bound_reduction {M₁ : ℕ → ℝ → ℕ}
    (h : polynomial_threshold_condition_1 M₁) : polynomial_interpolation_hypothesis :=
  fun g c hc => ⟨M₁ g c, h g c hc⟩

theorem polynomial_relation_of_matrix_bound {L : ℕ → ℕ} (h : exists_frame_nonzero_divergence_at_multiples L) :
    mv_polynomial_relation_condition_1 := fun g => ⟨L g, h g⟩

theorem multivariate_relation_of_finset_matrix_bound {M₁ : ℕ → ℝ → ℕ} (h : polynomial_count_bound_1 M₁) :
    multivariate_polynomial_relation_14 := fun g c hc => ⟨M₁ g c, h g c hc⟩

theorem polynomial_relation_of_finset_bound {L : ℕ → ℕ} (h : sequence_growth_condition_1 L) :
    mem_derivation_locus_of_rank_condition := fun g => ⟨L g, h g⟩

theorem polynomial_chart_of_finset_bound {L : ℕ → ℕ} (h : derivation_locus_level_cutoff L) : polynomial_chart_condition_1 :=
  fun g => ⟨L g, h g⟩

theorem polynomial_evaluation_of_finset_bound {L : ℕ → ℕ} (h : degree_bound_condition_2 L) :
    polynomial_evaluation_condition_16 := fun g => ⟨L g, h g⟩

theorem auxiliary_relation_of_finset_bound {L : ℕ → ℕ} (h : length_bound_condition L) :
    theta_frame_locus_of_rank_witness := fun g => ⟨L g, h g⟩

theorem continuous_integral_of_polynomial_bound {L : ℕ → ℕ} (h : scaled_theta_realization_condition L) :
    generic_period_frame_parametrization := fun g => ⟨L g, h g⟩

theorem polynomial_family_of_complex_matrix_bound {K : ℕ → ℝ → ℝ} (h : shifted_gaussian_tail_cutoff K) :
    shifted_gaussian_lattice_sum_tail_bound := fun g c hc => ⟨K g c, h g c hc⟩

theorem polynomial_system_of_matrix_bound {N₀ : ℕ → ℝ → ℕ} (h : initial_threshold_condition N₀) :
    theta_mem_span_of_large_levels_1 := fun g c hc => ⟨N₀ g c, h g c hc⟩

theorem polynomial_family_bound_of_matrix_bound {N₀ : ℕ → ℕ} (h : uniform_polynomial_threshold N₀) :
    theta_mem_span_of_large_levels := fun g => ⟨N₀ g, h g⟩

def genus_real_bound (g : ℕ) : ℝ :=
  min (genus_growth_bound_1 genus_bound_constant g) (1 / 2)

def twice_clamped_degree_threshold (g : ℕ) : ℕ :=
  2 * max (polynomial_degree_threshold g (genus_real_bound g)) 1

def genus_bound (g : ℕ) : ℕ :=
  2 * max (polynomial_cutoff g (genus_real_bound g)) 1

def cone_degree_bound (g : ℕ) : ℕ :=
  twice_clamped_degree_threshold g * genus_bound g

def cone_dimension_bound (g : ℕ) : ℕ :=
  max (⌈2 * polynomial_bound_constant_2 g (genus_real_bound g)⌉₊ + 1) 1

theorem continuous_polynomial_of_genus_bound (hH : genus_bound_constant_polynomial_bound) (hM : genus_growth_preserves_polynomial_bound)
    (hS : continuous_polynomial_bound_of_representation) : continuous_polynomial_bound_1 genus_real_bound :=
  hS _ matrix_group_condition_holds (hM _ hH) complex_matrix_property_1

theorem matrix_condition_of_real_coordinates (hH : genus_bound_constant_polynomial_bound)
    (hM : genus_growth_preserves_polynomial_bound) (hS : continuous_polynomial_bound_of_representation)
    (hR : polynomial_uniformity) (hF : global_frame_nonvanishing_reduction) :
    exists_frame_nonzero_divergence_at_multiples twice_clamped_degree_threshold :=
  hF genus_real_bound polynomial_degree_threshold matrix_group_condition_holds
    (continuous_polynomial_of_genus_bound hH hM hS) hR
    (weighted_polynomial_condition_holds matrix_group_condition_holds
      (matrix_polynomial_theorem matrix_group_condition_holds theta_lattice_summand_transformation_law
        differential_submodule_criterion continuous_matrix_spec) polynomial_relation_condition_holds_15)

theorem finite_bound_of_polynomial_estimates (hH : genus_bound_constant_polynomial_bound)
    (hM : genus_growth_preserves_polynomial_bound) (hS : continuous_polynomial_bound_of_representation) (hD : theta_decay_at_explicit_cutoff)
    (hC : theta_image_closure_reduction) : sequence_growth_condition_1 genus_bound :=
  hC genus_real_bound polynomial_cutoff matrix_group_condition_holds (continuous_polynomial_of_genus_bound hH hM hS)
    (matrix_polynomial_theorem matrix_group_condition_holds theta_lattice_summand_transformation_law
      differential_submodule_criterion continuous_matrix_spec) polynomial_relation_condition_holds_15 hD

theorem chart_bound_of_polynomial_conditions (h_loc_10579 : polynomial_relation_elimination_condition) (hH : genus_bound_constant_polynomial_bound)
    (hM : genus_growth_preserves_polynomial_bound) (hS : continuous_polynomial_bound_of_representation)
    (hR : polynomial_uniformity) (hF : global_frame_nonvanishing_reduction)
    (hD : theta_decay_at_explicit_cutoff) (hC : theta_image_closure_reduction) (hI : polynomial_degree_bound_of_product_scales) :
    derivation_locus_level_cutoff cone_degree_bound :=
  hI _ _ (polynomial_differential_bound polynomial_relation_condition_holds_15) h_loc_10579
    (matrix_condition_of_real_coordinates hH hM hS hR hF) polynomial_relation_condition_holds_15
    (finite_bound_of_polynomial_estimates hH hM hS hD hC) polynomial_normalization_property
    continuous_integral_polynomial_condition
    (differential_continuity_criterion_holds polynomial_estimate differentiability_property)
    continuous_differential_condition_holds

theorem matrix_bound_of_polynomial_conditions (hH : genus_bound_constant_polynomial_bound) (hM : genus_growth_preserves_polynomial_bound)
    (hS : continuous_polynomial_bound_of_representation) (hK : polynomial_bound_condition_11)
    (hP : initial_threshold_of_polynomial_size_bound) (hT : polynomial_estimate_condition_1) :
    uniform_polynomial_threshold cone_dimension_bound :=
  hT genus_real_bound _ matrix_group_condition_holds (continuous_polynomial_of_genus_bound hH hM hS)
    (hP _ theta_lattice_summand_transformation_law differential_submodule_criterion polynomial_specialization_condition_holds_7 hK)
    theta_transformation_law_iff_siegel_transform

end w_arith.AbelianHeights_1.RealPolynomialCoordinates
