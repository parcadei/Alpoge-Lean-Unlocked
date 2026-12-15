import P.FiniteSetWithZeroAndFinset_M61851
import P.ReductionAndAtlasHypotheses_M18148
import P.RankOneRootRelations_M83664
import P.ArithmeticGrowthOfAuxiliaryBounds_M40018

noncomputable section

open MvPolynomial estimate_le_of_index_le.ConvexCoordinateChart SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1

namespace ProjectiveVarieties_1.E

abbrev PolynomialExpressionBound (Γ : BoundedCoefficientFamily) (Z : Γ.α → Set ℂ) : Prop := RationalBoxApproximation Γ fun a => {u : Unit → ℂ | u () ∈ Z a}

abbrev InseparableResidueComparison (Γ : BoundedCoefficientFamily) {J V : Γ.α → Type} [∀ a, period_endomorphism_algebra (J a)] [∀ a, period_endomorphism_algebra (V a)] (G : ∀ a, J a → MvPolynomial (V a) ℂ) : Prop :=
  complex_coordinate_families_condition (Γ.reindex_sigma_of_admissible J) fun z => G z.1 z.2

def bounded_product_principle (Φ : ∀ (Γ : BoundedCoefficientFamily) (J : Γ.α → Type) [∀ a, period_endomorphism_algebra (J a)] [∀ a, Fintype (J a)] (N : Γ.α → ℕ)
    (_ : ∀ a, J a → is_polynomial_map (N a) ℂ), Prop) : Prop := derivation_tower_condition_1 fun Γ J _ _ => ∀ N G, GeometricallyPrimeLinearPresentation Γ N → InseparableResidueComparison Γ G → Φ Γ J N G

def mv_polynomial_relation_hypothesis : Prop := (derivation_tower_condition_1 fun Γ V _ _ => (∀ y : ∀ a, V a → ℂ, complex_coordinate_condition Γ y → PolynomialExpressionBound Γ fun a => exists_uniform_residue_bound (y a)) ∧
    ∀ Z (q : ∀ a, MvPolynomial (V a) ℂ) b, PolynomialExpressionBound Γ Z → complex_coordinate_families_condition Γ q → GeometricallyPrimeLinearPresentation Γ b → (DefinableFormula Γ fun a => ∀ α, (q a).coeff α ∈ Z a) ∧
      (DefinableFormula Γ fun a => GeneratedFunctionAlgebra (Z a) (b a) (q a)) ∧ (DefinableFormula Γ fun a => (q a).IsHomogeneous (b a)) ∧ DefinableFormula Γ fun a => q a = 0) ∧
  (bounded_product_principle fun Γ _ _ _ _ H => ∀ Z b f, PolynomialExpressionBound Γ Z → GeometricallyPrimeLinearPresentation Γ b → complex_coordinate_families_condition Γ f → DefinableFormula Γ fun a => point_lies_in_open (Z a) (b a) (H a) (f a)) ∧
  derivation_tower_condition_1 fun Γ J _ _ => ∀ (N b : Γ.α → ℕ) (P : ∀ a, (J a → is_polynomial_map (N a) ℂ) → Prop), GeometricallyPrimeLinearPresentation Γ N → GeometricallyPrimeLinearPresentation Γ b →
    (∀ Δ σ (q : ∀ z, J (σ z) → is_polynomial_map (N (σ z)) ℂ), DifferentialLieComparison Γ Δ σ → InseparableResidueComparison Δ q → DefinableFormula Δ fun z => P (σ z) (q z)) →
      DefinableFormula Γ fun a => ∃ q, (∀ j, (q j).totalDegree ≤ b a) ∧ P a q

def mv_polynomial_data_condition : Prop := (derivation_tower_condition_1 fun Γ V _ _ => (∀ i : ∀ a, V a, IsHypersurfacePresentation Γ i → complex_coordinate_families_condition Γ fun a => X (i a)) ∧
    (∀ t, IsTerm Γ t → complex_coordinate_families_condition Γ fun a => (C (t a) : MvPolynomial (V a) ℂ)) ∧ (∀ f g : ∀ a, MvPolynomial (V a) ℂ, complex_coordinate_families_condition Γ f → complex_coordinate_families_condition Γ g →
      (complex_coordinate_families_condition Γ fun a => f a + g a) ∧ (complex_coordinate_families_condition Γ fun a => f a * g a) ∧ (complex_coordinate_families_condition Γ fun a => f a - g a) ∧
        (∀ k, GeometricallyPrimeLinearPresentation Γ k → complex_coordinate_families_condition Γ fun a => f a ^ k a) ∧ ∀ x, complex_coordinate_condition Γ x → IsTerm Γ fun a => eval (x a) (f a)) ∧
    (∀ (p : Γ.α → ℕ) (M : ∀ a, Fin (p a) × Fin (p a) → MvPolynomial (V a) ℂ), GeometricallyPrimeLinearPresentation Γ p → InseparableResidueComparison Γ M →
      complex_coordinate_families_condition Γ fun a => (Matrix.of fun i j => M a (i, j)).det) ∧
    ∀ (J : Γ.α → Type) [∀ a, period_endomorphism_algebra (J a)] [∀ a, Fintype (J a)] (G : ∀ a, J a → MvPolynomial (V a) ℂ), SelfAdjointLieProjection Γ J → InseparableResidueComparison Γ G →
      (complex_coordinate_families_condition Γ fun a => ∑ j, G a j) ∧ (complex_coordinate_families_condition Γ fun a => ∏ j, G a j) ∧ (∀ f, complex_coordinate_families_condition Γ f → complex_coordinate_families_condition Γ fun a => aeval (G a) (f a)) ∧
      ∀ (J' : Γ.α → Type) [∀ a, period_endomorphism_algebra (J' a)] (G' : ∀ a, J' a → MvPolynomial (V a) ℂ), InseparableResidueComparison Γ G' →
        InseparableResidueComparison Γ fun a => Sum.elim (G a) (G' a)) ∧
  bounded_product_principle fun Γ _ _ _ _ G => (RationalBoxApproximation Γ fun a => {x | WittCoordinateLift (G a) x}) ∧ ∀ c, GeometricallyPrimeLinearPresentation Γ c → InseparableResidueComparison Γ fun a => exists_character_of_lie_compatibility (c a) (G a)

def lattice_condition : Prop := ∀ (Γ : BoundedCoefficientFamily) (s N : Γ.α → ℕ), GeometricallyPrimeLinearPresentation Γ s → GeometricallyPrimeLinearPresentation Γ N →
  (∀ G : ∀ a, Fin (s a + 1) → is_polynomial_map (N a) ℂ, InseparableResidueComparison Γ G → complex_coordinate_families_condition Γ fun a => analytic_germ_comparison_1 (G a)) ∧ ∀ F : ∀ a, matrix_coordinate_polynomial (s a) (N a) ℂ, complex_coordinate_families_condition Γ F →
    (∀ g : ∀ a, Matrix (Fin (N a)) (Fin (N a)) ℂ, (complex_coordinate_condition Γ fun a (u : Fin (N a) × Fin (N a)) => g a u.1 u.2) →
      (complex_coordinate_families_condition Γ fun a => matrix_action_on_polynomial (g a) (F a)) ∧ complex_coordinate_families_condition Γ fun a => transform_matrix_polynomial (g a) (F a)) ∧
    (∀ z, complex_coordinate_condition Γ z → complex_coordinate_families_condition Γ fun a => slice_intersection_dimension_bound (F a) (z a)) ∧ DefinableFormula Γ fun a => ∀ Y, transform_matrix_polynomial Y (F a) = 0 → Y = 0

def polynomial_degree_condition_8 : Prop := bounded_product_principle fun Γ _ _ _ _ G => ∀ n a b e, GeometricallyPrimeLinearPresentation Γ n → GeometricallyPrimeLinearPresentation Γ a → GeometricallyPrimeLinearPresentation Γ b → GeometricallyPrimeLinearPresentation Γ e →
  DefinableFormula Γ fun z => polynomial_map_bounds (n z) (a z) (b z) (e z) (G z)

def definable_polynomial_family_and_degree_bounds : Prop := bounded_product_principle fun Γ _ _ _ _ G => ∀ c d e, GeometricallyPrimeLinearPresentation Γ c → GeometricallyPrimeLinearPresentation Γ d → GeometricallyPrimeLinearPresentation Γ e →
  (DefinableFormula Γ fun z => bounded_polynomial_map_family (c z) (d z) (e z) (G z)) ∧ DefinableFormula Γ fun z => polynomial_map_degree_bounds (d z) (e z) (G z)

def polynomial_degree_hypothesis_4 : Prop := bounded_product_principle fun Γ _ _ _ _ G => ∀ Z n a b e e', PolynomialExpressionBound Γ Z → GeometricallyPrimeLinearPresentation Γ n → GeometricallyPrimeLinearPresentation Γ a → GeometricallyPrimeLinearPresentation Γ b → GeometricallyPrimeLinearPresentation Γ e → GeometricallyPrimeLinearPresentation Γ e' →
  DefinableFormula Γ fun z => ∃ γ, witt_lift_polynomial_map_filtration_condition (Z z) (n z) (a z) (b z) (e z) (e' z) (G z) γ

def definable_valuation_tuple_condition : Prop := derivation_tower_condition_1 fun Γ ι _ _ => ∀ (E b p : Γ.α → ℕ) (y : ∀ a, ι a → ℂ) (τ : ∀ a, Fin (p a) → ℂ), GeometricallyPrimeLinearPresentation Γ E →
  GeometricallyPrimeLinearPresentation Γ b → GeometricallyPrimeLinearPresentation Γ p → complex_coordinate_condition Γ y → complex_coordinate_condition Γ τ → DefinableFormula Γ fun a => has_bounded_period_chart_presentation (E a) (b a) (y a) (τ a)

def valuation_derivation_principle (Φ : ∀ (Γ : BoundedCoefficientFamily) (_ : Γ.α → ModularDivisibilityData) (_ : Γ.α → ℕ), Prop) : Prop := ∀ (Γ : BoundedCoefficientFamily) (D : Γ.α → ModularDivisibilityData) (k : Γ.α → ℕ),
  (GeometricallyPrimeLinearPresentation Γ fun z => (D z).s) → (GeometricallyPrimeLinearPresentation Γ fun z => (D z).N) → (GeometricallyPrimeLinearPresentation Γ fun z => (D z).n) → (GeometricallyPrimeLinearPresentation Γ fun z => (D z).d) →
  (GeometricallyPrimeLinearPresentation Γ fun z => (D z).a) → (GeometricallyPrimeLinearPresentation Γ fun z => (D z).b) → (GeometricallyPrimeLinearPresentation Γ fun z => (D z).e) → (GeometricallyPrimeLinearPresentation Γ fun z => (D z).T) → GeometricallyPrimeLinearPresentation Γ k →
  (InseparableResidueComparison Γ fun z => (D z).G) → (complex_coordinate_condition Γ fun z => (D z).y) →
  (complex_coordinate_condition Γ fun z (u : Fin (D z).N × Fin (D z).N) => (D z).g u.1 u.2) → Φ Γ D k

def modular_divisibility_predicate_condition (P : ModularDivisibilityData → ℕ → ℕ → Prop) : Prop := valuation_derivation_principle fun Γ D k => ∀ E, GeometricallyPrimeLinearPresentation Γ E → DefinableFormula Γ fun z => P (D z) (k z) (E z)

def translated_threshold_family_definable : Prop := valuation_derivation_principle fun Γ D k => DefinableFormula Γ fun z => (D z).TranslatedThresholdFamily (k z)

def definable_coordinate_polynomial_bound : Prop := valuation_derivation_principle fun Γ D k => DefinableFormula Γ fun z => coordinate_polynomial_bound (exists_uniform_residue_bound (D z).y) (k z) (D z).e (analytic_germ_comparison_1 (D z).G)

def definable_translated_frame : Prop := valuation_derivation_principle fun Γ D k => ∀ (p : Γ.α → ℕ) (τ : ∀ z, Fin (p z) → ℂ), GeometricallyPrimeLinearPresentation Γ p → complex_coordinate_condition Γ τ →
  DefinableFormula Γ fun z => TranslatedFrame (k z) (analytic_germ_comparison_1 (D z).G) (D z).y (τ z)

def polynomial_degree_condition : Prop := ∀ P, modular_divisibility_predicate_condition P → MonotoneChainCompleteness P → has_primitive_code P

def polynomial_coefficient_condition_2 : Prop := (∀ a, 0 < a → rational_matrix_bound a 0) ∧ chart_compatibility_of_local_smoothness ∧ ProjectiveVarieties_1.PointSubgroupData ∧ eventually_bounded_parameters_uniformly

structure EffectiveHeightTransferHypotheses : Prop where
  primitive_recursive : primrec_computable_arithmetic_closure
  polynomial_family_condition_14 : dedekind_arithmetic_condition_11
  sized : Sized_1
  transfer : HeightTransfer_1
  finite_abs_value_condition : ideal_arithmetic_condition_1
  finite_valuation_condition_30 : eventual_polynomial_bounds_of_valuation_test
  log_exp_condition : dedekind_domain_arithmetic_condition_2
  pow_mem_span_of_homogeneous : uniform_variable_power_mem_homogeneous_span
  number_field_condition_9 : polynomial_size_bound_of_parametric_data
  group_norm_condition : lattice_basis_coordinate_bound
  number_field_valuation_2 : galois_matrix_descent_entry_bounds
  height_one_condition_1 : simultaneous_local_matrix_approximation
  number_field_finset_hypothesis : bounded_log_height_finset_cover

structure EffectiveLevelHypotheses : Prop extends NormalLevelSubgroup where
  log : polynomial_relation_condition_18
  chart_primitive_recursive : computable_uniform_bound_condition
  more : laurent_arithmetic_geometry_condition
  polynomial_composition_condition : parametric_polynomial_definability
  multivariate_polynomial_condition_50 : local_period_chart_definability
  finite_index_condition_11 : auxiliary_polynomial_bounds_definable
  nat_identity : definable_bounded_parameter_condition

structure ConductorLevelReduction : Prop where
  ideal_field_condition_2 : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → homogeneous_linear_nonvanishing_condition
  core_result : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → derivation_det_mul_integral_mem_adjoin
  conductor : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → homogeneous_linear_nonvanishing_condition → derivation_det_mul_integral_mem_adjoin → SzpiroConjectureSharp_1
  level : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → SzpiroConjectureSharp_1 → IterateUpperBound
  is_smooth_iff : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → intermediate_field_valuation_extension_condition_3
  ring_algebra_condition : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → degree_bounds_iff_direction_ideal_and_span
  intermediate_valuation_condition_42 : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → witt_lift_valuation_extension_condition
  polynomial_relation_11 : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → Irred_1 → IterateUpperBound → intermediate_field_valuation_extension_condition_3 → degree_bounds_iff_direction_ideal_and_span → witt_lift_valuation_extension_condition → cone_transform_iff_weighted_fiber_estimates
  finite_field_condition_11 : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → homogeneous_linear_nonvanishing_condition → intermediate_field_valuation_condition_11
  finset_condition_3 : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → field_valuation_estimate
  algebra_extension_condition_2 : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → bounded_polynomial_family_lift
  ideal_index_condition_3 : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → eventual_polynomial_filtration_base_change
  auxiliary_polynomial_condition_5 : EffectiveLevelHypotheses → mv_polynomial_relation_hypothesis
  polynomial_family_condition_6 : EffectiveLevelHypotheses → mv_polynomial_data_condition
  polynomial_evaluation_2 : EffectiveLevelHypotheses → mv_polynomial_data_condition → lattice_condition
  polynomial_expansion : EffectiveLevelHypotheses → mv_polynomial_relation_hypothesis → mv_polynomial_data_condition → polynomial_degree_condition_8
  multivariate_polynomial_condition_23 : EffectiveLevelHypotheses → mv_polynomial_relation_hypothesis → mv_polynomial_data_condition → definable_polynomial_family_and_degree_bounds
  polynomial_degree_bound_28 : EffectiveLevelHypotheses → mv_polynomial_relation_hypothesis → mv_polynomial_data_condition → lattice_condition → polynomial_degree_condition_8 → definable_polynomial_family_and_degree_bounds → translated_threshold_family_definable
  polynomial_coefficient_bound_7 : EffectiveLevelHypotheses → mv_polynomial_relation_hypothesis → mv_polynomial_data_condition → lattice_condition → definable_coordinate_polynomial_bound
  polynomial_substitution_1 : EffectiveLevelHypotheses → mv_polynomial_relation_hypothesis → mv_polynomial_data_condition → polynomial_degree_hypothesis_4
  polynomial_factorization_1 : EffectiveLevelHypotheses → mv_polynomial_relation_hypothesis → mv_polynomial_data_condition → lattice_condition → definable_translated_frame
  finite_type_index_eq : EffectiveLevelHypotheses → definable_valuation_tuple_condition
  search : EffectiveLevelHypotheses → polynomial_degree_condition
  polynomial_divisibility : EffectiveLevelHypotheses → mv_polynomial_relation_hypothesis → mv_polynomial_data_condition → lattice_condition → modular_divisibility_predicate_condition modular_divisibility_condition_1
  polynomial_vanishing_2 : EffectiveLevelHypotheses → mv_polynomial_relation_hypothesis → mv_polynomial_data_condition → translated_threshold_family_definable → polynomial_degree_hypothesis_4 → modular_divisibility_predicate_condition modular_divisibility_pair_condition
  nat_identity : EffectiveLevelHypotheses → translated_threshold_family_definable → definable_coordinate_polynomial_bound → definable_translated_frame → modular_divisibility_predicate_condition modular_divisibility_condition ∧ (definable_valuation_tuple_condition → modular_divisibility_predicate_condition modular_divisibility_bound_1)
  computability_condition_14 : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → number_field_ideal_hypothesis_1
  intermediate_field_valuation_eq : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → bombieri_lang_height_hypothesis → dedekind_prime_ideal_condition_1
  field_index_eq : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → dedekind_divisibility_condition
  computation_eq : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → number_field_integrality_condition_40
  number_field_condition_3 : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → log_height_bound_of_bounded_family_relation
  determinant_identity : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → MonotoneChainCompleteness modular_divisibility_condition_1
  polynomial_integrality_1 : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → cone_transform_iff_weighted_fiber_estimates → eventual_polynomial_filtration_base_change → MonotoneChainCompleteness modular_divisibility_pair_condition
  intermediate_field_valuation_aux_eq : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → cone_transform_iff_weighted_fiber_estimates → field_valuation_estimate → polynomial_coefficient_condition_2 → MonotoneChainCompleteness modular_divisibility_condition
  polynomial_result_eq : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → cone_transform_iff_weighted_fiber_estimates → field_valuation_estimate → dedekind_prime_ideal_condition_1 → dedekind_divisibility_condition → local_expansion_over_valuation_subrings → MonotoneChainCompleteness modular_divisibility_bound_1
  number_field_ideal_condition_5 : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → dedekind_valuation_hypothesis_1
  number_field_matrix_condition_14 : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → dedekind_valuation_hypothesis_1 → right_inverse_with_bounded_entries
  eq_zero_of_grid_vanishing : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → FiniteSetWithZeroAndFinset
  number_field_valuation_1 : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → intermediate_field_valuation_condition_11 → right_inverse_with_bounded_entries → FiniteSetWithZeroAndFinset → dedekind_domain_condition
  computability : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → matrix_polynomial_height_from_uniform_data
  initial_identity_eq : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → cone_transform_iff_weighted_fiber_estimates → dedekind_domain_condition → matrix_polynomial_height_from_uniform_data → primitive_recursive_relation_height_bound → has_primitive_code modular_divisibility_condition → ideal_arithmetic_condition
  derived_identity_eq : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → number_field_ideal_hypothesis_1 → cone_transform_iff_weighted_fiber_estimates → dedekind_domain_condition → matrix_polynomial_height_from_uniform_data → dedekind_divisibility_condition → finite_ball_dedekind_arithmetic_condition → has_primitive_code modular_divisibility_bound_1 → matrix_height_bound_of_power_majorant
  nat_computability : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → matrix_annihilator_diagonal_nilpotent_split → dedekind_extension_hypothesis_3
  finset_bound : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → mem_span_iff_map_mem_and_homogeneous → dedekind_extension_hypothesis_3 → arithmetic_extension_condition_7
  computable_construction_1 : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → has_primitive_code modular_divisibility_condition_1 → finite_ball_dedekind_extension_condition
  computable_reduction : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → cone_transform_iff_weighted_fiber_estimates → has_primitive_code modular_divisibility_pair_condition → local_extension_condition_3
  number_field_polynomial_condition_29 : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → bounded_polynomial_family_lift → local_extension_condition_3 → dedekind_norm_condition_2
  natural_computability : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → bounded_polynomial_family_lift → local_extension_condition_3 → finite_ball_dedekind_ideal_condition
  computable_bound : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → dedekind_integrality_condition_18
  number_field_polynomial_bound_81 : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → finite_ball_dedekind_extension_condition → dedekind_norm_condition_2 → dedekind_integrality_condition_18 → dedekind_field_condition_107
  computed_value_eq : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → number_field_absolute_value_condition_63 → number_field_absolute_value_condition_38 → finite_ball_dedekind_ideal_condition → finite_ball_dedekind_field_condition
  nat_result_eq : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → dedekind_valuation_hypothesis_1 → ideal_factorization_condition
  aux_computed_value_eq : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → number_field_ideal_hypothesis_1 → dedekind_integrality_condition_18 → dedekind_field_condition_107 → finite_ball_dedekind_field_condition → ideal_factorization_condition → ideal_norm_condition_5
  computed_gt_eq : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → arithmetic_extension_condition_7 → ideal_arithmetic_condition → dedekind_field_condition_107 → uniform_parameter_condition fun b _ _ => b = 0
  computed_le_eq : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → number_field_ideal_hypothesis_1 → arithmetic_extension_condition_7 → dedekind_integrality_condition_18 → matrix_height_bound_of_power_majorant → ideal_norm_condition_5 → uniform_parameter_condition fun b r σ => 0 < b ∧ r ≤ σ
  dedekind_condition_1 : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → dedekind_uniformity_condition_3
  computable_mono : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → dedekind_uniformity_condition_3 → ∀ ok, (∀ b r, Monotone (ok b r)) → uniform_parameter_condition ok → uniform_ternary_predicate_condition ok
  ideal_finset_condition : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → dedekind_arithmetic_condition_31
  independence_bounds_of_model_lifting_jump : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → dedekind_arithmetic_condition_31 → ((uniform_ternary_predicate_condition fun b _ _ => b = 0) → EffectiveCase_1.Torsion_1) ∧ ((uniform_ternary_predicate_condition fun b r σ => 0 < b ∧ r ≤ σ) → EffectiveCase_1.intermediate_field_valuation_extension_1)

theorem effective_torsion_of_polynomial_bounds (o : ReductionAndAtlasHypotheses) (e : EffectiveHeightTransferHypotheses) (f : EffectiveLevelHypotheses) (q : ConductorLevelReduction) (h_loc_22589 : Irred_1) (h_arg_475 : matrix_annihilator_diagonal_nilpotent_split)
    (h_arg_8633 : mem_span_iff_map_mem_and_homogeneous) (h_arg_1505 : polynomial_coefficient_condition_2) (h_arg_1060 : primitive_recursive_relation_height_bound) : EffectiveCase_1.Torsion_1 :=
  have h_loc_5408 := q.ideal_field_condition_2 o e
  have h_loc_22073 := q.core_result o e
  have h_loc_15950 := q.conductor o e h_loc_5408 h_loc_22073
  have h_loc_21587 := q.level o e h_loc_15950
  have h_loc_19183 := q.is_smooth_iff o e
  have h_loc_20030 := q.ring_algebra_condition o e
  have h_loc_23781 := q.intermediate_valuation_condition_42 o e
  have h_loc_21477 := q.polynomial_relation_11 o e h_loc_22589 h_loc_21587 h_loc_19183 h_loc_20030 h_loc_23781
  have h_loc_3115 := q.finite_field_condition_11 o e h_loc_5408
  have h_loc_6253 := q.finset_condition_3 o e
  have h_loc_211 := q.algebra_extension_condition_2 o e
  have h_loc_12251 := q.ideal_index_condition_3 o e
  have h_loc_1545 := q.auxiliary_polynomial_condition_5 f
  have h_loc_20062 := q.polynomial_family_condition_6 f
  have h_loc_20366 := q.polynomial_evaluation_2 f h_loc_20062
  have h_loc_16554 := q.polynomial_expansion f h_loc_1545 h_loc_20062
  have h_loc_6060 := q.multivariate_polynomial_condition_23 f h_loc_1545 h_loc_20062
  have h_loc_7817 := q.polynomial_degree_bound_28 f h_loc_1545 h_loc_20062 h_loc_20366 h_loc_16554 h_loc_6060
  have h_loc_5637 := q.polynomial_coefficient_bound_7 f h_loc_1545 h_loc_20062 h_loc_20366
  have h_loc_9077 := q.polynomial_substitution_1 f h_loc_1545 h_loc_20062
  have h_loc_20556 := q.polynomial_factorization_1 f h_loc_1545 h_loc_20062 h_loc_20366
  have h_loc_20934 := q.search f
  have h_loc_25193 := q.polynomial_divisibility f h_loc_1545 h_loc_20062 h_loc_20366
  have h_loc_7864 := q.polynomial_vanishing_2 f h_loc_1545 h_loc_20062 h_loc_7817 h_loc_9077
  have h_loc_17378 := q.nat_identity f h_loc_7817 h_loc_5637 h_loc_20556
  have h_loc_9797 := q.determinant_identity o e
  have h_loc_12529 := q.polynomial_integrality_1 o e h_loc_21477 h_loc_12251
  have h_loc_14882 := h_loc_20934 _ h_loc_25193 h_loc_9797
  have h_loc_21262 := h_loc_20934 _ h_loc_7864 h_loc_12529
  have h_loc_7027 := q.number_field_ideal_condition_5 o e
  have h_loc_1794 := q.number_field_matrix_condition_14 o e h_loc_7027
  have h_loc_9531 := q.eq_zero_of_grid_vanishing o e
  have h_loc_15652 := q.number_field_valuation_1 o e h_loc_3115 h_loc_1794 h_loc_9531
  have h_loc_6973 := q.computability o e
  have h_loc_19403 := q.nat_computability o e h_arg_475
  have h_loc_11454 := q.finset_bound o e h_arg_8633 h_loc_19403
  have h_loc_4209 := q.computable_construction_1 o e h_loc_14882
  have h_loc_16919 := q.computable_reduction o e h_loc_21477 h_loc_21262
  have h_loc_17710 := q.number_field_polynomial_condition_29 o e h_loc_211 h_loc_16919
  have h_loc_9365 := q.computable_bound o e
  have h_loc_5170 := q.number_field_polynomial_bound_81 o e h_loc_4209 h_loc_17710 h_loc_9365
  have h_loc_17440 := q.dedekind_condition_1 o e
  have h_loc_8755 := q.computable_mono o e h_loc_17440
  have h_loc_15703 := q.ideal_finset_condition o e
  have h_loc_13955 := q.independence_bounds_of_model_lifting_jump o e h_loc_15703
  have h_loc_20713 := q.intermediate_field_valuation_aux_eq o e h_loc_21477 h_loc_6253 h_arg_1505
  have h_loc_23045 := h_loc_20934 _ h_loc_17378.1 h_loc_20713
  have h_loc_8993 := q.initial_identity_eq o e h_loc_21477 h_loc_15652 h_loc_6973 h_arg_1060 h_loc_23045
  have h_loc_14579 := q.computed_gt_eq o e h_loc_11454 h_loc_8993 h_loc_5170
  h_loc_13955.1 (h_loc_8755 _ (fun _ _ _ _ _ h => h) h_loc_14579)

theorem effective_reduction_of_height_transfer (o : ReductionAndAtlasHypotheses) (e : EffectiveHeightTransferHypotheses) (f : EffectiveLevelHypotheses) (q : ConductorLevelReduction) (h_loc_22589 : Irred_1) (h_arg_475 : matrix_annihilator_diagonal_nilpotent_split)
    (h_arg_8633 : mem_span_iff_map_mem_and_homogeneous) (h_loc_12412 : bombieri_lang_height_hypothesis) (h_loc_15620 : local_expansion_over_valuation_subrings) (h_loc_21579 : number_field_absolute_value_condition_63) (h_loc_24975 : number_field_absolute_value_condition_38)
    (h_arg_8522 : finite_ball_dedekind_arithmetic_condition) : EffectiveCase_1.intermediate_field_valuation_extension_1 :=
  have h_loc_5408 := q.ideal_field_condition_2 o e
  have h_loc_22073 := q.core_result o e
  have h_loc_15950 := q.conductor o e h_loc_5408 h_loc_22073
  have h_loc_21587 := q.level o e h_loc_15950
  have h_loc_19183 := q.is_smooth_iff o e
  have h_loc_20030 := q.ring_algebra_condition o e
  have h_loc_23781 := q.intermediate_valuation_condition_42 o e
  have h_loc_21477 := q.polynomial_relation_11 o e h_loc_22589 h_loc_21587 h_loc_19183 h_loc_20030 h_loc_23781
  have h_loc_3115 := q.finite_field_condition_11 o e h_loc_5408
  have h_loc_6253 := q.finset_condition_3 o e
  have h_loc_211 := q.algebra_extension_condition_2 o e
  have h_loc_12251 := q.ideal_index_condition_3 o e
  have h_loc_1545 := q.auxiliary_polynomial_condition_5 f
  have h_loc_20062 := q.polynomial_family_condition_6 f
  have h_loc_20366 := q.polynomial_evaluation_2 f h_loc_20062
  have h_loc_16554 := q.polynomial_expansion f h_loc_1545 h_loc_20062
  have h_loc_6060 := q.multivariate_polynomial_condition_23 f h_loc_1545 h_loc_20062
  have h_loc_7817 := q.polynomial_degree_bound_28 f h_loc_1545 h_loc_20062 h_loc_20366 h_loc_16554 h_loc_6060
  have h_loc_5637 := q.polynomial_coefficient_bound_7 f h_loc_1545 h_loc_20062 h_loc_20366
  have h_loc_9077 := q.polynomial_substitution_1 f h_loc_1545 h_loc_20062
  have h_loc_20556 := q.polynomial_factorization_1 f h_loc_1545 h_loc_20062 h_loc_20366
  have h_loc_20934 := q.search f
  have h_loc_25193 := q.polynomial_divisibility f h_loc_1545 h_loc_20062 h_loc_20366
  have h_loc_7864 := q.polynomial_vanishing_2 f h_loc_1545 h_loc_20062 h_loc_7817 h_loc_9077
  have h_loc_17378 := q.nat_identity f h_loc_7817 h_loc_5637 h_loc_20556
  have h_loc_9797 := q.determinant_identity o e
  have h_loc_12529 := q.polynomial_integrality_1 o e h_loc_21477 h_loc_12251
  have h_loc_14882 := h_loc_20934 _ h_loc_25193 h_loc_9797
  have h_loc_21262 := h_loc_20934 _ h_loc_7864 h_loc_12529
  have h_loc_7027 := q.number_field_ideal_condition_5 o e
  have h_loc_1794 := q.number_field_matrix_condition_14 o e h_loc_7027
  have h_loc_9531 := q.eq_zero_of_grid_vanishing o e
  have h_loc_15652 := q.number_field_valuation_1 o e h_loc_3115 h_loc_1794 h_loc_9531
  have h_loc_6973 := q.computability o e
  have h_loc_19403 := q.nat_computability o e h_arg_475
  have h_loc_11454 := q.finset_bound o e h_arg_8633 h_loc_19403
  have h_loc_4209 := q.computable_construction_1 o e h_loc_14882
  have h_loc_16919 := q.computable_reduction o e h_loc_21477 h_loc_21262
  have h_loc_17710 := q.number_field_polynomial_condition_29 o e h_loc_211 h_loc_16919
  have h_loc_9365 := q.computable_bound o e
  have h_loc_5170 := q.number_field_polynomial_bound_81 o e h_loc_4209 h_loc_17710 h_loc_9365
  have h_loc_17440 := q.dedekind_condition_1 o e
  have h_loc_8755 := q.computable_mono o e h_loc_17440
  have h_loc_15703 := q.ideal_finset_condition o e
  have h_loc_13955 := q.independence_bounds_of_model_lifting_jump o e h_loc_15703
  have h_loc_9956 := q.finite_type_index_eq f
  have h_loc_4120 := q.computability_condition_14 o e
  have h_loc_641 := q.intermediate_field_valuation_eq o e h_loc_12412
  have h_loc_22758 := q.field_index_eq o e
  have h_loc_4422 := q.polynomial_result_eq o e h_loc_21477 h_loc_6253 h_loc_641 h_loc_22758 h_loc_15620
  have h_loc_21444 := h_loc_20934 _ (h_loc_17378.2 h_loc_9956) h_loc_4422
  have h_loc_8575 := q.derived_identity_eq o e h_loc_4120 h_loc_21477 h_loc_15652 h_loc_6973 h_loc_22758 h_arg_8522 h_loc_21444
  have h_loc_12872 := q.natural_computability o e h_loc_211 h_loc_16919
  have h_loc_15337 := q.computed_value_eq o e h_loc_21579 h_loc_24975 h_loc_12872
  have h_loc_20835 := q.nat_result_eq o e h_loc_7027
  have h_loc_19309 := q.aux_computed_value_eq o e h_loc_4120 h_loc_9365 h_loc_5170 h_loc_15337 h_loc_20835
  have h_loc_2758 := q.computed_le_eq o e h_loc_4120 h_loc_11454 h_loc_9365 h_loc_8575 h_loc_19309
  h_loc_13955.2 (h_loc_8755 _ (fun _ _ _ _ l h => ⟨h.1, h.2.trans l⟩) h_loc_2758)

end ProjectiveVarieties_1.E
