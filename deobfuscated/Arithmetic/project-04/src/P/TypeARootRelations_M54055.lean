import P.BinaryPolynomial_M57542

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace NumberFieldPolynomials_1.RationalBoxApproximation
open Polynomial NumberField Height Module Finset
open Polynomial.Bivariate (swap)
open scoped Classical

def coordinate_degree_condition : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : ResidueDerivationData K L),
  ∃ τ A, S.admissible_field_set τ A

def paired_coordinate_locus_1 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : ResidueDerivationData K L) (τ : FinitePlaceAffineData K L)
  (A : Finset K), S.admissible_field_set τ A → ∃ EvenAutomorphicFunctionConditions, S.flag_vanishing_condition EvenAutomorphicFunctionConditions

def TypeARootRelations : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : ResidueDerivationData K L) (τ : FinitePlaceAffineData K L)
  (A : Finset K), S.admissible_field_set τ A → S.MinimalCoordinateBounds τ

def binary_relation_polynomials : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : ResidueDerivationData K L) (τ : FinitePlaceAffineData K L)
  (characteristic_locus : L[X][X]), IsCurveFunctionField S.P.m characteristic_locus → 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 < (S.on characteristic_locus).card →
  ∃ determinant_product_equations : Finset (L × L), determinant_product_equations.card ≤ 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 ∧ ∀ z, ev characteristic_locus z = 0 → z ∉ determinant_product_equations →
    S.P.s₁ * S.A.hh z.1 ≤ S.U → S.P.s₁ * S.A'.hh z.2 ≤ S.U → S.P.T * S.loc_100 τ z ≤ S.Λ.wt

def univariate_polynomial_condition_1 : Prop := ∀ (r : ℕ) (T : Finset ℂ), 2 ≤ r → 65 * r ≤ T.card → ∃ a ∈ T, ∃ a' ∈ T, a ≠ a' ∧
  r ≤ (T.filter fun x => ‖x - a‖ ≤ ‖a' - a‖).card ∧ r ≤ (T.filter fun x => 2 * ‖a' - a‖ ≤ ‖x - a‖).card

def obs_100 : Prop := ∀ (K : Type) [Field K] [NumberField K] (U : ℝ) (n : ℕ) (T : Finset K), (finrank ℚ K : ℝ) ≤ U →
  120 * U ≤ n → ObservableFiltrationHypotheses U n (T : Set K) → T.card < 65 * n ^ 2

def decode_assignment : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : ResidueDerivationData K L)
  (EvenAutomorphicFunctionConditions characteristic_locus : L[X][X]), S.flag_vanishing_condition EvenAutomorphicFunctionConditions → S.modular_subgroup_condition EvenAutomorphicFunctionConditions characteristic_locus → ∃ ρ, S.characteristic_radius_condition characteristic_locus ρ

def double_block_equiv : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : ResidueDerivationData K L)
  (EvenAutomorphicFunctionConditions O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ) (τ₁ τ₂ : FinitePlaceAffineData K L), S.AdmissiblePolarPair EvenAutomorphicFunctionConditions O₁ O₂ ρ₁ ρ₂ →
  ∃ CoprimeTripleSequence : Finset L, CoprimeTripleSequence.card ≤ 3 * S.P.m * S.P.log_growth_bound_1 ∧ ∀ x, x ∉ CoprimeTripleSequence → ∀ n, Wro_100 EvenAutomorphicFunctionConditions (n + 2) x →
    Full_1 O₁ O₂ x ∧ (∃ x', SiegelGeneratorStep O₁ O₂ x x' ∧ x' ≠ x) ∧ ∀ y ∈ homogeneous_system_of_integral_extension O₁ x, S.affine_place_pair_condition τ₁ τ₂ ρ₁ (x, y) ∧
      ∀ x' ∈ homogeneous_system_of_integral_extension (swap O₂) y, S.affine_place_pair_condition τ₁ τ₂ ρ₂ (x', y) ∧ Wro_100 EvenAutomorphicFunctionConditions n x'

def indexed_polynomial_row : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : ResidueDerivationData K L)
  (ρ₁ ρ₂ : ℝ) (τ₁ τ₂ : FinitePlaceAffineData K L) (x y x' : L) (i : ℕ), 1 ≤ S.P.m * ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ ≤ S.P.m → i ≤ S.P.m →
  S.affine_place_pair_condition τ₁ τ₂ ρ₁ (x, y) → S.affine_place_pair_condition τ₁ τ₂ ρ₂ (x', y) →
  S.P.E * S.A.hh x ≤ (i + 1) * (12 * S.P.m * S.P.EquivariantPeriodMap) * S.U →
    S.P.E * S.A.hh x' ≤ (i + 2) * (12 * S.P.m * S.P.EquivariantPeriodMap) * S.U ∧ S.P.s₀ * S.A.hh x' ≤ S.U ∧
      S.P.T * S.finite_place_distance τ₁ x x' ≤ 2 * S.Λ.wt ∧ S.P.T * S.finite_place_distance τ₂ x x' ≤ 2 * S.Λ.wt

def finitary_prime_condition : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : ResidueDerivationData K L)
  (EvenAutomorphicFunctionConditions O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ) (τ₁ τ₂ : FinitePlaceAffineData K L), S.AdmissiblePolarPair EvenAutomorphicFunctionConditions O₁ O₂ ρ₁ ρ₂ → S.MinimalCoordinateBounds τ₁ →
  ∃ F : Finset K, F.card ≤ S.P.fail ∧ ∀ x ∈ S.X, x ∉ F → ∃ SubspaceDivisorData, S.has_left_tag O₁ O₂ τ₂ (S.s x) SubspaceDivisorData

def integral_polynomial_hypothesis : Prop := ∀ (L : Type) [Field L] (m : ℕ) (O₁ O₂ : L[X][X]) (SubspaceDivisorData : Finset L), IsCurveFunctionField m O₁ → IsCurveFunctionField m O₂ →
  degree_of_var_sub_const_le_one O₁ * bivariate_degree_1 O₂ ≤ bivariate_degree_1 O₁ * degree_of_var_sub_const_le_one O₂ → (∀ v ∈ SubspaceDivisorData, Full_1 O₁ O₂ v ∧ ∀ v', SiegelGeneratorStep O₁ O₂ v v' → v' ∈ SubspaceDivisorData) →
    ∑ v ∈ SubspaceDivisorData, normalized_coordinate_ratio O₁ O₂ v = 0

def number_field_polynomial_bound : Prop := ∀ (L : Type) [Field L] [NumberField L] (O₁ O₂ : L[X][X]) (SubspaceDivisorData : Finset L), SubspaceDivisorData.Nonempty →
  (∀ v ∈ SubspaceDivisorData, Full_1 O₁ O₂ v ∧ (∃ v', SiegelGeneratorStep O₁ O₂ v v' ∧ v' ≠ v) ∧ ∀ v', SiegelGeneratorStep O₁ O₂ v v' → v' ∈ SubspaceDivisorData) →
    ∃ v ∈ SubspaceDivisorData, normalized_coordinate_ratio O₁ O₂ v ≠ 0

def number_field_root_condition_3 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (G : L[X]) (T : Finset L) (f : L → L),
  G.natDegree < T.card → (∀ x ∈ T, G.eval x ≠ 0) → (∀ x ∈ T, ∀ a ∈ T, x ≠ a → w (f x - x) < w (x - a)) →
    ∃ x ∈ T, w (G.eval (f x) - G.eval x) < w (G.eval x)

def polynomial_height_condition_7 : Prop := ∀ (α : Type) (Y : Finset α) (rel : α → α → Prop) (n c : ℕ), 1 ≤ c → 8 * c ≤ n → n ≤ 2 * Y.card →
  (∀ T ⊆ Y, T.card = c + 1 → ∃ x ∈ T, ∃ a ∈ T, x ≠ a ∧ rel x a) →
    n ^ 2 ≤ 64 * c * ((Y ×ˢ Y).filter fun z => z.1 ≠ z.2 ∧ rel z.1 z.2).card

def number_field_specialization_condition_1 : Prop := ∀ (L ι : Type) [Field L] [NumberField L] (w : FinitePlace L) (p D M ν : ℕ) (I : Finset ι) (t : ι → L),
  p.Prime → w (p : L) < 1 → 1 ≤ M → (∀ i ∈ I, t i ≠ 0) → (∀ i ∈ I, ∀ j ∈ I, (minpoly ℚ (t i / t j)).natDegree ≤ D) →
  (∀ i ∈ I, (I.filter fun j => w (t j) = w (t i)).card ≤ ν) →
    I.card * -Real.log (w (p : L)) ≤ (2 * M + 1) * ν * -Real.log (w (p : L)) + D / M * ∑ i ∈ I, |Real.log (w (t i))|

def root_relation_polynomial_degree_condition : Prop := ∀ (L : Type) [Field L] [NumberField L] (S : Finset (FinitePlace L)) (t : L),
  ∑ w ∈ S, |Real.log (w t)| ≤ 2 * logHeight₁ t

def arithmetic_factorization_condition : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (s : K →+* L) (w : FinitePlace L)
  (p D M c : ℕ) (Y : Finset K) (P Q : L[X]) (f : K → L), p.Prime → w (p : L) < 1 → 1 ≤ M → finrank ℚ K ≤ D → 1 ≤ c →
  8 * c ≤ Y.card → P.natDegree ≤ c → Q.natDegree ≤ c →
  (∀ x ∈ Y, P.eval (s x) ≠ 0 ∧ Q.eval (s x) ≠ 0 ∧
    w (P.eval (s x) / Q.eval (s x)) ≤ w (P.eval (f x) / Q.eval (f x) - P.eval (s x) / Q.eval (s x))) →
  ∃ a e : K, e ≠ 0 ∧ (Y.card : ℝ) ^ 2 * -Real.log (w (p : L)) ≤ 64 * c * (Y.card * (2 * M + 1) *
    (Y.filter fun x => ¬ exi_103 w ![(s x - s a) / s e, 1] ![(f x - s a) / s e, 1] < 1).card * -Real.log (w (p : L)) +
      D / M * ∑ x ∈ Y, ∑ x' ∈ Y, |Real.log (w (s x - s x'))|)

def valuation_exponent_multiple_of_eight : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : ResidueDerivationData K L)
  (EvenAutomorphicFunctionConditions O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ), ¬ S.AdmissiblePolarPair EvenAutomorphicFunctionConditions O₁ O₂ ρ₁ ρ₂

def bounded_embedding_agreement {K L : Type} [Field K] [Field L] (s s' : K →+* L) (X : Finset K) (B : ℕ) : Prop :=
  ∃ a b c e : L, ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0) ∧ ∃ X' ⊆ X, X.card ≤ X'.card + B ∧
    ∀ x ∈ X', a * s x * s' x + b * s x + c * s' x + e = 0

def type_a_root_number_field_polynomial_condition : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : ResidueDerivationData K L) (EvenAutomorphicFunctionConditions : L[X][X]),
  S.EventualResidueModel EvenAutomorphicFunctionConditions → bounded_embedding_agreement S.s S.s' S.X (2 * S.P.m * S.P.N)

def number_field_polynomial_bound_5 : Prop := ∀ (G : Alg_100[X][X]) (V : Finset Alg_100) (n : ℕ), ∃ Y : Finset Alg_100,
  ∀ (L : Type) [Field L] (j : L →+* Alg_100), (∀ y ∈ Y, y ∈ j.range) →
    ∃ H : L[X][X], H.map (mapRingHom j) = G ∧ ∀ v, j v ∈ V → Wro_100 H n v

def LocalGeneratingSystemBounds : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ σ' : K →+* Alg_100) (P : HomogeneousEliminationData) (U : ℝ) (X : Finset K) (t : K → K),
  finrank ℚ K ^ 2 ≤ P.D → 1 ≤ U → WronskianValuationBounds σ σ' P.p₀ (U / P.Q) →
  (∀ (L : Type) [Field L] [NumberField L] (s : K →+* L), ∃ A : RelativeDifferentialPointData L P (U * finrank ℚ L), A.AuxiliarySizeBounds s X t) →
    bounded_embedding_agreement σ σ' X (2 * P.m * P.N)

structure LocalCorrectionHypotheses : Prop where
  p1 : scaled_corrections_mem_valuation_subring
  p2 : scaled_corrections_mem_valuation_subring → BinaryPolynomial_1
  projection_eq_of_bracket_eq_zero : finite_place_chordal_distance_properties
  of_chordal_distance : finite_place_chordal_distance_properties → finite_place_discrepancy_triangle_inequality
  number_field_condition_25 : exists_reverse_compatibility_same_weight
  field_condition_of_chordal_distance : scaled_corrections_mem_valuation_subring → finite_place_chordal_distance_properties → local_evaluation_statistic_eq_zero
  closed_pair_orbit_bound : exists_embedding_of_dvd_discr
  meromorphic_data : scaled_corrections_mem_valuation_subring → log_discr_le_finrank_sq_mul_sum_log_primes
  eip_100 : exists_embedding_of_dvd_discr → log_discr_le_finrank_sq_mul_sum_log_primes → num_106
  x1 : exists_minor_with_bounded_coordinates_1
  deformed_anticommutator : exists_minor_with_bounded_coordinates_1 → log_product_ratio_le_matrix_bound
  cubic_parameter_bound : sum_finite_place_le_height
  delta_le_initial_mul_pow_two : log_product_ratio_le_matrix_bound → spanning_family_vanishing_criterion
  differential_criterion_of_chordal_bounds : BinaryPolynomial_1 → finite_place_chordal_distance_properties → sum_finite_place_le_height → spanning_family_vanishing_criterion → absolute_value_bound_condition → number_field_absolute_value_hypothesis → dedekind_integrality_condition_5
  field_condition_7 : absolute_value_bound_condition
  field_condition_imp : absolute_value_bound_condition → binary_polynomial_fiber_criterion
  finite_set_of_field_condition : absolute_value_bound_condition → absolute_value_condition_40
  submodule_of_field_condition : absolute_value_bound_condition → number_field_absolute_value_hypothesis
  c1 : absolute_value_bound_condition → exists_dvd_of_box_dimension
  c2 : absolute_value_bound_condition → binary_polynomial_fiber_criterion → exists_dvd_of_box_dimension → card_common_zeros_le_of_not_dvd
  curve_point_vanishing_of_fiber_hypotheses : absolute_value_bound_condition → card_common_zeros_le_of_not_dvd → vanishing_of_many_curve_points_2
  integer_ring_criterion_of_saturation : exists_small_kernel_vector_3
  curve_point_bound_of_auxiliary_bounds : absolute_value_bound_condition → exists_dvd_of_box_dimension → card_common_zeros_le_of_not_dvd → exists_small_kernel_vector_3 → curve_point_bound_3
  valuation_extension_of_approximation : absolute_value_bound_condition → degree_bound_of_mem_box_1
  polynomial_reduction_of_finite_count : absolute_value_bound_condition → exists_small_irreducible_factor_set_1
  polynomial_criterion_of_valuation_bounds : absolute_value_bound_condition → binary_polynomial_fiber_criterion → card_common_zeros_le_of_not_dvd → curve_critical_locus_bound
  rational_representation_exists : absolute_value_bound_condition → binary_polynomial_fiber_criterion → exists_rational_representation
  s1 : finite_place_chordal_distance_properties → coordinate_degree_condition
  s2 : finite_place_chordal_distance_properties → finite_place_discrepancy_triangle_inequality → local_evaluation_statistic_eq_zero → dedekind_integrality_condition_5 → absolute_value_bound_condition → absolute_value_condition_40 → paired_coordinate_locus_1
  mul_vec_eq_zero_of_det_ne_zero : finite_place_chordal_distance_properties → finite_place_discrepancy_triangle_inequality → dedekind_integrality_condition_5 → absolute_value_bound_condition → absolute_value_condition_40 → TypeARootRelations
  determinant_product_equations_of_pos : finite_place_discrepancy_triangle_inequality → local_evaluation_statistic_eq_zero → dedekind_integrality_condition_5 → absolute_value_bound_condition → card_common_zeros_le_of_not_dvd → vanishing_of_many_curve_points_2 → binary_relation_polynomials
  univariate_polynomial_condition_holds_1 : univariate_polynomial_condition_1
  det_102 : sum_finite_place_le_height → spanning_family_vanishing_criterion → univariate_polynomial_condition_1 → obs_100
  e1 : absolute_value_bound_condition → binary_polynomial_fiber_criterion → card_common_zeros_le_of_not_dvd → curve_point_bound_3 → degree_bound_of_mem_box_1 → exists_small_irreducible_factor_set_1 → decode_assignment
  e2 : absolute_value_bound_condition → binary_polynomial_fiber_criterion → card_common_zeros_le_of_not_dvd → exists_small_irreducible_factor_set_1 → curve_critical_locus_bound → binary_relation_polynomials → double_block_equiv
  spe_100 : finite_place_discrepancy_triangle_inequality → indexed_polynomial_row
  finite_prime_condition_of_max_valuation_diff : finite_place_discrepancy_triangle_inequality → double_block_equiv → indexed_polynomial_row → finitary_prime_condition
  integral_polynomial_hypothesis_of_aux_conditions : absolute_value_bound_condition → binary_polynomial_fiber_criterion → integral_polynomial_hypothesis
  eval_zero_combination_eq_sq : number_field_polynomial_bound
  number_field_root_condition_holds_1 : number_field_root_condition_3
  polynomial_height_condition_holds_10 : polynomial_height_condition_7
  minpoly_of_scaled_corrections : scaled_corrections_mem_valuation_subring → number_field_specialization_condition_1
  finite_place_family_property : root_relation_polynomial_degree_condition
  prime_property_of_chordal_and_minpoly : finite_place_chordal_distance_properties → number_field_root_condition_3 → polynomial_height_condition_7 → number_field_specialization_condition_1 → arithmetic_factorization_condition
  differential_control_of_integrality : scaled_corrections_mem_valuation_subring → finite_place_discrepancy_triangle_inequality → exists_rational_representation → coordinate_degree_condition → TypeARootRelations → finitary_prime_condition → integral_polynomial_hypothesis → number_field_polynomial_bound → root_relation_polynomial_degree_condition → arithmetic_factorization_condition → valuation_exponent_multiple_of_eight
  field_condition_of_matrix_valuation : exists_reverse_compatibility_same_weight → absolute_value_bound_condition → exists_small_irreducible_factor_set_1 → decode_assignment → valuation_exponent_multiple_of_eight → type_a_root_number_field_polynomial_condition
  number_field_polynomial_bound_holds_8 : number_field_polynomial_bound_5
  key : absolute_value_bound_condition → coordinate_degree_condition → paired_coordinate_locus_1 → type_a_root_number_field_polynomial_condition → number_field_polynomial_bound_5 → LocalGeneratingSystemBounds

theorem LocalCorrectionHypotheses.arithmetic_and_local_generator_bounds (h : LocalCorrectionHypotheses) : num_106 ∧ obs_100 ∧ LocalGeneratingSystemBounds := by
  have p2 := h.p2 h.p1
  have of_chordal_distance := h.of_chordal_distance h.projection_eq_of_bracket_eq_zero
  have field_condition_of_chordal_distance := h.field_condition_of_chordal_distance h.p1 h.projection_eq_of_bracket_eq_zero
  have delta_le_initial_mul_pow_two := h.delta_le_initial_mul_pow_two (h.deformed_anticommutator h.x1)
  have b := h.field_condition_imp h.field_condition_7
  have c := h.finite_set_of_field_condition h.field_condition_7
  have differential_criterion_of_chordal_bounds := h.differential_criterion_of_chordal_bounds p2 h.projection_eq_of_bracket_eq_zero h.cubic_parameter_bound delta_le_initial_mul_pow_two h.field_condition_7 (h.submodule_of_field_condition h.field_condition_7)
  have c1 := h.c1 h.field_condition_7
  have c2 := h.c2 h.field_condition_7 b c1
  have polynomial_reduction_of_finite_count := h.polynomial_reduction_of_finite_count h.field_condition_7
  have s1 := h.s1 h.projection_eq_of_bracket_eq_zero
  have determinant_product_equations_of_pos := h.determinant_product_equations_of_pos of_chordal_distance field_condition_of_chordal_distance differential_criterion_of_chordal_bounds h.field_condition_7 c2 (h.curve_point_vanishing_of_fiber_hypotheses h.field_condition_7 c2)
  have finite_prime_condition_of_max_valuation_diff := h.finite_prime_condition_of_max_valuation_diff of_chordal_distance (h.e2 h.field_condition_7 b c2 polynomial_reduction_of_finite_count (h.polynomial_criterion_of_valuation_bounds h.field_condition_7 b c2) determinant_product_equations_of_pos) (h.spe_100 of_chordal_distance)
  have differential_control_of_integrality := h.differential_control_of_integrality h.p1 of_chordal_distance (h.rational_representation_exists h.field_condition_7 b) s1 (h.mul_vec_eq_zero_of_det_ne_zero h.projection_eq_of_bracket_eq_zero of_chordal_distance differential_criterion_of_chordal_bounds h.field_condition_7 c) finite_prime_condition_of_max_valuation_diff (h.integral_polynomial_hypothesis_of_aux_conditions h.field_condition_7 b) h.eval_zero_combination_eq_sq h.finite_place_family_property
    (h.prime_property_of_chordal_and_minpoly h.projection_eq_of_bracket_eq_zero h.number_field_root_condition_holds_1 h.polynomial_height_condition_holds_10 (h.minpoly_of_scaled_corrections h.p1))
  have e1 := h.e1 h.field_condition_7 b c2 (h.curve_point_bound_of_auxiliary_bounds h.field_condition_7 c1 c2 h.integer_ring_criterion_of_saturation) (h.valuation_extension_of_approximation h.field_condition_7) polynomial_reduction_of_finite_count
  exact ⟨h.eip_100 h.closed_pair_orbit_bound (h.meromorphic_data h.p1), h.det_102 h.cubic_parameter_bound delta_le_initial_mul_pow_two h.univariate_polynomial_condition_holds_1,
    h.key h.field_condition_7 s1 (h.s2 h.projection_eq_of_bracket_eq_zero of_chordal_distance field_condition_of_chordal_distance differential_criterion_of_chordal_bounds h.field_condition_7 c) (h.field_condition_of_matrix_valuation h.number_field_condition_25 h.field_condition_7 polynomial_reduction_of_finite_count e1 differential_control_of_integrality) h.number_field_polynomial_bound_holds_8⟩

end NumberFieldPolynomials_1.RationalBoxApproximation
