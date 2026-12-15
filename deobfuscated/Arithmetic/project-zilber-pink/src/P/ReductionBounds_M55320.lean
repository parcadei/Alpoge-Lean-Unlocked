import P.PrimeTransformCondition_M19091
import P.AnalyticAtOfLocalCondition_M64508
import P.AbsoluteValueComparisonOfExtensionTest_M86979
import P.ExistsIntegralCommutatorExpansion_M20025
import P.AlgebraicIndependentOfAdjoinEqTop_M79938
import P.WeightedIrreducibilityBounds_M35247

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.number_field_polynomial_bound
open finite_scale_index NumberFieldPolynomials_5 ArithmeticLinearRelations Matrix
open finite_scale_index.Top (hypersurface_root_condition)
open polynomial_differentiation_condition_1 (has_valuation_pullback_bounds)
abbrev general_linear_norm_condition (R : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ R, P c
variable (S : DerivationEmbeddingInvariance) (D D' : IsHypersurfacePresentation) (U₀ : RootCorootAxioms D.n) (h_arg_12012 : RootCorootAxioms D'.n) (n s a R : ℕ)

def finite_matrix_coordinates := norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.field_restriction_condition => h n
def finite_matrix_index := norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.scaled_integrality_and_embedding_bounds => h n
def polynomial_identity_at_dimension := norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.polynomial_identity_condition_5 => h n
def subextension_at_dimension := norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.common_denominator_and_conjugate_bounds => h n
def indexed_row_scaling_specialization := norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.scaling_hypothesis => h n s
def matrix_index_family_1 := norm_sq_mul_pow_le_sum_of_squares fun _ : True => fib_100.bounded_integral_flat_relation.local_bound_matrix_image n
def hypersurface_size_specialization := norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.hypersurface_size_condition_1 => h D
def finite_matrix_coordinates_1 := norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.finite_matrix_compatibility => h D
def finite_matrix_family_6 := norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.matrix_submodule_stability => h D
def matrix_row_coordinates := norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.finite_matrix_bound_1 S => h D
def matrix_index_map := norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.absolute_value_height_condition S => h D
def matrix_column_coordinates := norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.reduction_finite_matrix_condition ∧ has_valuation_pullback_bounds D => h.1 D h.2
def number_field_prime_map := norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.prime_map_matrix_norm_bound ∧ has_valuation_pullback_bounds D => h.1 D h.2
def core_data_3 := norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.local_test_polynomial_differential_condition S ∧ has_valuation_pullback_bounds D => h.1 D h.2
def number_field_prime_family := norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.number_field_absolute_value_condition_17 S ∧ has_valuation_pullback_bounds D => h.1 D h.2
def global_valuation_specialization := norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.global_valuation_condition_1 S ∧ has_valuation_pullback_bounds D => h.1 D h.2
def absolute_value_field_data := norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.square_corner_polynomial_hypothesis S ∧ has_valuation_pullback_bounds D => h.1 D h.2
def finite_matrix_family_8 := norm_sq_mul_pow_le_sum_of_squares fun h : finitary_prime_condition.hypersurface_size_condition ∧ W.valuative_differential_condition D => h.1 D h.2
def finite_matrix_transform_1 := norm_sq_mul_pow_le_sum_of_squares fun h : finitary_prime_condition.scaled_presentation_condition ∧ W.valuative_differential_condition D => h.1 D h.2 n
def matrix_entry_pairing := norm_bound_high_imaginary fun h : indexed_polynomial_row.matrix_submodule_generation ∧ W.valuative_differential_condition D => h.1 D h.2
def base_datum := norm_sq_mul_pow_le_sum_of_squares fun h : polynomial_differentiation_condition_1.finite_fiber_closure => h n
def auxiliary_datum := norm_sq_mul_pow_le_sum_of_squares fun h : polynomial_differentiation_condition_1.scale_dominance_valuation_extension => h n
def core_data := norm_sq_mul_pow_le_sum_of_squares fun h : polynomial_differentiation_condition_1.differential_growth_condition => h n
def matrix_index_family := norm_sq_mul_pow_le_sum_of_squares fun h : W.analytic_map_differential_bound => h n
def auxiliary_data := norm_sq_mul_pow_le_sum_of_squares fun h : IntegralFieldExtensions_4.weierstrass_field_condition S => h n
def core_data_2 := norm_sq_mul_pow_le_sum_of_squares fun h : IntegralFieldExtensions_4.bounded_integral_lie_matrix_realization S ∧ has_valuation_pullback_bounds D ∧ idempotent_component_hom.NaturalScalarFamilyCondition (S.C D) => h.1 D h.2.1 h.2.2 n
def core_data_witness_predicate := norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.number_field_valuation_condition_101 S ∧ has_valuation_pullback_bounds D => h.1 D h.2 n
def indexed_matrix_family (j : ℕ) := norm_sq_mul_pow_le_sum_of_squares fun h : norm_sq_mul_pow_le_sum_of_squares (fun h : indexed_polynomial_row.bounded_hypersurface_condition_2 ∧ has_valuation_pullback_bounds D => h.1 D D' h.2) n => h j
def modular_divisibility_specialization := norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.modular_divisibility S ∧ hypersurface_root_condition D U₀ ∧ has_valuation_pullback_bounds D ∧ hypersurface_root_condition D' h_arg_12012 => h.1 D U₀ D' h_arg_12012 h.2.1 h.2.2.1 h.2.2.2
def theta_separation_matrix (α : indexed_polynomial_row.ThetaOrbitSeparation D D') := norm_sq_mul_pow_le_sum_of_squares fun h : E.arithmetic_point_bound_under_hom S ∧ D.Hom D' α => h.1 D D' α h.2
def arithmetic_valuation_witness_predicate := norm_sq_mul_pow_le_sum_of_squares fun h : E.polynomial_bound_in_finrank_and_height S => h D
def matrix_index_relation := choose_dependent_triple fun h : polynomial_differentiation_condition_1.even_theta_size_condition S ∧ has_valuation_pullback_bounds D => h.1 D h.2 n
def even_theta_size_witness := choose_dependent_triple fun h : polynomial_differential_condition_15.even_theta_size_condition S ∧ has_valuation_pullback_bounds D => h.1 D h.2 n

structure ReductionBounds : Prop where
  exi_138 : ContainsSpecialLinear_1 R
  sz : NumberFieldPolynomials_5.PolynomialExpressionBound D R
  red : matrix_action_reconstruction_condition D R
  cont_diff_at_smul_fderiv_apply : general_linear_norm_condition R (finite_family_2 D)
  exists_bounded_coordinate_translates : general_linear_norm_condition R (finite_matrix_coordinates_1 D)
  number_field_property_of_siegel : general_linear_norm_condition R (hypersurface_size_specialization D)
def bounded_coordinate_condition : Prop := (S.C D).r 3 ≤ R ∧ ∃ k ≤ R, RationalBoxApproximation.DifferentialHeightData D 3 ((S.C D).θ 3) k
def polynomial_group_condition : Prop := ∃ c ≤ R, ∃ r z, matrix_index_relation S D n c r z
abbrev mul_ad_eq_zero_of_weights : ℕ := (scaled_mul_mem_filtration D.L ℤ).det.natAbs
def period_function_space_2 : Prop := ∃ c ≤ R, ∃ r z, even_theta_size_witness S D n c r z ∧ ∀ Q : ℕ, ∃ Ξ, W.coordinate_set_bound_1 D 3 Q Ξ ∧ ∀ y ∈ Ξ,
  W.GermExpressionBound D ((mul_ad_eq_zero_of_weights D + Q + 5) ^ c) y ∧ W.bounded_complex_family ((mul_ad_eq_zero_of_weights D + Q + 5) ^ c : ℕ) (z D 3 y)
def complex_coordinate_family_condition_2 {r : ℕ} (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ) : Prop := ∀ w, W.TaggedMatrixPreservation D 3 w z a →
  ∃ ρ d : ℂ, ∃ k ≤ R, ρ ≠ 0 ∧ d ≠ 0 ∧ W.BoundedAlgebraicInteger R d ∧ 0 < k ∧ W.LieFactorIsomorphism D.X R d k w (fun x => ρ • z x) ((S.C D).θ 3)
def tripotent_analytic_subfield_condition : Prop := ∃ c ≤ R, ∃ r z, even_theta_size_witness S D n c r z ∧ complex_coordinate_family_condition_2 S D ((mul_ad_eq_zero_of_weights D + 5) ^ c) R (z D 3)
def finite_matrix_bound_3 (c : ℕ) : Prop := ∃ e w w' : ℕ, 0 < e ∧ 0 < w ∧ 0 < w' ∧ e + w + w' ≤ c ∧ ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧
  W.BoundedAlgebraicInteger ((Real.log N + 2) ^ c) d ∧ ∀ α, W.bounded_presentation_embedding D D α N (mul_ad_eq_zero_of_weights D + 3) → (∀ i k, (α i k).den ∣ N) → ∃ j, D.DifferentiablePointGerm j ∧
    W.LieFactorIsomorphism D.X ((Real.log N + 2) ^ c) d w w' (fun y i => j y * (S.C D).θ 3 (W.aeval_eq_zero_iff_of_prime_relation α y) i ^ e) ((S.C D).θ 3)

def continuous_measure_condition : Prop := ∀ e, finite_matrix_coordinates e (e.factorial + 3 * e + 4) ∧ finite_matrix_index e (2 * e + 3) ∧ polynomial_identity_at_dimension e (e + 4) ∧ subextension_at_dimension e (e + 2) ∧
  ∀ s, indexed_row_scaling_specialization e s (e * e * s + e + (e.factorial + 2 * e + (1 + e ^ 2 + 3 * e ^ 2)))
def field_integral_degree_bound_condition : Prop := ∀ n R, ContainsSpecialLinear_1 R → n ≤ R → general_linear_norm_condition (A 20 R) (matrix_index_family_1 n)
def hypersurface_size_condition_1 : Prop := ∀ D R, ContainsSpecialLinear_1 R → NumberFieldPolynomials_5.PolynomialExpressionBound D R → general_linear_norm_condition R (finite_prime_data_2 (1 + D.n + D.n)) → general_linear_norm_condition (A 30 R) (hypersurface_size_specialization D)
def finite_matrix_compatibility : Prop := field_integral_degree_bound_condition → ∀ D R, ContainsSpecialLinear_1 R → NumberFieldPolynomials_5.PolynomialExpressionBound D R → prime_matrix_lifting_condition D R → general_linear_norm_condition (A 60 R) (finite_matrix_coordinates_1 D)
def matrix_submodule_stability : Prop := ad_complexity_at_twice_dimension_sq → ∀ D R, ReductionBounds D R → general_linear_norm_condition R (finite_prime_data_2 (1 + D.n + D.n)) → general_linear_norm_condition (A 40 R) (finite_matrix_family_6 D)
def reduction_finite_matrix_condition : Prop := continuous_measure_condition → ∀ D R, has_valuation_pullback_bounds D → ReductionBounds D R → polynomial_group_condition S D D.n R → general_linear_norm_condition (A 40 R) (matrix_column_coordinates D)
def number_field_absolute_value_condition_17 : Prop := continuous_measure_condition → ∀ D R, ContainsSpecialLinear_1 R → D.n ≤ R → bounded_coordinate_condition S D R → general_linear_norm_condition R (matrix_index_map S D) → general_linear_norm_condition R (core_data_3 S D) → general_linear_norm_condition (A 60 R) (number_field_prime_family S D)
def finite_matrix_bound_1 : Prop := ∀ D R, ReductionBounds D R → general_linear_norm_condition (A 40 R) (matrix_row_coordinates S D)
def global_valuation_condition_1 : Prop := continuous_measure_condition → ∀ D R, ReductionBounds D R → bounded_coordinate_condition S D R → general_linear_norm_condition R (matrix_column_coordinates D) → general_linear_norm_condition R (number_field_prime_family S D) → general_linear_norm_condition R (matrix_row_coordinates S D) → general_linear_norm_condition (A 40 R) (global_valuation_specialization S D)
def square_corner_polynomial_hypothesis : Prop := field_integral_degree_bound_condition → ∀ D R, ReductionBounds D R → general_linear_norm_condition R (global_valuation_specialization S D) →
  (∃ y k, (S.C D).GeneratedFunctionAlgebra k y ∧ (S.C D).arithmetic_point_condition k y R ∧ Module.finrank ℚ k ≤ R) → general_linear_norm_condition (A 60 R) (absolute_value_field_data S D)
def matrix_submodule_generation : Prop := prime_matrix_lift_condition → ∀ D R R', W.valuative_differential_condition D → ContainsSpecialLinear_1 R → D.n ≤ R → R ≤ R' → general_linear_norm_condition R' (finite_matrix_family_6 D) → general_linear_norm_condition R' (finite_matrix_family_8 D) →
  (∀ f ≤ A 9 R, general_linear_norm_condition R' (prime_index_set_2 f) ∧ general_linear_norm_condition R' (finite_matrix_transform_1 D f)) → ∃ n ≤ R', general_linear_norm_condition (A 20 R') (matrix_entry_pairing D n)
def prime_map_matrix_norm_bound : Prop := ∀ D n R, has_valuation_pullback_bounds D → ContainsSpecialLinear_1 R → NumberFieldPolynomials_5.PolynomialExpressionBound D R → n ≤ R → general_linear_norm_condition R (matrix_entry_pairing D n) → polynomial_group_condition S D (n + D.n) R → general_linear_norm_condition (A 30 R) (number_field_prime_map D)
def weierstrass_field_condition : Prop := ∀ n R, ContainsSpecialLinear_1 R → n ≤ R → general_linear_norm_condition R (base_datum n) → general_linear_norm_condition R (auxiliary_datum n) → general_linear_norm_condition R (core_data n) → general_linear_norm_condition (A 60 R) (auxiliary_data S n)
def number_field_valuation_condition_101 : Prop := ∀ D n R, has_valuation_pullback_bounds D → ContainsSpecialLinear_1 R → D.n ≤ R → general_linear_norm_condition R (core_data_2 S D n) → general_linear_norm_condition R (auxiliary_data S n) → general_linear_norm_condition R (core_data_3 S D) → general_linear_norm_condition (A 40 R) (core_data_witness_predicate S D n)
def exists_valuation_preserving_comparisons : Prop := ∀ F, GradedFractionGenerators F → ExplicitInequalities_1 F S → ∀ D R y, HeightGrowthBounds D R → AdjointGeneratingTriple.FilteredCoefficientConditions D R y → AdjointGeneratingTriple.EventuallyRingHom (mem_succ_of_bounded_iteration F R) ((S.C D).θ 3 y)
def arithmetic_field_condition_2 : Prop := ∀ D n R R', ContainsSpecialLinear_1 R → NumberFieldPolynomials_5.PolynomialExpressionBound D R → bounded_coordinate_condition S D R → general_linear_norm_condition R (matrix_index_family D.n) → period_function_space_2 S D n R → A 20 R ≤ R' →
  (∀ y, W.GermExpressionBound D (A 20 R) y → W.bounded_complex_family R' ((S.C D).θ 3 y)) → tripotent_analytic_subfield_condition S D n (A 9 R')
def bounded_integral_lie_matrix_realization : Prop := ∀ D n R, has_valuation_pullback_bounds D → ContainsSpecialLinear_1 R → NumberFieldPolynomials_5.PolynomialExpressionBound D R → tripotent_analytic_subfield_condition S D (n + D.n) R →
  general_linear_norm_condition (A 30 R) (core_data_2 S D n) ∧ general_linear_norm_condition (A 30 R) (finite_matrix_bound_3 S D) ∧ general_linear_norm_condition (A 40 R) (core_data_3 S D)
def modular_divisibility : Prop := ∀ D U₀ D' h_arg_12012 R n block_matrix_complexity_bound pre_100, ContainsSpecialLinear_1 R → core_data_witness_predicate S D n block_matrix_complexity_bound → absolute_value_field_data S D pre_100 → general_linear_norm_condition R (indexed_matrix_family D D' n ((2 * pre_100 + 4) * block_matrix_complexity_bound)) →
  general_linear_norm_condition R (finite_prime_parameters S D D' U₀ h_arg_12012 (n + 1)) → general_linear_norm_condition (A 60 R) (modular_divisibility_specialization S D D' U₀ h_arg_12012)
def fin_orthonormal_basis : Set (RootCorootAxioms D.n) := {W | ∃ γ ∈ D.norm_kronecker_eq_mul 3, W = U₀.map (inv_height_bound_iff_mul_mem γ).mulVecLin}
variable {D D'} in
structure BoundedThetaHom (α : indexed_polynomial_row.ThetaOrbitSeparation D D') : Prop where
  hom : D.Hom D' α ∧ hypersurface_root_condition D' h_arg_12012 ∧ (∀ a, α *ᵥ a ∈ h_arg_12012) ∧ ∃ N ≤ R, D'.subalgebra_compatibility h_arg_12012 N
  derivation_eq_on_transcendence_basis : ReductionBounds D' R ∧ prime_matrix_lifting_condition D' R
  ht : general_linear_norm_condition R (theta_separation_matrix S D D' α) ∧ general_linear_norm_condition R (global_valuation_specialization S D') ∧ ∀ W ∈ fin_orthonormal_basis D' h_arg_12012, general_linear_norm_condition R (algebraic_matroid_rank_union_adjoin S D' W)
def valuation_reduction_principle : Prop := ∀ (D : IsHypersurfacePresentation) R (ι : Type) [Fintype ι] (E : ι → IsHypersurfacePresentation) (α : ∀ j, indexed_polynomial_row.ThetaOrbitSeparation D (E j)) (β : ∀ j, indexed_polynomial_row.ThetaOrbitSeparation (E j) D) (U₀ : ∀ j, RootCorootAxioms (E j).n),
  ContainsSpecialLinear_1 R → D.n ≤ R → Fintype.card ι ≤ R → (∀ j, BoundedThetaHom S (U₀ j) R (α j) ∧ IteratedIdealBounds R (β j) ∧ ∀ j', ∀ W ∈ fin_orthonormal_basis _ (U₀ j), ∀ W' ∈ fin_orthonormal_basis _ (U₀ j'),
    general_linear_norm_condition R (modular_divisibility_specialization S (E j) (E j') W W')) → (∀ U y, finite_scale_index.E.embedded_point_condition D U y → Minimal (fun V => D.ultrafilter_bounded V y ∧ V ≠ ⊥) U → ∀ a ∈ U,
      ∑ j, β j *ᵥ α j *ᵥ a = a) → general_linear_norm_condition (A 99 R) (arithmetic_valuation_witness_predicate S D)
end PolynomialMethods.number_field_polynomial_bound
