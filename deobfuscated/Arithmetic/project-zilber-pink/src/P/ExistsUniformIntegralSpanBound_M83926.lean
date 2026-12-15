import P.ExistsBoundedRationalWitness_M26497
import P.PrimeTransformCondition_M19091
import P.WeightedIrreducibilityBounds_M22481
import P.WeightedIrreducibilityBounds_M35247
import P.ExistsUniformTraceBound_M25189

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.PolynomialGrowth
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix NumberFieldPolynomials_5
open ArithmeticLinearRelations (matrix_action_reconstruction_condition prime_matrix_lifting_condition paired_rep_number_field_matrix_condition prime_matrix_data)
open finite_scale_index.Top (AffineLieMorphism)
open finite_scale_index.W (valuative_differential_condition)
open Module (finrank)
section
variable (S : DerivationEmbeddingInvariance) (D D' : IsHypersurfacePresentation) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (z : complex_coordinate_condition D'.n ℝ)
def matrix_pair_weight (P P' : matrix_transformation_group D.n) (c : ℝ) := norm_sq_mul_pow_le_sum_of_squares fun h : fib_100.AdjointGeneratingTriple ∧ 0 < c => h.1 D P P' c h.2
def graded_family_source := norm_sq_mul_pow_le_sum_of_squares fun h : fib_100.prime_local_pairing_lower_bounds => h D
def graded_family_target := norm_sq_mul_pow_le_sum_of_squares fun h : Top.absolute_value_extension_condition_4 ∧ AffineLieMorphism D D' α z => h.1 D D' α z h.2
def graded_family_correspondence := norm_sq_mul_pow_le_sum_of_squares fun h : E.arithmetic_point_bound_under_hom S ∧ D.Hom D' α => h.1 D D' α h.2
def matrix_domain_data (O : Set (complex_coordinate_condition D.n ℝ)) := norm_sq_mul_pow_le_sum_of_squares fun h : Top.theta_hypersurface_condition S D O => h
variable {D D'}
def graded_analytic_family_relation (C : D.LevelIndexedCoordinateFamily) (C' : D'.LevelIndexedCoordinateFamily) := norm_sq_mul_pow_le_sum_of_squares fun h : Top.affine_lie_arithmetic_point_transfer ∧ AffineLieMorphism D D' α z => h.1 D D' C C' α z h.2
end

def finite_matrix_condition_2 : Prop := ∀ D R, ContainsSpecialLinear_1 R → NumberFieldPolynomials_5.PolynomialExpressionBound D R → ∃ c ≤ A 30 R, finite_family_2 D c
def finite_index_condition : Prop := ∀ (D : IsHypersurfacePresentation) R z, ContainsSpecialLinear_1 R → D.n ≤ R → dependent_automorphy_entries ℝ R z → D.aev_100 (D.subobject_of_weighted_submodule z) = ⊥ → fib_100.finite_index_span_condition (D.subobject_of_weighted_submodule z) (A 9 R)
def matrix_ring_condition : Prop := ∀ D D' R, HeightGrowthBounds D R → HeightGrowthBounds D' R → HeightGrowthBounds (BoundedIntegralSolution.map_polynomial_coefficients_2 D D') (A 1 R)
def analytic_parameter_condition_3 : Prop := ∀ (D : IsHypersurfacePresentation) b B Γ, uniform_size_condition D 3 b → polynomial_differentiation_condition_1.Sig_100 D Γ B → ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∃ t ∈ D.norm_kronecker_eq_mul 3, Adj_101 ((D.n * b + 1) ^ B) t ∧ γ * t⁻¹ ∈ Γ
def arithmetic_valuation_of_modular_divisibility : Prop := ∀ F, GradedFractionGenerators F → PolynomialMethods.valuation_reduction_principle F → paired_rep_number_field_matrix_condition (mem_succ_of_bounded_iteration F)
def prime_matrix_data_of_graded_generators : Prop := ∀ F, GradedFractionGenerators F → multivariate_polynomial_condition_29.admissible_growth F → prime_matrix_data (mem_succ_of_bounded_iteration F)
def arithmetic_analytic_bound_of_matrix_lifting : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) R, ContainsSpecialLinear_1 R → NumberFieldPolynomials_5.PolynomialExpressionBound D R → matrix_action_reconstruction_condition D R → prime_matrix_lifting_condition D R → arithmetic_analytic_bound C (A 99 R)
def arithmetic_analytic_bound_of_theta_frame : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) b, ContainsSpecialLinear_1 b → D.n ≤ b → is_dependent_over_set b (C.ζ 3) → graded_analytic_condition C b → theta_frame_condition_2 C b → arithmetic_analytic_bound C b → arithmetic_analytic_bound_1 C (A 9 b)
def finite_matrix_generation_condition : Prop := ∀ D D' α z R, HeightGrowthBounds D R → HeightGrowthBounds D' R → IteratedIdealBounds R α → dependent_automorphy_entries ℝ R z → AffineLieMorphism D D' α z → matrix_action_reconstruction_condition (BoundedIntegralSolution.map_polynomial_coefficients_2 D D') R →
  ∃ c ≤ A 99 R, graded_family_target D D' α z c

def finite_matrix_property_11 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] R (G : (κ → ℂ) × (κ' → ℂ) → Prop) p q k η, ContainsSpecialLinear_1 R → Fintype.card κ ≤ R →
  Fintype.card κ' ≤ R → bounded_automorphy_condition R G → G (p, q) → {q' | G (p, q')}.Countable → finite_place_sum k η p →
    ∃ k', k ≤ k' ∧ finrank ℚ k' ≤ A 3 R * finrank ℚ k ∧ finite_place_sum k' (A 3 R * (η + 1)) q
def bounded_extension_for_arithmetic_projector : Prop := ∀ (D D' : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (C' : D'.LevelIndexedCoordinateFamily) α z R, ContainsSpecialLinear_1 R → C.r 3 ≤ R → C'.r 3 ≤ R → is_dependent_over_set R (C'.ζ 3) →
  (∀ y ∈ D.X, exists_positive_trace_ratio α *ᵥ y + z ∈ D'.X) → bounded_automorphy_condition R (joint_value_condition D.X (C.θ 3) fun y => C'.θ 3 (exists_positive_trace_ratio α *ᵥ y + z)) → graded_analytic_family_relation α z C C' (A 20 R)
def valuation_bound_of_bounded_automorphy : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) R, ContainsSpecialLinear_1 R → C.r 3 ≤ R → bounded_automorphy_condition R (joint_value_condition D.X (C.θ 3) (C.θ 3)) → analytic_descent_1.valuation_bound_at_scale C (A 20 R)
variable (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance)
def rational_matrix_bound : Prop := ∀ D D' α R, HeightGrowthBounds D R → HeightGrowthBounds D' R → IteratedIdealBounds R α → D.Hom D' α → ∃ c ≤ F R, graded_family_correspondence S D D' α c
def intermediate_field_matrix_condition_8 : Prop := ∀ D R, HeightGrowthBounds D R → analytic_descent_1.valuation_bound_at_scale (S.C D) (F R)
def even_theta_relation_condition_3 : Prop := ∀ D U₀ R, prime_finset_condition_6.hypersurface_root_condition R D U₀ → ∃ c ≤ F R, matrix_domain_data S D (derivation_residue_set U₀) c
def finite_matrix_hypothesis : Prop := bounded_extension_for_arithmetic_projector → ∀ F S, GradedFractionGenerators F → ExplicitInequalities_1 F S → rational_matrix_bound (mem_succ_of_bounded_iteration F) S
def matrix_norm_hypothesis : Prop := valuation_bound_of_bounded_automorphy → ∀ F S, GradedFractionGenerators F → ExplicitInequalities_1 F S → intermediate_field_matrix_condition_8 (mem_succ_of_bounded_iteration F) S
def theta_system_admissibility_criterion : Prop := matrix_ring_condition → finite_matrix_generation_condition → bounded_extension_for_arithmetic_projector → ∀ F S, GradedFractionGenerators F → ExplicitInequalities_1 F S → prime_finset_condition_6.absolute_value_extension_condition F → paired_rep_number_field_matrix_condition F → even_theta_relation_condition_3 F S → is_admissible_theta_system (mem_succ_of_bounded_iteration F) S
def analytic_vanishing_condition : Prop := arithmetic_analytic_bound_of_matrix_lifting → ∀ F S, GradedFractionGenerators F → paired_rep_number_field_matrix_condition F → prime_matrix_data F → even_theta_relations_condition_4 (mem_succ_of_bounded_iteration F) S
theorem exists_uniform_integral_span_bound {F S} (n : ∀ D, UnitRatioConditions (S.C D)) (a : is_admissible_theta_system F S) (b : weighted_degree_sequence_condition F S) (c : even_theta_relations_condition_4 F S) : radius_degree_condition F := fun D C _ R s h _ => by
  obtain rfl : C = S.C D := h.choose_spec.trans (n D).choose_spec.symm
  exact ⟨a D R s, b D R s, c D R s⟩

def bounded_differential_witness_of_height_growth : Prop := ∀ D R, HeightGrowthBounds D R → valuative_differential_condition D → ∃ c ≤ F R, norm_sq_mul_pow_le_sum_of_squares (fun h : polynomial_differentiation_condition_1.continuous_differential_condition_4 ∧ valuative_differential_condition D => h.1 D h.2 D.n) c
def bounded_valuation_witness_of_le : Prop := ∀ n R, ContainsSpecialLinear_1 R → n ≤ R → ∃ c ≤ F R, norm_sq_mul_pow_le_sum_of_squares (fun h : polynomial_differentiation_condition_1.differential_valuation_condition_4 => h n) c
def finite_matrix_growth_condition : Prop := ∀ F, GradedFractionGenerators F → PolynomialMethods.valuation_reduction_principle F → prime_finset_condition_6.rel_101 F → AdjointGeneratingTriple.theta_number_field_differential_condition (mem_succ_of_bounded_iteration F)
def finite_matrix_action_condition : Prop := analytic_parameter_condition_3 → ∀ F, GradedFractionGenerators F → PolynomialMethods.valuation_reduction_principle F → AdjointGeneratingTriple.theta_number_field_differential_condition F → bounded_differential_witness_of_height_growth F → bounded_valuation_witness_of_le F → AdjointGeneratingTriple.subfield_valuation_hypothesis_1 (mem_succ_of_bounded_iteration F)
end PolynomialMethods.PolynomialGrowth
