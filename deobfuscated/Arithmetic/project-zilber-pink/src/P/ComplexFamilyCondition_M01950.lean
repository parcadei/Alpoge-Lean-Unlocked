import P.FermionicVacuumRelations_M45729
import P.ExistsBoundedAnnihilatorOfAeval_M35780

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.Z
open finite_scale_index finite_scale_index.Z finite_scale_index.H Matrix
open Module (finrank)
open Height (logHeight₁)
def number_field_matrix_condition_20 : Prop := ∀ (ι : Type) [Fintype ι] (x : ι → ℂ) (f : ℕ → ℕ) (s : ℕ), ContainsSpecialLinear_1 s → (∀ n, PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images 3 n ≤ f n) →
  ∃ i ≤ 2 ^ Fintype.card ι, ∃ I p, differentiable_function_integral_estimate.H.PadicComplexRealization x ∅ ∅ (PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images 1 (f^[i] s)) (f^[i + 1] s) I p
def exponential_parameter_transfer : Prop := ∀ (k : Equ_100) [NumberField k] (s R : ℕ) (w : Fin s → k) (z : k), ContainsSpecialLinear_1 R → s ≤ R → MonicPlaneModel R w z →
  logHeight₁ z ≤ A 1 R * (∑ a, logHeight₁ (w a) + finrank ℚ k)
def valuation_condition_of_height_and_relations : Prop := differentiable_function_integral_estimate.H.absolute_value_growth_function_condition (PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images 20) → exponential_parameter_transfer → absolute_value_condition_2 → boolean_condition → relation_path_condition → archimedean_height_bound → saturation_equivalence_for_tripotent_data → iterated_ratio_polynomial_fraction_bounds → projection_valuation_condition
section
variable (D : IsHypersurfacePresentation) (R b : ℕ)
def arithmetic_matrix_bound_6 : Prop := ∀ q ≤ R, 0 < q → ∀ α, BoundedPolynomialData D q α → ∃ γ ∈ D.norm_kronecker_eq_mul 3, IteratedIdealBounds b (inv_height_bound_iff_mul_mem γ * α)
def matrix_extension_condition_3 : Prop := ∀ q ≤ R, 0 < q → ∃ (M a : ℕ) (𝒜 : Fin (a + 1) → transform_compatible D.n ℚ), M + a ≤ b ∧ 𝒜 0 = 1 ∧ Sig_100 M 𝒜 ∧ (∀ i, IteratedIdealBounds b (𝒜 i)) ∧
  ∀ α, BoundedPolynomialData D q α → ∃ i, ∃ δ ∈ D.norm_kronecker_eq_mul 3, α = inv_height_bound_iff_mul_mem δ * 𝒜 i
variable {D}
def graded_family_bound_1 (C : D.LevelIndexedCoordinateFamily) (c : ℕ) : Prop := ∀ y (k : Equ_100) [NumberField k] (r : ℝ), C.GeneratedFunctionAlgebra k y → measure_regular_on C k y r →
  C.arithmetic_point_condition k y ((finrank ℚ k + 2) ^ c * (r + 1))
end
variable (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance)
def number_field_absolute_value_condition_2 := multivariate_polynomial_condition_29.valuation_derivation_principle F arithmetic_matrix_bound_6
def complex_family_condition := multivariate_polynomial_condition_29.valuation_derivation_principle F matrix_extension_condition_3
def polynomial_matrix_complexity_of_height_growth : Prop := ∀ D R, HeightGrowthBounds D R → ∃ c, PolynomialMatrixComplexityBounds (S.C D) c F (F R)
def number_field_matrix_condition_6 : Prop := ∀ D R, HeightGrowthBounds D R → graded_family_bound_1 (S.C D) (F R)
def prime_matrix_condition_22 : Prop := ∀ F, GradedFractionGenerators F → PolynomialMethods.valuation_reduction_principle F → multivariate_polynomial_condition_29.analytic_matrix_condition_5 F → number_field_absolute_value_condition_2 (mem_succ_of_bounded_iteration F)
def number_field_polynomial_estimate_34 : Prop := ∀ F, GradedFractionGenerators F → number_field_absolute_value_condition_2 F → complex_family_condition (mem_succ_of_bounded_iteration F)
def rational_matrix_condition_1 : Prop := ∀ F S, GradedFractionGenerators F → ExplicitInequalities_1 F S → PolynomialMethods.valuation_reduction_principle F → multivariate_polynomial_condition_29.smooth_continuity_condition_2 F → multivariate_polynomial_condition_29.differential_continuity_condition_36 F → multivariate_polynomial_condition_29.summable_orbit_majorant_condition F → multivariate_polynomial_condition_29.number_field_valuation_bound F S → multivariate_polynomial_condition_29.polynomial_condition_over_number_field F S → multivariate_polynomial_condition_29.chart_jacobian_lower_bound F S →
  complex_family_condition F → polynomial_matrix_complexity_of_height_growth (mem_succ_of_bounded_iteration F) S
def integral_matrix_condition_35 : Prop := even_theta_relations_valuation_condition → ∀ F S, GradedFractionGenerators F → polynomial_matrix_complexity_of_height_growth F S → number_field_matrix_condition_6 (mem_succ_of_bounded_iteration (derivation_finset_prod (mem_succ_of_bounded_iteration F))) S
end PolynomialMethods.Z
