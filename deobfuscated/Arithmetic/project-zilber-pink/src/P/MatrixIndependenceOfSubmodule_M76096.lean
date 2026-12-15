import P.RationalMatrixExtensionMul_M57920
import P.ExistsPositiveTraceRatio_M89270
import P.PairingVanishesOfCentralizer_M62553
import P.PadicComplexValuationPartialDeriv_M34438
import P.PadicComplexValuationPartialDeriv_M97688
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis
open Matrix Complex
open W hiding affine_embedding_principle has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators)
open polynomial_differentiation_condition_1 hiding differential_integrality_property cocharacter_analytic_continuation differential_integrality_condition_2 even_theta_independence polynomial_filtration_condition_2 weighted_pullback_formula
theorem matrix_independence_of_submodule_1 (pairing_vanishes_of_centralizer : PolynomialMethods.W.AnalyticMap.centralizer_matrix_submodule_condition) (hTR : monomial_parameter_count_condition) (h_loc_5254 : zilber_pink_height_conjecture) (hFI : polynomial_extension_criterion) (h_loc_9999 : polynomial_witness_bound) (hBC : matrix_submodule_condition_8) (hHK : inverse_and_action_bound_transfer) : theta_level_point_comparison := fun D₀ y₀ t₀ c n => .up (.to_lang_silverman_variety (j := 892)
  ((differential_integral_comparison hTR h_loc_5254 hFI h_loc_9999 hBC hHK D₀ y₀ t₀ c n).imp fun _ ⟨τ, h⟩ => .intro τ (b := ⟨fun _ _ => trivial⟩) h) fun R _ s =>
  ⟨PolynomialMethods.A 892 R, le_refl (PolynomialMethods.A 892 R), .intro () (b := ⟨fun _ _ => trivial⟩) ⟨trivial, fun D ι X t a l b e B Z k f com_109 hf i =>
    PolynomialMethods.W.AnalyticMap.bound_of_presentation_embedding pairing_vanishes_of_centralizer (PolynomialMethods.FiniteVariableFamily.height_growth_bounds_iff.1 s.1.1.1) s.2.1 hBC hHK c (PolynomialMethods.FiniteVariableFamily.transport_matrix_bound.1 s.1.2.1) (fun i => PolynomialMethods.FiniteVariableFamily.iterated_ideal_bounds_iff.1 (s.1.2.2 i))
      D ι X t a l b e i B Z k f com_109 hf⟩⟩)
end finite_scale_index.is_adjoint_weight_basis
