module
public import P.FgAdjoinAndIsTranscendenceBasis_M38282
public import P.PlaneModel_M52733
public import P.DedekindDifferentIdealCondition_M96168
public import P.IntermediateValuationCondition_M26827
public import P.CurveFunctionFieldTensorSelfIsDomain_M90408

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Polynomial IntermediateField w_arith.V
open Corollaries_1.Curves_1 (IsCurveFunctionField DegreeLe_1 joint_arithmetic_bounds Med_100 plane_parametrization_condition valuation_absolute_value_comparison_1 reduced_period_basis_and_differential_laws absolute_value_valuation_compatibility_5 dedekind_extension_property
  exists_bounded_curve_frames_of_valuations BoundedCurveFrames)

def extension_root_condition : Prop := series_determinant_degree_bound → constant_of_mem_all_valuation_subrings → mem_iff_integral_over_adjoin → valuation_descent_condition_1 → intermediate_valuation_condition →
  intermediate_valuation_extension_condition_2 → exists_adapted_basis → intermediate_field_valuation_restriction → continuous_subfield_condition_1 →
  Corollaries_1.Curves_1.absolute_value_valuation_compatibility_5

def polynomial_extension_condition_29 : Prop := dedekind_different_condition → Corollaries_1.Curves_1.dedekind_extension_property

def finrank_add_one_le_twice_genus : Prop := valuation_absolute_value_comparison_1 → reduced_period_basis_and_differential_laws → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  IsCurveFunctionField k K → ∀ t s : K, Transcendental k t → s ≠ 0 → plane_parametrization_condition k t s → plane_parametrization_condition k t (t * s) →
    Module.finrank k⟮t⟯ K + 1 ≤ 2 * Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry k K

def curve_field_generation : Prop := valuation_absolute_value_comparison_1 → reduced_period_basis_and_differential_laws → ∀ (k K : Type) [Field k] [CharZero k] [Field K]
  [Algebra k K], IsCurveFunctionField k K → ∀ t s : K, Transcendental k t → s ≠ 0 → plane_parametrization_condition k t s → plane_parametrization_condition k t (t * s) →
    ∀ σ : Fin (Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry k K) → K, LinearIndependent k σ → (∀ a, plane_parametrization_condition k t (σ a)) →
      adjoin k (insert t (Set.range σ)) = ⊤

def bounded_primitive_element : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (g : ℕ)
  (σ : Fin g → K), Transcendental k t → FiniteDimensional k⟮t⟯ K → adjoin k (insert t (Set.range σ)) = ⊤ →
    ∃ e : ℕ, e ≤ g * Module.finrank k⟮t⟯ K ^ 2 ∧ k⟮t, ∑ a : Fin g, σ a * (e : K) ^ a.val⟯ = ⊤

def intermediate_field_polynomial_condition_54 : Prop := valuation_absolute_value_comparison_1 → reduced_period_basis_and_differential_laws → ∀ g m : ℕ, ∃ n : ℕ, ∀ (k K : Type) [Field k] [CharZero k]
  [Field K] [Algebra k K], IsCurveFunctionField k K → Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry k K = g → ∀ t y : K, Transcendental k t →
    Module.finrank k⟮t⟯ K = m → plane_parametrization_condition k t y → k⟮t, y⟯ = ⊤ →
      ∃ G : k[X][X], Corollaries_1.Curves_1.IntegralProjectiveFamily G t y ∧ DegreeLe_1 G n ∧ G.IsPrimitive

def extension_coefficient_condition : Prop := finrank_add_one_le_twice_genus → curve_field_generation → bounded_primitive_element → intermediate_field_polynomial_condition_54 →
  Corollaries_1.Curves_1.exists_bounded_curve_frames_of_valuations

def intermediate_field_polynomial_condition_72 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (w : Ω[K⁄k]),
  w ∈ joint_arithmetic_bounds k K ↔ is_regular_differential_1 k K w

def intermediate_field_degree_condition_9 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], IsCurveFunctionField k K →
  2 ≤ Corollaries_1.Curves_1.prime_matrix_condition_of_siegel_geometry k K → ∃ t s : K, Transcendental k t ∧ s ≠ 0 ∧ plane_parametrization_condition k t s ∧ plane_parametrization_condition k t (t * s)

def extension_degree_condition_2 : Prop := valuation_extension_condition_153 → valuation_descent_condition_1 → continuous_subfield_condition_1 → intermediate_field_polynomial_condition_72 → intermediate_field_degree_condition_9

def plane_model_of_curve_open_pair : Prop := intermediate_field_degree_condition_9 → valuation_absolute_value_comparison_1 → reduced_period_basis_and_differential_laws → (∃ n, BoundedCurveFrames n) → PlaneModel_1

def intermediate_field_root_condition : Prop := curve_function_field_tensor_self_is_domain → tensor_fraction_base_change → exists_tensor_fraction_derivation → Corollaries_1.Curves_1.invariant_set_absolute_valuation_condition


end w_arith.tower_pairing_criterion
