import P.CutOutInWeight_M59887
import P.FieldRangeLeOfRatiosGenerate_M06243

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor
open finite_scale_index.RationalBoxApproximation
open finite_scale_index.analytic_on_complex_ball (has_normalized_inverse_data)

def finite_index_condition : Prop := ∀ D : IsHypersurfacePresentation, ∃ c : ℕ, ∀ U y X, D.SmallRangeSequence U y → D.dyadic_quadratic_valuation_bound U y ≤ D.sd y → fib_100.finite_index_span_condition U X → fib_100.finite_index_span_condition (D.subobject_of_weighted_submodule y) ((X + 2) ^ c)
def finite_index_condition_33 : Prop := F.lie_trace_nondegeneracy → F.polynomial_continuity_condition_17 → F.lie_normalizer_reduction_2 → F.small_range_lie_subspace_laws → fib_100.tagged_matrix_inverse_separation_condition → fib_100.stabilizer_lift_compatibility → finite_index_condition
def dedekind_number_field_condition_21 : Prop := ∀ (D : IsHypersurfacePresentation) Γ, is_arithmetic_subgroup D.L D.y₀ Γ →
  ∃ (r k : ℕ) (u : complex_coordinate_condition D.n ℝ → Fin r → ℂ), SeparatingLiftFamily D Γ k u ∧ ∀ i, has_normalized_inverse_data D k fun y => u y i
def finite_coordinate_condition_3 : Prop := RationalMatrixAlgebraConditions → exists_bounded_signed_level_realization → dedekind_number_field_condition_21

end finite_scale_index.WeightedAutomorphyFactor
