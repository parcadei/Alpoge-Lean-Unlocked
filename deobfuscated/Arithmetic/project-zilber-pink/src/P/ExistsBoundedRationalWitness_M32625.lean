import P.ValuationGrowthHypotheses_M15421
import P.OrthogonalMatrixSplitting_M54230

set_option autoImplicit false
namespace PolynomialMethods_1
open finite_scale_index

def valuative_matrix_condition_2 : Prop := Nonempty DerivationEmbeddingInvariance
def tensor_valuation_set : Prop := ∀ _ : Unit, matrix_differential_hypothesis_1
theorem exists_bounded_rational_witness (h : analytic_matrix_data.splitting_analytic_polynomial_bound) : valuative_matrix_condition_2 := ⟨⟨fun D => (h D).some⟩⟩
theorem exists_int_of_linear_tests (g : ValuationGrowthHypotheses) (S : DerivationEmbeddingInvariance) (e : is_admissible_theta_system S) (h : weighted_degree_sequence_condition S) : tensor_valuation_set := fun _ => g ⟨S, e, h⟩

end PolynomialMethods_1
