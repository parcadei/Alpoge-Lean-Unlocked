import P.IdealMatrixCompatibility_M86741
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.UniformPrimeMatrixCondition_M78803
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix
def ideal_matrix_hypothesis : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 14)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D _ p _} e _ => ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ (P P' : WittCoordinateLift e) b x h k x' h' k' Y,
  P.a ∈ exists_subgroup_matrix_decomposition D p 3 → DifferentialWeierstrassCoordinates a P x h k → rational_matrix_point_condition P P' → DifferentialGeneratingSystem P' h' b → matrix_lift_condition a (Ideal.span {(p : e.W)}) x x' Y → valuation_transform_condition e.H ⊤ k' →
  RingBifiltration e.H e.μ k' → h' * (k' * Y).map e.W.subtype = h * k.map e.W.subtype →
  ∃ Q, Eq P' Q ∧ Q.a ∈ exists_subgroup_matrix_decomposition D p 3 ∧ matrix_congruent_at_level (3 * M ^ 2) P.a Q.a ∧ DifferentialWeierstrassCoordinates a Q x' h' k'
end finite_scale_index.RankedValueSpace
