import P.TorsionConjecture_M65479
import P.ExistsBoundedRationalWitness_M26497

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.G
open finite_scale_index

def finite_index_condition : Prop := ∀ (D : IsHypersurfacePresentation) R, ContainsSpecialLinear_1 R → projective_point_field_condition D.L R → ∀ U y X, D.SmallRangeSequence U y → D.dyadic_quadratic_valuation_bound U y ≤ D.sd y → fib_100.finite_index_span_condition U X →
  fib_100.finite_index_span_condition (D.subobject_of_weighted_submodule y) ((X + 2) ^ A 9 R)
def graded_vanishing_filtration_bound_1 : Prop := fib_100.derivation_bound_principle fun D D' E e => ∀ R, ContainsSpecialLinear_1 R → E.n ≤ R → ∀ (G : RootCorootAxioms E.n) (X : ℕ), fib_100.finite_index_span_condition G X → (∀ b, fib_100.thi_100 e 0 b ∈ G → b = 0) →
  ∃ N : ℕ, 0 < N ∧ N ≤ (X + 2) ^ A 9 R ∧ ∀ (a : complex_coordinate_condition D.n ℤ) (b : complex_coordinate_condition D'.n ℚ), fib_100.thi_100 e (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) b ∈ G → ∃ t, (N : ℚ) • b = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t
def intermediate_field_matrix_condition_2 : Prop := ∀ n (L : IntegralLieBracket n), ∀ J ∈ homogeneous_system_of_integral_extension L, ∀ J' ∈ prime_quotient_substitution_relations L J, ∀ M R r (θ' : Fin r → DifferentialGeneratingSystem L J' → ℂ) ζ k,
  ProjectiveImageCriterion L J' θ' M R ζ → complex_matrix_condition_4 L J' θ' M ζ k → ∃ θ : Fin r → DifferentialGeneratingSystem L J → ℂ, ProjectiveImageCriterion L J θ M R ζ ∧ complex_matrix_condition_4 L J θ M ζ k
def polynomial_filtration_condition_2 : Prop := PolynomialMethods.F.field_matrix_condition → PolynomialMethods.F.projective_image_growth_condition_1 → finite_index_condition → graded_vanishing_filtration_bound_1 → intermediate_field_matrix_condition_2 → ∀ F, EffectiveMatrixTransfer F → exists_compatible_level_operators F → torsion_conjecture

end PolynomialMethods.G
