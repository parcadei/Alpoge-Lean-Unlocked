import P.DerivationEqOnTranscendenceBasis_M09272
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ExistsUniqueAlgebraicCoordinateData_M58312
import P.IrreducibilityBoundsOfStandardGrowth_M12420
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration PowerSeries
namespace projections_preserve_neg_eigenspace
variable {n l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A : Type} [CommRing A] {Z : complex_coordinate_condition n A}
end projections_preserve_neg_eigenspace
theorem ideal_condition_of_automorphic_norm (exists_bounded_degree_coefficients : automorphic_norm_condition_1) : power_series_projection_bifiltration := fun s => by
  obtain ⟨c, c0, g⟩ := irreducibility_bounds_of_standard_growth s.hH.1
  refine ⟨c, c0, ?_⟩
  rintro p e rfl l R _
  obtain ⟨projection_eq_of_bracket_eq_zero, g⟩ := g p e.μ e.v.hp.1 l fun i => by
    have := e.hH.2.2 i
    have := (e.s.w i).2
    rw [abs_le]; omega
  exact projections_preserve_neg_eigenspace.adic_descent_of_monomial_circuit e.toHomogeneousMonomialCircuit e.v.hp.1 projection_eq_of_bracket_eq_zero (exists_bounded_degree_coefficients.2 p e).2.2.1 g
end finite_scale_index.PadicLieComparison
