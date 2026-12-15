import P.AffineLieMorphism_M73150
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ExistsPositiveCoordinateBound_M74784
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.PolynomialIdeal_4
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Lie (ProductFieldAutomorphism)
open growth_subalgebra (G HomogeneousMonomialCircuit SeparatedWeightHypotheses)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : transform_compatible n A}
variable {φ : A →+* A} {u : transform_compatible n A}
theorem irreducibility_bound_of_intertwining (h : growth_subalgebra.valuative_ideal_condition) (h' : growth_subalgebra.ideal_valuation_condition_3) (σ : growth_subalgebra.Std H) : PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds n).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds l).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds H))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 3) PolynomialMethods.Y.WeightedIrreducibilityBounds fun c => 0 < c ∧ CoordinateComplexityBounds H c ∧ AffineLieMorphism H c := by
  obtain ⟨c, c0, κ⟩ := exists_positive_coordinate_bound h σ
  obtain ⟨c', -, a⟩ := h' n l H σ
  refine ⟨c + c', by omega, κ.mono (by omega), fun Λ p F _ _ hp z u g hg => ?_⟩
  have := field_adic_complete F; have := residue_field_alg_closed F
  obtain ⟨h, b, e⟩ := a Λ F (exists_residue_matrix_witness hp z) p 1 hp.two_le (projective_chart_valuation_estimate (is_unit_factorial_of_le_1 (by omega) u)) (fun x => (sub_self (x ^ p)).symm ▸ zero_mem _)
    (one_action_witt_lift (Λ := ⊤)).1 (fun i j o => by rw [not_not.1 fun d => o (one_apply_ne d)]) g hg
  exact ⟨h, b, (mul_one _).symm.trans (e.trans (one_mul _))⟩
end finite_scale_index.period_coordinate_list.PolynomialIdeal_4
