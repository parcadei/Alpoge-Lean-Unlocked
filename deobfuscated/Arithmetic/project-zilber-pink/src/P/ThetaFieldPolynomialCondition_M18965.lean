import P.EquivariantDomainMap_M96860
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.PrimeIntegralCondition_M23623
import P.SeparableMinpolyMatrixCriterion_M87017
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.has_prescribed_valuation_exponents
open Matrix Polynomial IsHypersurfacePresentation
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le Eqv Ari_100 exists_monic_division_degree_bound)
open MatrixReduction (Num_100 WeightedIrreducibilityBounds)
open IntegralValuations_3 (val_166)
open Top (BoundedLieFiltration)
open RankedValueSpace (root_coordinate_condition_2 root_datum_compatible)
variable (D : IsHypersurfacePresentation)
variable {D}
section
variable {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] (e : RankedValueSpace.RationalMatrixAlgebraConditions D C p)
end
def exists_ring_hom_lift_of_is_unit_jacobian : Prop := RankedValueSpace.uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e _ => ∀ M, ∀ a ∈ e.𝒜 M, ∀ (x : a.R →+* e.w.V) (f : Fin e.s.m → a.R),
  IsUnit (x (Matrix.of fun i j => a.d i (f j)).det) → (∀ j, x (f j) ∈ e.ι.range) → ∃ ξ : a.R →+* e.W, e.ι.comp ξ = x
def theta_field_polynomial_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ D, Top.is_admissible_form D → PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.ArithmeticPolynomial_4.CompatibleTorsionAction S D).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds D)) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (k : BoundedLieFiltration) => FiniteDimensional ℚ k ∧ ∀ 𝔱 x δ₀, root_coordinate_condition_2 D 𝔱 x → FilteredValuationUnit D 𝔱 δ₀ → ∃ N, 0 < N ∧
  ∀ q (w : Pad_200 q) u, ¬ q ∣ N → One w (k ⊔ IntermediateField.adjoin ℚ (definable_coordinate_bounds δ₀)) → (S.C D).GaloisLevelCompatibility w.σ x x u → ∃ ψ, root_datum_compatible D 𝔱 ψ ∧
    (∀ M, 0 < M → M.Coprime q → Eqv q M ψ (pairing_condition_of_abs_det_le (u M))) ∧ ∀ (z : complex_coordinate_condition D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 →
      ad D.L ℂ (Complex.I • block_mem_lie_algebra_iff x) *ᵥ z = (k : ℂ) • z → integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses ψ *ᵥ z = a • z → w.ν a = w.ν q ^ k
def theta_field_polynomial_of_even_theta_integrality : Prop := polynomial_family_property_1 → integer_polynomial_root_and_separation_bounds → field_extension_polynomial_condition → analytic_number_field_condition_1 → subfield_polynomial_condition → ∀ S, RankedValueSpace.even_theta_integrality_1 S → theta_field_polynomial_condition S
def intermediate_field_polynomial_condition_37 : Prop := fib_100.integer_exponent_data → fib_100.multivariate_polynomial_condition_29 → polynomial_family_property_1 → integer_polynomial_root_and_separation_bounds → field_extension_polynomial_condition → complex_family_condition → analytic_number_field_condition_1 → integral_specialization_condition_2 → ∀ S, theta_field_polynomial_condition S → RankedValueSpace.even_theta_integrality_condition_1 S
def polynomial_descent_condition_7 : Prop := field_extension_polynomial_condition → separable_minpoly_matrix_criterion → uniform_adic_matrix_torsion_exponent → RankedValueSpace.root_datum_power_lift
variable (C : D.LevelIndexedCoordinateFamily) (l : ℕ) [Fact l.Prime]
end finite_scale_index.has_prescribed_valuation_exponents
