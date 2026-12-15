import P.PeriodUniformization_M86938
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M36881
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
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation)
section
variable {D : IsHypersurfacePresentation} {m : ℕ} (ρ : Fin D.n → transform_compatible m ℚ) (ψ a : transform_compatible m ℚ) (z : transform_compatible m ℝ)
end
def bounded_hypersurface_family (h_arg_2719 : ℕ) (Sₜ : PolynomialMethods.FiniteVariableFamily.BoundedCoefficientFamily) (P : ℕ → ∀ (D : IsHypersurfacePresentation) {m : ℕ}, (Fin D.n → transform_compatible m ℚ) → transform_compatible m ℚ → transform_compatible m ℚ → transform_compatible m ℝ → complex_coordinate_condition D.n ℝ → (Fin 2 → transform_compatible D.n ℚ) →
    (Fin 2 → transform_compatible m ℚ) → ℕ → ℚ → Prop) : Prop := ∀ n m, PolynomialMethods.FiniteVariableFamily.determinant_product_equations ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n).eve_100 ((PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds m).eve_100 (Sₜ))) h_arg_2719 PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (c : ℕ) => ∀ (D : IsHypersurfacePresentation) ρ ψ a z y t e X q, D.n ≤ n →
  LieRepresentationData (m := m) ρ ψ a z y t e X q → P c D ρ ψ a z y t e X q
def matrix_minpoly_condition : Prop := ∀ D₀ m₀ ρ₀ h_loc_16503 a₀ z₀ y₀ t₀ e₀, ModularDivisibilityData (D := D₀) (m := m₀) ρ₀ h_loc_16503 a₀ y₀ z₀ t₀ e₀ → AlgebraicCoordinateData ρ₀ h_loc_16503 z₀ y₀ → ∀ n, PolynomialMethods.FiniteVariableFamily.determinant_product_equations ((PolynomialMethods.FiniteVariableFamily.IntegralMatrixRealization ρ₀ h_loc_16503 a₀ y₀ z₀ t₀ e₀).eve_100 (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n)) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 24) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (c : ℕ) => PolynomialMethods.FiniteVariableFamily.determinant_product_equations ((PolynomialMethods.FiniteVariableFamily.IntegralMatrixRealization ρ₀ h_loc_16503 a₀ y₀ z₀ t₀ e₀).eve_100 (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds n)) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 24) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (q : ℚ) =>
  ∀ D ι X t, valuative_differential_condition D → D.n ≤ n → bounded_presentation_embedding D₀ D ι X X → determinant_product_equations D ι t₀ t → ∃ m ρ ψ a z e, LieRepresentationData (m := m) ρ ψ a z (aeval_eq_zero_iff_of_prime_relation ι y₀) t e ((X + 2) ^ c) q ∧
    ProjectiveBoxChart ρ ψ a z ι ρ₀ h_loc_16503 a₀ z₀ e₀ e ((X + 2) ^ c)
theorem matrix_minpoly_condition.padic_complex_valuation_partial_deriv : matrix_minpoly_condition  → matrix_differential_condition_3  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PolynomialMethods.FiniteVariableFamily.determinant_product_equations.mul_vec_mem_ideal_1 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance matrix_minpoly_condition.coe : Coe (matrix_minpoly_condition ) (matrix_differential_condition_3 ) := ⟨matrix_minpoly_condition.padic_complex_valuation_partial_deriv⟩
def matrix_annihilator_condition : Prop := bounded_hypersurface_family (h_arg_2719 := (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 48)) (Sₜ := PolynomialMethods.FiniteVariableFamily.BoundedCoefficientFamily.top) fun c D m ρ ψ a z _ t e X _ => (∀ h ∈ BoundedCentralizerWitness D, ∃ A, Lift ρ ψ a h A) ∧ (∀ y ∈ D.X, AlgebraicCoordinateData ρ ψ z y) ∧
  (∀ B α i, LieEndomorphismCompatibility D B α → ∃ e', PeriodUniformization ρ ψ a (bifiltration_and_deriv_compatibility_of_over α) (e i) e' ∧ rational_matrix_bound_2 ((X + B + 2) ^ c) e' ∧ ∀ γ ∈ D.norm_kronecker_eq_mul 3,
    pairing_condition_of_abs_det_le γ * α * t i * α⁻¹ = α * t i * α⁻¹ * pairing_condition_of_abs_det_le γ → PeriodUniformization ρ ψ a (bifiltration_and_deriv_compatibility_of_over (pairing_condition_of_abs_det_le γ * α)) (e i) e') ∧
  ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∃ A : transform_compatible m ℤ, A.det ≠ 0 ∧ (ψ⁻¹ * (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A)ᵀ * ψ * multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A).trace ≤ (X + 2) ^ c ∧ multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A * a = a * multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A ∧
    ∀ x, bifiltration_and_deriv_compatibility_of_over (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A) * optional_sum_weight ρ x = optional_sum_weight ρ (arithmeticAction_1 γ x) * bifiltration_and_deriv_compatibility_of_over (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A)
theorem matrix_annihilator_condition.padic_complex_valuation_partial_deriv : matrix_annihilator_condition  → algebraic_dependence_condition_2  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PolynomialMethods.FiniteVariableFamily.determinant_product_equations.mul_vec_mem_ideal_1 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance matrix_annihilator_condition.coe : Coe (matrix_annihilator_condition ) (algebraic_dependence_condition_2 ) := ⟨matrix_annihilator_condition.padic_complex_valuation_partial_deriv⟩
def matrix_minpoly_condition_3 : Prop := prime_power_residue_ring → bounded_presentation_pair_estimates → measure_family_condition → differential_independence_condition_1 → differential_independence_1 → differential_integrality_property → matrix_annihilator_condition
def rank_le_product_rank_add_minpoly_degree : Prop := ∀ D₀ m₀ ρ₀ h_loc_16503 a₀ z₀ y₀ t₀ e₀, ModularDivisibilityData (D := D₀) (m := m₀) ρ₀ h_loc_16503 a₀ y₀ z₀ t₀ e₀ → PolynomialMethods.FiniteVariableFamily.determinant_product_equations (PolynomialMethods.FiniteVariableFamily.IntegralMatrixRealization ρ₀ h_loc_16503 a₀ y₀ z₀ t₀ e₀) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 8) PolynomialMethods.FiniteVariableFamily.Moc_103 fun η => η > 0 ∧ ∀ D ι X t m ρ ψ a z e q,
  bounded_presentation_embedding D₀ D ι X X → determinant_product_equations D ι t₀ t → LieRepresentationData (m := m) ρ ψ a z (aeval_eq_zero_iff_of_prime_relation ι y₀) t e X q → ProjectiveBoxChart ρ ψ a z ι ρ₀ h_loc_16503 a₀ z₀ e₀ e X →
  ∀ B T (α l : Fin 2 → _) (e' : Fin 2 → _) x, (∀ i, LieEndomorphismCompatibility D B (α i) ∧ l i * α i = α i * t i ∧ PeriodUniformization ρ ψ a (bifiltration_and_deriv_compatibility_of_over (α i)) (e i) (e' i)) →
    paired_transform_approximation D (aeval_eq_zero_iff_of_prime_relation ι y₀) t η T l x → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree
theorem rank_le_product_rank_add_minpoly_degree.padic_complex_valuation_partial_deriv : rank_le_product_rank_add_minpoly_degree  → polynomial_minpoly_condition  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PolynomialMethods.FiniteVariableFamily.determinant_product_equations.mul_vec_mem_ideal_1 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance rank_le_product_rank_add_minpoly_degree.coe : Coe (rank_le_product_rank_add_minpoly_degree ) (polynomial_minpoly_condition ) := ⟨rank_le_product_rank_add_minpoly_degree.padic_complex_valuation_partial_deriv⟩
def matrix_minpoly_condition_1 : Prop := ∀ m, PolynomialMethods.FiniteVariableFamily.determinant_product_equations (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds m) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 16) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (c : ℕ) => ∀ (ψ a : transform_compatible m ℚ) (X : ℕ) (u : Fin 2 → transform_compatible m ℝ), ψᵀ = -ψ → ψ.det ≠ 0 → aᵀ * ψ + ψ * a = 0 →
  Irreducible (minpoly ℚ a) → rational_matrix_bound_2 X ψ → rational_matrix_bound_2 X ψ⁻¹ → rational_matrix_bound_2 1 a → -(a * a).trace ≤ X →
  (∀ i, u i ∈ Algebra.adjoin ℝ {bifiltration_and_deriv_compatibility_of_over a} ∧ u i ^ 2 = -1) → (∃ Q : transform_compatible m ℝ, Q.PosDef ∧ (bifiltration_and_deriv_compatibility_of_over a)ᵀ * Q = -(Q * bifiltration_and_deriv_compatibility_of_over a)) →
  ∃ g ≤ m, ∃ (τ : Fin 2 → WittCoordinateLift g) (Z : Fin 2 → Set (upper_half_plane_relation g ℤ)), (∀ i, τ i ∈ SiegelGeometry.exi_130 g ∧
    SiegelGeometry.complex_of_rooted_direction_system (τ i) ∈ Submodule.span ℝ (SiegelGeometry.real_matrix_of_int '' Z i) ∧ ∀ A ∈ Z i, eval_ratio_field_descent A ≤ (X + 2) ^ c ∧ SiegelGeometry.PlaceSpecialization A ∧ ∀ A' ∈ Z i, A * A' = A' * A) ∧
    ∀ (Q j : transform_compatible m ℝ) (e : Fin 2 → transform_compatible m ℚ) (B : ℕ), Q.PosDef → j * bifiltration_and_deriv_compatibility_of_over a = bifiltration_and_deriv_compatibility_of_over a * j → jᵀ * bifiltration_and_deriv_compatibility_of_over ψ + bifiltration_and_deriv_compatibility_of_over ψ * j = 0 →
      (∀ i, e i * e i = e i ∧ (e i)ᵀ * ψ = ψ * e i ∧ a * e i = e i * a ∧ rational_matrix_bound_2 B (e i) ∧ j * bifiltration_and_deriv_compatibility_of_over (e i) = bifiltration_and_deriv_compatibility_of_over (e i) * j ∧
        j ^ 2 * bifiltration_and_deriv_compatibility_of_over (e i) = -bifiltration_and_deriv_compatibility_of_over (e i) ∧ Q * bifiltration_and_deriv_compatibility_of_over (e i) = bifiltration_and_deriv_compatibility_of_over ψ * j * bifiltration_and_deriv_compatibility_of_over (e i)) → (e 0).rank = (e 1).rank →
      (e 0).rank ≤ (e 1 * e 0).rank + (minpoly ℚ a).natDegree → SelfAdjointLieProjection a u j e →
      ∃ φ φ' : Matrix (Fin m ⊕ SiegelGeometry.power_series_order_ideal g) (Fin m ⊕ SiegelGeometry.power_series_order_ideal g) ℚ, auxiliary_matrix_minor ((X + B + 2) ^ c) φ ∧ φ' * φ = fromBlocks (e 0) 0 0 1 ∧
        φ = fromBlocks (e 1) 0 0 1 * φ * fromBlocks (e 0) 0 0 1 ∧ φ.map Rat.cast * fromBlocks j 0 0 (SiegelGeometry.complex_of_rooted_direction_system (τ 0)) =
          fromBlocks j 0 0 (SiegelGeometry.complex_of_rooted_direction_system (τ 1)) * φ.map Rat.cast ∧ ((fromBlocks ψ 0 0 (-J (Fin g) ℚ))⁻¹ * φᵀ *
            fromBlocks ψ 0 0 (-J (Fin g) ℚ) * φ).trace ≤ (X + B + 2) ^ c
theorem matrix_minpoly_condition_1.padic_complex_valuation_partial_deriv : matrix_minpoly_condition_1  → intermediate_field_polynomial_condition_85  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PolynomialMethods.FiniteVariableFamily.determinant_product_equations.mul_vec_mem_ideal_1 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance matrix_minpoly_condition_1.coe : Coe (matrix_minpoly_condition_1 ) (intermediate_field_polynomial_condition_85 ) := ⟨matrix_minpoly_condition_1.padic_complex_valuation_partial_deriv⟩
end finite_scale_index.is_adjoint_weight_basis
