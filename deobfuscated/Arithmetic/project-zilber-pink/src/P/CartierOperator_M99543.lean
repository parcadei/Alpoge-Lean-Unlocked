import P.ScaledFromColsWeightLe_M34315
import P.TrdegOfIndependentCoordinatePolynomial_M54779
import P.ContDiffAndPolynomialOfLinearGenerator_M90223

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.W.AnalyticPolynomial_2
open Matrix finite_scale_index finite_scale_index.L finite_scale_index.is_adjoint_weight_basis.LocalMatrixAlgebraData Submodule PolynomialMethods.FiniteVariableFamily
open finite_scale_index.W (matrix_sequence_congruence valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2)
abbrev CartierOperator (D H : IsHypersurfacePresentation) (t : transform_compatible D.n ℚ) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) : BoundedCoefficientFamily := (WeightedIrreducibilityBounds D).eve_100 ((WeightedIrreducibilityBounds t).eve_100 ((WeightedIrreducibilityBounds H).eve_100 (WeightedIrreducibilityBounds φ)))
variable [Sc] {D H : IsHypersurfacePresentation} {t : transform_compatible D.n ℚ} {φ ψ} {z : complex_coordinate_condition D.n ℝ} {q : ℚ}
theorem rational_bound_of_scaled_adjoint_pair (Y : ScaledAdjointPair_1 D H t φ ψ z q) (tt : t * t = 1) (s₀ : valuative_differential_condition D) : (EtaleSolution (CartierOperator D H t φ) (WeightedIrreducibilityBounds q) 1 ∧ EtaleSolution (CartierOperator D H t φ) (WeightedIrreducibilityBounds q⁻¹) 1) ∧
    (determinant_product_equations (CartierOperator D H t φ) 2 WeightedIrreducibilityBounds fun M : ℕ => rational_matrix_bound_2 M φ) ∧ (determinant_product_equations (CartierOperator D H t φ) 7 WeightedIrreducibilityBounds fun R : ℕ => z ∈ span ℝ (is_adjoint_weight_basis.LocalMatrixAlgebraData.integral_matrix_candidates D t R)) ∧
    ∀ u, u = t ∨ u = φ * ψ → (∀ ω ∈ matrix_sequence_congruence D, ω * u = u * ω) → determinant_product_equations (CartierOperator D H t φ) 12 WeightedIrreducibilityBounds fun c : ℕ => ∀ D' ι N X, bounded_presentation_embedding D D' ι N X →
      ∃ t', t' * ι = ι * u ∧ (∀ ω ∈ matrix_sequence_congruence D', ω * t' = t' * ω) ∧ rational_matrix_bound_2 ((N + 2) ^ c) t' := by
  have k := fun R (s : (CartierOperator D H t φ).p R) => Pol_101.rational_bound_of_scaled_adjoint_pair (height_growth_bounds_iff.1 s.1).1 K.box_parametrization_principle.arithmetic_valuation_condition_holds K.box_parametrization_principle.number_field_valuation_property_holds Y tt (height_growth_bounds_iff.1 s.1).2.1 (height_growth_bounds_iff.1 s.2.2.1).2.1
    (iterated_ideal_bounds_iff.1 s.2.1) (iterated_ideal_bounds_iff.1 s.2.2.2)
  refine ⟨⟨⟨fun R s => ⟨(k R s).1.2.1.trans (FiniteVariableFamily.generated_subring_le 1 R), (k R s).1.2.2.1.trans (FiniteVariableFamily.generated_subring_le 1 R)⟩⟩, 
    ⟨fun R s => (WeightedIrreducibilityBounds q⁻¹).mono (graded_fraction_filtration_bound (AckermannBounds_1.dependent_inv (k R s).1.1)) (FiniteVariableFamily.generated_subring_le 1 R)⟩⟩,
    .reindex_bounded_family (exists_common_matrix_denominator φ) fun R s => ⟨_, FiniteVariableFamily.generated_subring_le 2 R, (k R s).2.2.1.2.1⟩, .reindex_bounded_family Y.bounded_complexity_polynomial_locus fun R s => ⟨_, FiniteVariableFamily.generated_subring_le 7 R, (k R s).2.2.2⟩,
    fun u e c => .reindex_bounded_family (is_adjoint_weight_basis.Int_101.ext s₀ c) fun R s => (Pol_101.exists_bounded_commuting_matrix_1 (height_growth_bounds_iff.1 s.1).1 s₀ (height_growth_bounds_iff.1 s.1).2.1 c ?_).imp fun _ h => ⟨h.1.trans (FiniteVariableFamily.generated_subring_le 12 R), h.2⟩⟩
  rcases e with rfl | rfl
  exacts [(k R s).2.2.1.1, (k R s).2.2.1.2.2]
end PolynomialMethods.W.AnalyticPolynomial_2
