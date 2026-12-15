import P.ArithmeticSchemeConditionHolds_M46280
import P.TorusApproximationOfLinearMaps_M29564
import P.ResidueMatrixBound_M69575
import P.MatrixConditionOfFactorialBound_M41256
import P.IntegralConditionOfDvd_M39478
import P.ExistsAnalyticInverseAdd_M27204
import P.ProjectiveMatrixDescent_M33288
import P.MatrixHeightConst_M31490
import P.PlaneInterpolationBound_M72094
import P.ExistsBoundedHomFamily_M68036
import P.PresentationSupportRestriction_M97644
import P.ExistsPolynomialGrowthMultiple_M82562

namespace NumberFieldEmbeddings_1

variable {β : ℕ → ℕ}

theorem lattice_matrix_height_condition.computable_bound_of_matrix_height (h : lattice_matrix_height_condition β) (hβ : Computable β) : lattice_matrix_number_field_condition β :=
  computable_bound_of_finite_matrix hβ number_field_matrix_spec arithmetic_scheme_condition_holds_3 (computable_of_matrix_height hβ h) (matrix_condition_of_stronger_condition finite_group_factorial_bound)

theorem lattice_matrix_height_condition.period_height_of_matrix_condition (h : lattice_matrix_height_condition β) (hβ : Computable β) : arithmetic_matrix_condition_15 β :=
  computable_of_matrix_height_2 hβ matrix_condition_of_factorial_bound period_matrix_polynomial_height_bound h

theorem lattice_matrix_height_condition.computable_of_matrix_height_1 (h : lattice_matrix_height_condition β) (hβ : Computable β) : matrix_height_condition_8 β :=
  computable_bound_of_number_field_finset hβ residue_matrix_bound_1 number_field_matrix_spec (h.computable_bound_of_matrix_height hβ) (matrix_finset_bound_of_computable hβ (h.period_height_of_matrix_condition hβ))
    exists_bounded_hom_family

theorem computable_of_height_alternative (h : NumberFieldPolynomials_2.ValuationIntegralityCriterion ∨ w_arith.AbelianHeights_1.number_field_arithmetic_condition_5) : number_field_generator_condition_4 :=
  have ⟨_, _, h, level⟩ := exists_polynomial_growth_multiple_1 h
  computable_bound_of_constants fun b => (matrix_height_const h level b).computable_of_matrix_height_1 (.const b)

theorem computable_of_number_field_polynomials (h : NumberFieldPolynomials_2.number_field_polynomial_condition_19) : number_field_extension_condition_35 :=
  computable_bound_of_identity ((matrix_height_id h).computable_of_matrix_height_1 .id)

end NumberFieldEmbeddings_1
