import P.ScaledFromColsWeightLe_M34315
import P.PadicComplexValuationPartialDeriv_M44838
import P.GeneratedFunctionAlgebra_M06266

set_option autoImplicit false
namespace PolynomialMethods.FiniteVariableFamily
variable {F : ℕ → ℕ} (g : GradedFractionGenerators F)
theorem height_bound_of_product_dimension {h i n R : ℕ} {P : ℕ → Prop} (x : @determinant_product_equations (scaled_from_cols_weight_le g) _ ((WeightedIrreducibilityBounds n).eve_100 .top) (arithmetic_function_family_of_intertwining h) WeightedIrreducibilityBounds P) (l : n ≤ R) (e : 7 * h ≤ i) :
    ∃ c ≤ mem_succ_of_bounded_iteration^[i] F R, P c := (@determinant_product_equations.differential_elimination_bound (scaled_from_cols_weight_le g) _ _ R _ _ _ x ⟨l, trivial⟩).imp fun _ a => ⟨le_trans a.1 (pullback_height_le_iterate g e R), a.2⟩
theorem uniform_points_aux (h : @finite_scale_index.polynomial_differentiation_condition_1.matrix_measure_condition_3 (scaled_from_cols_weight_le g)) : X.scale_dominance_valuation_extension (mem_succ_of_bounded_iteration^[784] F) := fun n _ _ l => height_bound_of_product_dimension g (h n) l (by decide)
theorem exists_exponential_counting_parameters (h : @finite_scale_index.polynomial_differentiation_condition_1.bounded_presentation_pair_estimates (scaled_from_cols_weight_le g)) : X.finite_fiber_closure (mem_succ_of_bounded_iteration^[784] F) := fun n _ _ l => height_bound_of_product_dimension g (h n) l (by decide)
theorem chart_comparison_of_graded_generators (h : @finite_scale_index.polynomial_differentiation_condition_1.measurable_matrix_condition (scaled_from_cols_weight_le g)) : X.differential_growth_condition (mem_succ_of_bounded_iteration^[784] F) := fun n _ _ l => height_bound_of_product_dimension g (h n) l (by decide)
end PolynomialMethods.FiniteVariableFamily
