import P.ComputabilityBound_M12264
import P.BaseAndBasicHypotheses_M57016
import P.NumberFieldIdealCriterion_M94351
import P.MordellHeightConditionHolds_M98984
import P.ExplicitMordellEstimate_M96475
import P.GaloisMatrixFactorizationBound_M28363
import P.NumberFieldIdealFinset_M44536
import P.HeightBoundOfLogEstimate_M75264
import P.ValuationGrowthHypotheses_M42263
import P.ValuationApproximationOfDedekind_M03589

namespace w_arith.SmoothCurve_1
open PolynomialLinearAlgebra_1

def number_field_zeta_condition : Prop := ∀ s : ℕ,
  (∀ n ≤ s, sharp_mordell_rank_bound n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (mordell_bound_1 24 s)) ∧ ∀ g, 0 < g →
    (g ≤ s → mordell_bound g s (1 / (s + 1)) (mordell_bound_1 22 s) ∧
      uniform_bound_with_two_nat_three_real_params g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (mordell_bound_1 22 s + 4 * s)) ∧ ∀ n, g + n ≤ s →
    uniform_height_estimate g n s (1 / (s + 1)) (mordell_bound_1 23 s) ∧ uniform_error_estimate g n s (1 / (s + 1)) (mordell_bound_1 23 s + 4 * s)

def field_structure_condition_1 : Prop := ∀ s g : ℕ, 0 < g →
  (g ≤ s → sharp_mordell_bound_with_three_real_params g 0 s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (mordell_bound_1 22 s + 4 * s)) ∧
    ∀ n, g + n ≤ s → sharp_mordell_bound_with_three_real_params g n s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) (mordell_bound_1 23 s + 4 * s)

def field_extension_condition_8 : Prop := ∀ c < (1 : ℝ), ∀ c' B,
  (∀ n : ℕ, 0 < n → ¬ sharp_mordell_bound_with_three_real_params (2 * n + 1 - n.gcd 4) 0 1 c c' B) ∧
    ∀ g r : ℕ, 2 ≤ g → 2 ≤ r → ¬ sharp_mordell_bound_with_three_real_params g 0 r c' c B

theorem computable_bound_eq_mordell_bound : computable_growth_function = mordell_bound_1 24 := by
  rw [computable_growth_function, mordell_bound_1]

theorem sharp_mordell_bounds_of_abs_value_and_growth (T : GeometricAuxiliaryHypotheses) (U : WeightedLevelHypotheses) : number_field_zeta_condition := fun s =>
  ⟨fun n le => polynomial_bound_of_log_bound T U DenseRationalPlaceSystem.absolute_value_condition_6 (by positivity)
      (computable_bound_eq_mordell_bound ▸ (computability_bound_2.2 s n le).2.1),
    fun g pos => ⟨fun le => ⟨field_bound_of_finset_bound T U pos (mordell_growth_condition_holds.2 s g pos le),
        height_one_bound_of_finset_bound T U pos ((is_local_equation_pair.finite_bound_iff_shifted _ _ _ _).1 (mordell_bound_of_le s g pos le))⟩,
      fun n le => ⟨field_bound_of_ideal_bound_1 T U pos (mordell_height_condition_holds.2 s g n pos le).2,
        field_family_bound_of_finset_bound T U pos (explicit_mordell_estimate s g n pos le)⟩⟩⟩

theorem weighted_order_bound_of_geometric (T : GeometricAuxiliaryHypotheses) (U : WeightedLevelHypotheses) : differential_exactness_dedekind_prime_condition ∧ weighted_order_bound :=
  ⟨discriminant_bound_of_bad_places T U DenseRationalPlaceSystem.absolute_value_condition_6 PolynomialLinearAlgebra_1.height_bound_of_log_estimate.1 PolynomialLinearAlgebra_1.height_bound_of_log_estimate.2.1,
    sharp_abc_reduction T Field.IntegralFieldExtensions_1.adjoin_generator_comparison is_local_equation_pair.base_and_basic_hypotheses⟩

theorem finite_evaluation_consequence (T : GeometricAuxiliaryHypotheses) (U : WeightedLevelHypotheses) (V : NumberFieldExtensionHypotheses) : field_structure_condition_1 ∧ field_extension_condition_8 :=
  ⟨fun s g pos => ⟨fun le => (V.absolute_value_condition_95 _ _ _ _ _).1.2 (((sharp_mordell_bounds_of_abs_value_and_growth T U s).2 g pos).1 le).2,
      fun n le => ((V.absolute_value_condition_95 _ _ _ 0 _).2 n).2 (((sharp_mordell_bounds_of_abs_value_and_growth T U s).2 g pos).2 n le).2⟩,
    fun c hc c' B => ⟨fun n pos h => (weighted_order_bound_of_geometric T U).2.1 n pos c hc c' B ((V.absolute_value_condition_95 _ _ _ _ _).1.1 h),
      fun g r hg hr h => (weighted_order_bound_of_geometric T U).2.2 g r hg hr c hc c' B ((V.absolute_value_condition_95 _ _ _ _ _).1.1 h)⟩⟩

theorem branch_index_and_number_field_conditions (T : GeometricAuxiliaryHypotheses) (U : WeightedLevelHypotheses) : branch_index_type ∧ uniform_mordell_bound :=
  ⟨branch_condition_of_linear_algebra T Field.IntegralFieldExtensions_1.adjoin_generator_comparison number_field_ideal_finset PolynomialLinearAlgebra_1.dedekind_norm_condition_of_witt_hypotheses,
    field_bound_of_branch_indices T U Field.IntegralFieldExtensions_1.adjoin_generator_comparison number_field_ideal_criterion_2 PolynomialLinearAlgebra_1.dedekind_norm_condition_of_witt_hypotheses⟩

end w_arith.SmoothCurve_1
