import P.TowerMonotone_M03846
import P.DerivationsOfTranscendenceBasis_M12838
import P.ExistsIntegralTraceDenominator_M09985
import P.AdjoinInvEqAdjoin_M35897
import P.CurveIntegralityCorollary_M06321
import P.IntegralConditionOfPolynomialBounds_M84528
import P.MajorantIterateMono_M46960
import P.InitialBoundOfGrowth_M67976
import P.LogarithmicBoundOfGrowth_M04335
import P.DegreeAndGrowthConditions_M02883
import P.ArithmeticPolynomialPrinciple_M18308

namespace w_arith.IntegerArithmetic
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds Corollaries_1 Corollaries_1.Curves_1 Corollaries_1.DifferentialMatrixModel

structure IntegralityAndDegreeGrowthBounds (A B C : ℕ → ℕ) : Prop where
  polynomial_integrality_3 : Integral.growth_function_condition A
  degree : unary_growth_condition_1 B
  energy_gap_le_perturbed_norm_sq : nat_function_growth_condition_2 B
  growth_condition_polynomial_size_bound : Integral.padic_coordinate_fiber_bound_spec C
  line : DedekindExtensions_1.extension_degree_condition_1 (C 0)
  projective_valuation_criterion : DedekindExtensions_1.planar_general_position_card_bound (C 0)
  zero_constant_condition : ArithmeticHeights_1.almost_collinear_or_cospherical (C 0)

theorem integral_degree_bounds_of_theta_loci {G A B C : ℕ → ℕ} (h : Num_100 G) (frames : degree_height_bound_condition G G) (hA : theta_locus_at 1 (jump_1^[1] G) A)
    (hB : theta_locus_at 5 (jump_1^[1] G) B) (hC : theta_locus_at (0 + 1) (jump_1^[6] G) C) : IntegralityAndDegreeGrowthBounds A B C := by
  have integral : Integral.integral_height_condition_2 := Integral.integral_condition_of_trace lift_bound
    (absolute_value_valuation_compatible_1 curve_absolute_value_compatibility curve_integrality_corollary) (tower_pairing_reduction_holds curve_integrality_corollary) curve_integrality_corollary
  have up : ∀ i k n, k + i ≤ n → theta_locus_at k (jump_1^[i] G) (jump_1^[n] G) := fun i k n hn => ⟨h.prime_power_window_iterate_jump_1 i, fun b => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← Function.iterate_add_apply]
    exact h.iterate_jump_le_add (k + i) j b⟩
  have first : ∀ n, 1 ≤ n → degree_bound_condition_1 (jump_1^[n] G) := fun n hn =>
    (degree_and_growth_conditions (by simpa only [Function.iterate_zero_apply] using up 0 1 n hn)).2 frames
  have c₆ := (Curves_1.integral_condition_of_polynomial_bounds _ _ (up 1 5 6 le_rfl)).2 (first 1 le_rfl)
  have c := (Curves_1.integral_condition_of_polynomial_bounds _ _ hB).2 (first 1 le_rfl)
  have f₆ := first 6 (by norm_num)
  have d := ArithmeticHeights_1.dedekind_extension_property_7 _ _ hC f₆ c₆.1 c₆.2
  exact ⟨(integral _ _ hA).2.1 (first 1 le_rfl), c.1, c.2, (integral _ _ hC).2.2 c₆.2, d.1, d.2,
    ArithmeticHeights_1.initial_bound_of_growth hC.lift f₆ c₆.1 c₆.2⟩

theorem exists_arithmetic_estimate_threshold : IntegralityAndDegreeGrowthBounds (fun g => ack 7 (g + 5)) (fun g => ack 11 (g + 5)) fun g => ack 12 (g + 5) :=
  integral_degree_bounds_of_theta_loci arithmetic_dimension_prime_power_window V.number_field_polynomial_2.arithmetic_polynomial_principle.1 (theta_locus_ackermann arithmetic_dimension_prime_power_window arithmetic_dimension_le_iterate 1 1 rfl)
    (theta_locus_ackermann arithmetic_dimension_prime_power_window arithmetic_dimension_le_iterate 5 1 rfl) (theta_locus_ackermann arithmetic_dimension_prime_power_window arithmetic_dimension_le_iterate (0 + 1) 6 rfl)

theorem ackermann_growth_condition : unary_growth_condition_1 fun g => ack 11 (g + 5) := exists_arithmetic_estimate_threshold.degree

theorem ack_growth_condition : nat_function_growth_condition_2 fun g => ack 11 (g + 5) := exists_arithmetic_estimate_threshold.energy_gap_le_perturbed_norm_sq

theorem ackermann_integrality_bound : Integral.growth_function_condition fun g => ack 7 (g + 5) := exists_arithmetic_estimate_threshold.polynomial_integrality_3

theorem ack_integral_bound : Integral.padic_coordinate_fiber_bound_spec fun g => ack 12 (g + 5) := exists_arithmetic_estimate_threshold.growth_condition_polynomial_size_bound

theorem degree_bound_zero_extension_condition : DedekindExtensions_1.extension_degree_condition_1 (ack 12 5) := by
  have h := exists_arithmetic_estimate_threshold.line
  beta_reduce at h
  rwa [Nat.zero_add] at h

theorem degree_bound_zero_dedekind_condition : DedekindExtensions_1.planar_general_position_card_bound (ack 12 5) := by
  have h := exists_arithmetic_estimate_threshold.projective_valuation_criterion
  beta_reduce at h
  rwa [Nat.zero_add] at h

theorem degree_bound_zero_height_condition : ArithmeticHeights_1.almost_collinear_or_cospherical (ack 12 5) := by
  have h := exists_arithmetic_estimate_threshold.zero_constant_condition
  beta_reduce at h
  rwa [Nat.zero_add] at h

end w_arith.IntegerArithmetic
