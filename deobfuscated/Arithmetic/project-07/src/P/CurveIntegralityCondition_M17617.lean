module
public import P.IntegralConditionOfPolynomialBounds_M84528
public import P.ComputableParametricIterate_M04792
public import P.PolynomialGrowthOfLift_M82361
public import P.MajorantIterateMono_M24033

@[expose] public section

namespace Corollaries_1.IntegralityAndDegreeGrowthBounds
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds Corollaries_1.DifferentialMatrixModel

theorem curve_integrality_condition : Curves_1.integral_height_condition_2 := Curves_1.integral_condition_of_polynomial_bounds

theorem curve_field_polynomial_condition : Curves_1.polynomial_growth_of_lift := Curves_1.field_polynomial_condition_14

theorem computable_curve_log_bound (c : bombieri_lang_height_conjecture) (e : computable_field_condition) (fibre : integer_integrality_condition_3) :
    Computable integral_index_bound ∧ Curves_1.intermediate_field_height_bound_spec integral_index_bound := by
  have f : linear_ideal_degree_growth_condition (jump_1^[1] field_computation_bound_1) :=
    (fibre _ _ (lift_iterated_jump e.1 0 1 0)).1 (e.2.2 _ fun _ => le_rfl).all.1
  exact ⟨computable_parametric_iterate c e.2.1 6, (Curves_1.integral_condition_of_polynomial_bounds _ _ (lift_iterated_jump e.1 1 5 0)).1 f⟩

theorem curve_growth_of_iterated_jump {G : ℕ → ℕ} (h : Num_100 G) (frames : degree_height_bound_condition G G) (fibre : integer_integrality_condition_3) :
    Curves_1.unary_growth_condition_1 (jump_1^[7] G) ∧ Curves_1.nat_function_growth_condition_2 (jump_1^[7] G) := by
  have j₁ : theta_locus_at 1 G (jump_1^[1] G) := lift_iterated_jump h 0 1 0
  have h_loc_11798 : theta_locus_at 5 (jump_1^[1] G) (jump_1^[7] G) := lift_iterated_jump h 1 5 1
  exact (Curves_1.integral_condition_of_polynomial_bounds _ _ h_loc_11798).2 ((fibre _ _ j₁).2 frames)

theorem computable_curve_growth_bounds (c : bombieri_lang_height_conjecture) (e : computable_field_condition_1) (fibre : integer_integrality_condition_3) :
    Computable integral_bound ∧ Curves_1.unary_growth_condition_1 integral_bound ∧ Curves_1.nat_function_growth_condition_2 integral_bound := by
  unfold integral_bound
  exact ⟨computable_parametric_iterate c e.2.1 7, curve_growth_of_iterated_jump e.1 (e.2.2 _ fun _ => le_rfl).all.1 fibre⟩

theorem computable_integral_log_bounds (c : bombieri_lang_height_conjecture) (e : computable_field_condition) (fibre : integer_integrality_condition_3)
    (integral : Integral.integral_height_condition_2) : Computable integral_index_bound ∧ Curves_1.intermediate_field_height_bound_spec integral_index_bound ∧
      Integral.integer_parameter_condition_1 (integral_index_bound 0) ∧ Integral.polynomial_growth_condition_6 integral_index_bound ∧
        Integral.growth_function_condition_2 integral_index_bound :=
  integral_family_conditions c e fibre Curves_1.integral_condition_of_polynomial_bounds integral

theorem computable_integral_growth_bounds (c : bombieri_lang_height_conjecture) (e : computable_field_condition_1) (fibre : integer_integrality_condition_3)
    (integral : Integral.integral_height_condition_2) (subtype_ext_eq : DedekindExtensions_1.integral_height_condition_2) : Computable integral_bound ∧
      Curves_1.unary_growth_condition_1 integral_bound ∧ Curves_1.nat_function_growth_condition_2 integral_bound ∧
      Integral.growth_function_condition integral_bound ∧ Integral.padic_coordinate_fiber_bound_spec integral_bound ∧
      DedekindExtensions_1.extension_degree_condition_1 (integral_bound 0) ∧ DedekindExtensions_1.planar_general_position_card_bound (integral_bound 0) :=
  sharp_abc_reduction c e fibre Curves_1.integral_condition_of_polynomial_bounds integral subtype_ext_eq

end Corollaries_1.IntegralityAndDegreeGrowthBounds
