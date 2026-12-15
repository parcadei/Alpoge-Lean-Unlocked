module
public import P.IntegralHeightCondition_M15122
public import P.ExtensionDegreeCondition_M36008
public import P.EffectiveResolutionBounds_M80188
public import P.Jump_M35996

@[expose] public section

namespace Corollaries_1.IntegralityAndDegreeGrowthBounds
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds Corollaries_1.DifferentialMatrixModel

def integral_index_bound : ℕ → ℕ := jump_1^[6] field_computation_bound_1

def integral_bound : ℕ → ℕ := jump_1^[7] field_computation_bound

def integer_integrality_condition_3 : Prop := ∀ G G' : ℕ → ℕ, theta_locus_at 1 G G' →
  ((uniform_arithmetic_bounds_1 G fun g d => G (g + d)) → linear_ideal_degree_growth_condition G') ∧ (degree_height_bound_condition G G → degree_bound_condition_1 G')

theorem prime_power_window_iterate_jump {G : ℕ → ℕ} (h : Num_100 G) : ∀ i, Num_100 (jump_1^[i] G)
  | 0 => h
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact (polynomial_presentation_property _ (prime_power_window_iterate_jump h i)).2.2.1

theorem lift_iterated_jump {G : ℕ → ℕ} (h : Num_100 G) (i k j : ℕ) : theta_locus_at k (jump_1^[i] G) (jump_1^[k + j + i] G) := by
  rw [Function.iterate_add_apply]
  exact (polynomial_presentation_property _ (prime_power_window_iterate_jump h i)).2.2.2.2.2.2.2.2.2.1 k j

theorem computable_parametric_iterate (c : bombieri_lang_height_conjecture) {G : ℕ → ℕ} (h : Computable G) : ∀ i, Computable (jump_1^[i] G)
  | 0 => h
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact c _ (computable_parametric_iterate c h i)

theorem integral_family_conditions (c : bombieri_lang_height_conjecture) (e : computable_field_condition) (fibre : integer_integrality_condition_3) (exists_bounded_integral_vectors : Curves_1.integral_height_condition_2)
    (integral : Integral.integral_height_condition_2) : Computable integral_index_bound ∧ Curves_1.intermediate_field_height_bound_spec integral_index_bound ∧
      Integral.integer_parameter_condition_1 (integral_index_bound 0) ∧ Integral.polynomial_growth_condition_6 integral_index_bound ∧ Integral.growth_function_condition_2 integral_index_bound := by
  have f : linear_ideal_degree_growth_condition (jump_1^[1] field_computation_bound_1) :=
    (fibre _ _ (lift_iterated_jump e.1 0 1 0)).1 (e.2.2 _ fun _ => le_rfl).all.1
  exact ⟨computable_parametric_iterate c e.2.1 6, (exists_bounded_integral_vectors _ _ (lift_iterated_jump e.1 1 5 0)).1 f,
    (integral _ _ (lift_iterated_jump e.1 1 1 4)).1 f⟩

theorem curve_growth_of_frame_bounds {G : ℕ → ℕ} (h : Num_100 G) (frames : degree_height_bound_condition G G) (fibre : integer_integrality_condition_3)
    (exists_bounded_integral_vectors : Curves_1.integral_height_condition_2) (integral : Integral.integral_height_condition_2) (subtype_ext_eq : DedekindExtensions_1.integral_height_condition_2) :
    Curves_1.unary_growth_condition_1 (jump_1^[7] G) ∧ Curves_1.nat_function_growth_condition_2 (jump_1^[7] G) ∧
      Integral.growth_function_condition (jump_1^[7] G) ∧ Integral.padic_coordinate_fiber_bound_spec (jump_1^[7] G) ∧
      DedekindExtensions_1.extension_degree_condition_1 (jump_1^[7] G 0) ∧ DedekindExtensions_1.planar_general_position_card_bound (jump_1^[7] G 0) := by
  have j₁ : theta_locus_at 1 G (jump_1^[1] G) := lift_iterated_jump h 0 1 0
  have h_loc_2467 : theta_locus_at 1 G (jump_1^[6] G) := lift_iterated_jump h 0 1 5
  have h_loc_502 : theta_locus_at 5 (jump_1^[1] G) (jump_1^[6] G) := lift_iterated_jump h 1 5 0
  have h_loc_11798 : theta_locus_at 5 (jump_1^[1] G) (jump_1^[7] G) := lift_iterated_jump h 1 5 1
  have h_loc_12013 : theta_locus_at 1 (jump_1^[6] G) (jump_1^[7] G) := lift_iterated_jump h 6 1 0
  have f₁ := (fibre _ _ j₁).2 frames
  have f₆ := (fibre _ _ h_loc_2467).2 frames
  have c₆ := (exists_bounded_integral_vectors _ _ h_loc_502).2 f₁
  have h_loc_2858 := (exists_bounded_integral_vectors _ _ h_loc_11798).2 f₁
  have i₇ := integral _ _ h_loc_12013
  exact ⟨h_loc_2858.1, h_loc_2858.2, i₇.2.1 f₆, i₇.2.2 c₆.2, subtype_ext_eq _ _ h_loc_12013 f₆ c₆.1 c₆.2⟩

theorem sharp_abc_reduction (c : bombieri_lang_height_conjecture) (e : computable_field_condition_1) (fibre : integer_integrality_condition_3) (exists_bounded_integral_vectors : Curves_1.integral_height_condition_2)
    (integral : Integral.integral_height_condition_2) (subtype_ext_eq : DedekindExtensions_1.integral_height_condition_2) : Computable integral_bound ∧
      Curves_1.unary_growth_condition_1 integral_bound ∧ Curves_1.nat_function_growth_condition_2 integral_bound ∧
      Integral.growth_function_condition integral_bound ∧ Integral.padic_coordinate_fiber_bound_spec integral_bound ∧
      DedekindExtensions_1.extension_degree_condition_1 (integral_bound 0) ∧ DedekindExtensions_1.planar_general_position_card_bound (integral_bound 0) := by
  unfold integral_bound
  exact ⟨computable_parametric_iterate c e.2.1 7, curve_growth_of_frame_bounds e.1 (e.2.2 _ fun _ => le_rfl).all.1 fibre exists_bounded_integral_vectors integral subtype_ext_eq⟩

end Corollaries_1.IntegralityAndDegreeGrowthBounds
