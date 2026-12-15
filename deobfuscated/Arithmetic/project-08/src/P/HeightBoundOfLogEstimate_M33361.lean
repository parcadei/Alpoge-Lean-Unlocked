import P.TendstoInnerCompletionZero_M51103
import P.IntegralConditionOfPolynomialBounds_M84528
import P.InitialBoundOfGrowth_M67976

namespace w_arith.CurveBounds_1
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds Corollaries_1 Corollaries_1.Curves_1 Corollaries_1.DifferentialMatrixModel Polynomial

def strongBound_1 (g : ℕ) : ℕ := ack 18 (g + 5)

def degreeBound_1 : ℕ → ℕ := jump_1^[16] fun b => ack (4 * b + 21) (b + 5)

theorem strong_bound_eq_ack : strongBound_1 = fun g => ack 18 (g + 5) := Eq.refl strongBound_1

theorem degree_bound_eq_iterated_jump : degreeBound_1 = jump_1^[16] fun b => ack (4 * b + 21) (b + 5) := Eq.refl degreeBound_1

theorem computable_strong_bound : Computable strongBound_1 := IntegralIntegers.computable_shifted_ack_1 strong_bound_eq_ack

theorem iterate_sixteen_eq_seven_after_nine {α : Type} (f : α → α) {x y z : α} (hz : z = f^[16] x) (hy : y = f^[9] x) : z = f^[7] y := by
  subst hz hy
  rfl

theorem computable_of_seven_jumps {G B : ℕ → ℕ} (hB : B = jump_1^[7] G) (h : Computable G) : Computable B := by
  subst hB
  generalize 7 = i
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact effective_form_bombieri_lang_height _ ih

theorem degree_bound_eq_iterate : degreeBound_1 = jump_1^[7] iterated_degree_bound_2 :=
  iterate_sixteen_eq_seven_after_nine jump_1 degree_bound_eq_iterated_jump IntegralIntegers.iterated_degree_bound_eq_ack_jump

theorem computable_degree_bound : Computable degreeBound_1 :=
  computable_of_seven_jumps degree_bound_eq_iterate (computable_iterated_degree_bound effective_form_bombieri_lang_height)

theorem strong_bound_theta_locus : theta_locus_at 5 computable_growth strongBound_1 :=
  IntegralIntegers.theta_locus_shifted_ack strong_bound_eq_ack (by norm_num)

theorem log_bound_of_theta_locus {G B : ℕ → ℕ} (h : theta_locus_at 5 G B) (fibre : linear_ideal_degree_growth_condition G) : intermediate_field_height_bound_spec B :=
  (Curves_1.integral_condition_of_polynomial_bounds _ _ h).1 fibre

theorem intermediate_field_growth_strong_bound : intermediate_field_height_bound_spec strongBound_1 := log_bound_of_theta_locus strong_bound_theta_locus computable_growth_spec

structure MordellCountBounds (B : ℕ → ℕ) : Prop where
  degree : unary_growth_condition_1 B
  energy_gap_le_perturbed_norm_sq : nat_function_growth_condition_2 B
  growth_condition_polynomial_size_bound : Integral.padic_coordinate_fiber_bound_spec B
  line : DedekindExtensions_1.extension_degree_condition_1 (B 0)
  projective_valuation_criterion : DedekindExtensions_1.planar_general_position_card_bound (B 0)
  zero_constant_condition : ArithmeticHeights_1.almost_collinear_or_cospherical (B 0)

theorem mordell_bounds_of_prime_power_window {G B : ℕ → ℕ} (hB : B = jump_1^[7] G) (h : Num_100 G) (all : minimal_polynomial_growth_condition G) : MordellCountBounds B := by
  subst hB
  have frames := all.1
  have up : ∀ i k n, k + i ≤ n → theta_locus_at k (jump_1^[i] G) (jump_1^[n] G) := fun i k n hn => ⟨h.prime_power_window_iterate_jump_1 i, fun b => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← Function.iterate_add_apply]
    exact h.iterate_jump_le_add (k + i) j b⟩
  have first : ∀ n, 1 ≤ n → degree_bound_condition_1 (jump_1^[n] G) := fun n hn =>
    (degree_and_growth_conditions (by simpa only [Function.iterate_zero_apply] using up 0 1 n hn)).2 frames
  have c₆ := (Curves_1.integral_condition_of_polynomial_bounds _ _ (up 1 5 6 le_rfl)).2 (first 1 le_rfl)
  have h_loc_2858 := (Curves_1.integral_condition_of_polynomial_bounds _ _ (up 1 5 7 (by norm_num))).2 (first 1 le_rfl)
  have f₆ := first 6 (by norm_num)
  have h_loc_20224 := ArithmeticHeights_1.dedekind_extension_property_7 _ _ (up 6 1 7 le_rfl) f₆ c₆.1 c₆.2
  exact ⟨h_loc_2858.1, h_loc_2858.2, (IntegralIntegers.integral_condition_of_polynomial_bounds _ _ (up 6 1 7 le_rfl)).2.2 c₆.2, h_loc_20224.1, h_loc_20224.2,
    ArithmeticHeights_1.initial_bound_of_growth (up 6 (0 + 1) 7 le_rfl).lift f₆ c₆.1 c₆.2⟩

theorem height_bound_of_log_estimate : MordellCountBounds degreeBound_1 :=
  mordell_bounds_of_prime_power_window degree_bound_eq_iterate IntegralIntegers.prime_power_window_iterated_degree BasicFacts.effective_iterated_degree_bound

theorem ackermann_growth_condition : unary_growth_condition_1 degreeBound_1 := height_bound_of_log_estimate.degree

theorem ack_growth_condition : nat_function_growth_condition_2 degreeBound_1 := height_bound_of_log_estimate.energy_gap_le_perturbed_norm_sq

theorem ack_integral_bound : Integral.padic_coordinate_fiber_bound_spec degreeBound_1 := height_bound_of_log_estimate.growth_condition_polynomial_size_bound

theorem degree_bound_zero_extension_condition : DedekindExtensions_1.extension_degree_condition_1 (degreeBound_1 0) := height_bound_of_log_estimate.line

theorem degree_bound_zero_dedekind_condition : DedekindExtensions_1.planar_general_position_card_bound (degreeBound_1 0) := height_bound_of_log_estimate.projective_valuation_criterion

theorem degree_bound_zero_height_condition : ArithmeticHeights_1.almost_collinear_or_cospherical (degreeBound_1 0) := height_bound_of_log_estimate.zero_constant_condition

theorem field_algebra_of_extension : sharp_uniform_mordell_count := IntegralIntegers.algebraic_and_valuation_conditions.1

theorem valuation_submodule_of_extension_1 : sharp_uniform_mordell_condition := IntegralIntegers.algebraic_and_valuation_conditions.2

theorem exists_integral_projective_quartic_family (F : Type) [Field F] [CharZero F] {c : F} (hc : c ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (t y : K), IsCurveFunctionField F K ∧ 2 ≤ prime_matrix_condition_of_siegel_geometry F K ∧
      IntegralProjectiveFamily (C (C 1) * X ^ 4 - C (X ^ 4 - C c)) t y := by
  have h : Integral.squarefree_degree_or_succ_eq 4 (X ^ 4 - C c : F[X]) :=
    ⟨(separable_X_pow_sub_C c (by norm_num) hc).squarefree, Or.inl natDegree_X_pow_sub_C⟩
  obtain ⟨K, _, _, t, y, -, hK, hm, -⟩ := Integral.field_algebra_condition_7 F 4 (X ^ 4 - C c) 1 (by norm_num) one_ne_zero h.1
    (by rw [natDegree_X_pow_sub_C]; norm_num)
  exact ⟨K, _, _, t, y, hK, Integral.number_field_absolute_value_bound_27 (absolute_value_valuation_compatible_1 curve_absolute_value_compatibility curve_integrality_corollary) (tower_pairing_reduction_holds curve_integrality_corollary)
    curve_integrality_corollary F K 4 _ 1 t y le_rfl one_ne_zero h hK hm, hm⟩

end w_arith.CurveBounds_1
