import P.Core_M92971
import P.ContDiffAtSmulFderivApply_M99259
import P.NonproportionalOfDistinctUnitResidues_M84046
import P.BoundedAevalOfCommonDenominator_M69567
import P.ExistsQuarticDuplicationMatrix_M43937
import P.Core_M10333
set_option autoImplicit false
open MvPolynomial IntermediateField ValuedFieldExtensions_6 E291425 FieldCoordinates_2 IntegralPolynomials.EffectiveForm_1
open Fintype (card)
noncomputable section
namespace IntegralPolynomialRelations_3.K

theorem valuation_condition_of_identities (ids : independent_tuple_expression_bounds) : valuation_tuple_number_field_condition := by
  intro K σ κ _ _ _ _ g hc a b hs wed_100
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap base_field K).injective
  obtain ⟨τ, _, y, c1, ind, sub, al⟩ := coordinate_function_condition.exists_integer_basis_of_coeff_bound (k := base_field) (Sum.elim a b)
  have c2 := hs.1
  have x : ∀ c {j}, ArithmeticPolynomials_5.Le j (ArithmeticPolynomials_5.T 0 (U c g)) (U c g) := fun c _ => .measure_singleton_eq_zero (ArithmeticPolynomials_5.le_iterate 0 _)
  have symmetric_shear_conjugation := le_upper_bound 0 g
  have g1 : U 0 g + U 0 g ≤ U 1 g := mul_le_succ_bound 0 1 (.add (x 0) (x 0))
  have g2 : U 1 g ≤ U 41 g := root_submonoid_le
  have lift_compatibility_of_intertwining : g + 65536 ≤ U 41 g := add_le_succ_growth 40 g
  have level_subgroup_of_matrix_and_polynomial := ArithmeticPolynomials_5.le_iterate 20 (U 41 g)
  have sz : ∀ l, PolynomialExpressionBound y (U 41 g) (Sum.elim a b l) := fun l => by
    have := (ids K (σ ⊕ κ) τ (U 1 g) (by omega) _ y ind).2.2 (hs.mono (le_upper_bound 1 g)) sub l (FieldCoordinates_2.mem_algebraic_closure_iff_2.2 (al l))
    rwa [growth_comp_add] at this
  have key : ∀ i, a i ≠ 0 → ∃ R : MvPolynomial κ ℤ, Bounded_1 (ArithmeticPolynomials_5.T 20 (ArithmeticPolynomials_5.T 20 (U 41 g))) R ∧
      aeval (fun l => b l / a i) R = 0 ∧ R.coeff 0 ≠ 0 := fun i hi =>
    ArithmeticPolynomials_5.B.homogeneous_pullback_vanishing K τ κ (ArithmeticPolynomials_5.T 20 (U 41 g)) y (fun l => b l / a i) ⟨coordinate_function_condition.algebraic_independent_rat ind, by omega, fun l =>
      ((FieldCoordinates_2.hypersurface_bound_of_jacobian K τ (σ ⊕ κ) (U 41 g) y _ ind (by omega) (by omega) sz).2.1 _ ⟨X (.inr l), X (.inl i), coordinate_function_condition.variable_degree_and_coeff_sum_le (by omega) _,
        coordinate_function_condition.variable_degree_and_coeff_sum_le (by omega) _, by rwa [aeval_X], by rw [aeval_X, aeval_X]; exact mul_div_cancel₀ _ hi⟩).2⟩
      fun O hO => coordinate_function_condition.nonproportional_of_distinct_unit_residues O (wed_100 O (coordinate_function_condition.exists_level_compatible_map (AlgebraicClosure.isAlgebraic ℚ) O hO)) hi
  have polynomial_bound_of_joint_filtration : ArithmeticPolynomials_5.T 20 (ArithmeticPolynomials_5.T 20 (U 41 g)) ≤ U 43 g := bounded_power_estimate (c := 42) (bounded_power_estimate (c := 41) le_rfl)
  have determinant_bounds_of_local_subgroups : 2 * (2 ^ U 43 g).factorial ≤ U 44 g := mul_le_succ_bound 43 5 (.mul .exists_exponential_counting_parameters (.norm_group_error_le (.pow (j := 0) .exists_exponential_counting_parameters (x 43))))
  have continuous_polynomial_of_lie_reduction : U 44 g ≤ U 90 g := root_submonoid_le
  have matrix_bound_of_auxiliary_estimates : U 44 g ≤ U 91 g := root_submonoid_le
  have is_compatible_lie_extension := Nat.factorial_pos (2 ^ U 43 g)
  refine ⟨(2 ^ U 43 g).factorial, is_compatible_lie_extension, by omega, fun α β h => ?_⟩
  obtain ⟨hi, hf⟩ := coordinate_function_condition.both (α := α) (β := β) (G := 2 ^ U 43 g) fun i e => by
    obtain ⟨p, q⟩ := coordinate_function_condition.spec (k := base_field) (z := Sum.elim a b) (z' := Sum.elim α β) (fun P p => h p) (.inl i) .inr e
    obtain ⟨R, r1, r2, add_le_mul_add_div⟩ := key i p
    exact ⟨R, r1.2.trans (Nat.pow_le_pow_right two_pos polynomial_bound_of_joint_filtration), q R r2, add_le_mul_add_div⟩
  refine ⟨hi, fun q => hf q.1, fun ha => ?_⟩
  have m := infinite_place_power_estimate (b := β) ha unit_log_bound 0 0 _ is_compatible_lie_extension (fun v => ⟨(), by rw [pow_zero, map_one, one_mul]; exact hi v⟩)
    fun O => ⟨(), by rw [pow_zero, map_one, one_mul]; exact hf O.1⟩
  generalize (2 ^ U 43 g).factorial = N at m determinant_bounds_of_local_subgroups
  have l1 := Real.log_natCast_nonneg N
  have exists_square_decomposition_of_quartic := Real.log_le_self (Nat.cast_nonneg N)
  have exi_119 : (2 : ℝ) * N ≤ U 91 g := by exact_mod_cast determinant_bounds_of_local_subgroups.trans matrix_bound_of_auxiliary_estimates
  have exists_affine_fourth_power_repr := affine_height_nonneg_2 β
  simp only [Nat.cast_zero, zero_mul, add_zero] at m
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at m
  linarith

end IntegralPolynomialRelations_3.K
