import P.IsTermOrderedIsoMulInv_M12143
import P.ContDiffAndPolynomialOfLinearGenerator_M90223

set_option autoImplicit false
namespace PolynomialMethods.J
open finite_scale_index
variable {F : Sc} {D : IsHypersurfacePresentation} {R : ℕ}
def object_condition (F : Sc) : Prop := ∀ R, A 9 R ≤ F R
theorem hierarchy_le_of_domain_vector (g : GradedFractionGenerators F) : object_condition F := g.le
theorem differential_order_iff_re_im : K.field_valuation_hypothesis ℂ := K.P.cont_diff_and_polynomial_of_linear_generators ℂ
theorem real_field_valuation_condition : K.field_valuation_hypothesis ℝ := K.P.cont_diff_and_polynomial_of_linear_generators ℝ
theorem pair_eq_code_of_equality (g : FixedFieldGeneratorBounds F) {k : ℕ} (R : ℕ) (h : k ≤ 13 := by decide) : ack k R ≤ F R := (ack_mono_left R h).trans (g.pair_eq_code_of_equality R)
theorem height_growth_bounds_iterate (g : GradedFractionGenerators F) (s : HeightGrowthBounds D R) (j : ℕ) : HeightGrowthBounds D (F^[j] R) := linearized_chart_bound s (iterate_le_succ_level g j.zero_le R)
theorem bounded_iteration_eq_apply_iterate (F : Sc) (R : ℕ) : mem_succ_of_bounded_iteration F R = F (F^[98] R) := Function.iterate_succ_apply' F 98 R
theorem bounded_iteration_eq (F : Sc) (R : ℕ) : mem_succ_of_bounded_iteration F R = F (F (F^[97] R)) := (bounded_iteration_eq_apply_iterate F R).trans (congrArg F (Function.iterate_succ_apply' F 97 R))
theorem bounded_iteration_eq_iterate (F : Sc) (R : ℕ) : mem_succ_of_bounded_iteration F R = F (F (F (F^[96] R))) := (bounded_iteration_eq F R).trans (congrArg (F <| F ·) (Function.iterate_succ_apply' F 96 R))
theorem arithmetic_family_of_base (b : ContainsSpecialLinear_1 R) : Ari_100 3 R := ⟨by decide, dvd_rfl, le_trans (by decide) b⟩
theorem add_two_le_growth (g : GradedFractionGenerators F) (R : ℕ) : R + 2 ≤ F R :=
  (show R + 2 ≤ A 1 R from le_trans (by omega) (add_lt_ack 6 R).le).trans ((NumberFieldPolynomials_5.level_bound_mono (by decide)).trans (g.le R))
theorem graded_fraction_generator_bound (g : GradedFractionGenerators F) {j : ℕ} (h : j ≤ 882 := by decide) : A j (F R) ≤ mem_succ_of_bounded_iteration F R := NumberFieldPolynomials_5.auxiliary_value_le_iteration_bound g h
end PolynomialMethods.J
