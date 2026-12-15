import P.PolynomialHeightLePowTwo_M18451
import P.CombinedGrowthEstimate_M06860
import P.ExplicitConstantsOfJetBound_M21910
import P.PadicMatrixLocalExactness_M06156
import P.ComputableConstNat_M74652
import P.ComputableNatMul_M45002
import P.FilteredModelLiftBaseBound_M50947

namespace w_arith.AllDegreesForm_1.Bounded_1
open LieFactorIsomorphism NumberField E.finite_set_log_bound
open AbcStatement_1 (tower_1)

def tower_index_1 (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (4 * k + 160)
def number_field_size_bound_2 : ℕ → ℕ → ℕ := combined_growth_bound_1 tower_index_1
def arithmetic_growth_function_1 : ℕ → ℕ := diagonal_growth_bound_3 number_field_size_bound_2

open CommonFormallyEtaleHypersurfaceChart.computability_condition_18 in
theorem computable_number_field_bounds : (Computable fun q : ℕ × ℕ => number_field_size_bound_2 q.1 q.2) ∧ Computable arithmetic_growth_function_1 :=
  have h : Computable tower_index_1 := computable_polynomial_part_pow (.const 2) (computable_polynomial_part_pow (.const 2) (computable_polynomial_part_pow (.const 2)
    (computable_nat_add_3 (com_126 (.const 4) computable_id_1) (.const 160))))
  ⟨computable_combined_growth_bound h, computable_diagonal_combined_growth h⟩

variable (slope : AlmostSuperadditiveObservable)
include slope

theorem number_field_polynomial_bound_spec_1 : polynomial_height_bound_5 tower_index_1 := by
  intro F _ _ ι κ _ _ n s k J hι hκ hn hnk hs blo_104
  have one : k ≤ 2 ^ (k + 20) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have exi_138 : 36 * (k + 20) + 460 ≤ 2 ^ (4 * k + 160) := by
    have := Nat.lt_two_pow_self (n := 4 * k)
    rw [pow_add]
    omega
  have factor : polynomial_degree_bound_sequence n k k ≤ tower_index_1 k := triple_place_condition.filtered_model_lift_absorb
    (model_lift_of_degree_bound (by omega) hn (hnk.trans one) one (triple_place_condition.filtered_model_lift_of_le_pow_1 one (by omega))) exi_138
  have exponent : polynomial_height_bound_2 n ≤ tower_index_1 k :=
    triple_place_condition.filtered_model_lift_of_le_pow_1 (y := 2 ^ (4 * k + 160)) (polynomial_height_le_pow_two hn (hnk.trans one)) (by omega)
  refine height_bound_with_error.ExplicitInequalities_1.iterate_field_degree_condition.arithmetic_polynomial_bound_mono (polynomial_degree_height_estimate slope hn hnk F ι κ s k J hι hκ hs le_rfl ?_) factor
  exact (((discriminant_and_growth_bounds _ F).2.1 _ _ factor).trans ((vojta_conjecture_holds_2 F).2.2.2.1 _ _ exponent)).trans blo_104

theorem explicit_integral_bound : uniform_integral_parameter_bound number_field_size_bound_2 :=
  combined_growth_estimate (number_field_polynomial_bound_spec_1 slope)

open PlaneModel_1 in
theorem explicit_number_field_polynomial_bound : integral_bound_condition_3 arithmetic_growth_function_1 :=
  diagonal_combined_growth_bound (number_field_polynomial_bound_spec_1 slope) placewise_absolute_value_bound_holds_1
    (tower_height_condition_of_extension_bounds integral_integer_criterion_1 number_field_extension_condition_holds_9 (intermediate_field_height_of_extension number_field_extension_condition_holds_9) placewise_absolute_value_bound_holds_1 exists_cleared_numerator) height_bound_or_specialized_root
    exists_denominator_of_polynomial_relation prime_ideal_approximation

theorem explicit_inequalities_ackermann : height_bound_with_error.ExplicitInequalities_1.coset_bound_condition fun g => ack 12 (g + 5) :=
  (Variants_1.number_field_valuation_comparison_condition_1.sharp_mordell_all_with_iff_growth (number_field_polynomial_bound_spec_1 slope)).mono (vojta_bound_le_ackermann fun j => by
    have h : 4 * j + 160 ≤ 2 ^ (j + 180) := by
      have := Nat.lt_two_pow_self (n := j)
      rw [pow_add]
      omega
    exact tower_monotone 3 (h.trans (Nat.pow_le_pow_right two_pos (self_le_tower 4 _))))

theorem logarithmic_estimate_holds : real_log_bound_condition_1 := (Variants_1.number_field_valuation_comparison_condition_1.log_and_finite_bounds_of_curve_bounds (number_field_polynomial_bound_spec_1 slope)).1

end w_arith.AllDegreesForm_1.Bounded_1
