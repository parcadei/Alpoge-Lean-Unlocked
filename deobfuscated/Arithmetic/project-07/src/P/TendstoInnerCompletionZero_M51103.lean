import P.EffectiveIteratedDegreeBound_M56113
import P.PrimePowerWindowVojtaConst_M83583
import P.LogarithmicBoundOfGrowth_M04335
import P.IntegerBoundOfPrimeBound_M18301
import P.MajorantIterateMono_M46960
import P.ExistsIntegralTraceDenominator_M09985
import P.CurveIntegralityCorollary_M06321
import P.AdjoinInvEqAdjoin_M35897
import P.DerivationsOfTranscendenceBasis_M12838
import P.IntegralBasisComparison_M80944

namespace w_arith.IntegralIntegers
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds Corollaries_1 Corollaries_1.Curves_1 Corollaries_1.DifferentialMatrixModel

def genus_integral_bound (g : ℕ) : ℕ := ack 14 (g + 5)

def block_growth : ℕ → ℕ := jump_1^[11] fun b => ack (4 * b + 21) (b + 5)

theorem computable_integral_bound : Computable genus_integral_bound :=
  computable₂_ack.comp (Computable.const 14) (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp

theorem degree_bound_eq_double_jump : block_growth = jump_1 (jump_1 iterated_degree_bound_2) := by
  have h : ∀ {α : Type} (f : α → α) x, f^[11] x = f (f (f^[9] x)) := fun _ _ => rfl
  rw [block_growth, iterated_degree_bound_2, h]

theorem computable_binary_polynomial_bound : Computable block_growth := by
  rw [degree_bound_eq_double_jump]
  exact effective_form_bombieri_lang_height _ (effective_form_bombieri_lang_height _ (computable_iterated_degree_bound effective_form_bombieri_lang_height))

private theorem iterate_one_apply_seven {α : Type} (f : α → α) (x : α) : f^[1] (f (f^[7] x)) = f^[9] x := by
  rw [Function.iterate_one, ← Function.iterate_succ_apply' f 7 x, ← Function.iterate_succ_apply' f 8 x]

private theorem nine_jumps_le_ackermann (G : ℕ → ℕ) (hG : ∀ b, G b ≤ (ack 4)^[5] b) (b : ℕ) :
    jump_1^[1] (jump_1 (jump_1^[7] G)) b ≤ (ack 13)^[5] b := by
  have h_loc_102 := iterate_jump_le_ack hG 9 b
  rw [show (4 + 9 : ℕ) = 13 from rfl] at h_loc_102
  rw [iterate_one_apply_seven]
  exact h_loc_102

private theorem integral_bound_eq_iterated_jump : computable_growth = jump_1 (jump_1^[7] (baseBound_1 E.constantZero_1 blockSize_1)) := rfl

private theorem integral_jump_le_ackermann (b : ℕ) : jump_1^[1] computable_growth b ≤ (ack 13)^[5] b :=
  (Eq.le (congrArg (fun F : ℕ → ℕ => jump_1^[1] F b) integral_bound_eq_iterated_jump)).trans
    (nine_jumps_le_ackermann (baseBound_1 E.constantZero_1 blockSize_1) base_bound_le_ack_iterate b)

theorem theta_locus_at_one : theta_locus_at 1 computable_growth genus_integral_bound := by
  have hG : Num_100 computable_growth := by
    rw [computable_growth]
    exact prime_power_window_vojta_const.jump_1
  refine ⟨hG, fun b => ?_⟩
  have hA := iterate_ack_le_succ 13 5 b
  rw [show (13 + 1 : ℕ) = 14 from rfl, Nat.add_comm 5 b] at hA
  rw [genus_integral_bound]
  exact (integral_jump_le_ackermann b).trans hA

theorem prime_power_window_iterated_degree : Num_100 iterated_degree_bound_2 := by
  have h : Num_100 fun b => ack (4 * b + 21) (b + 5) := ⟨fun _ _ h => ack_le_ack (by omega) (by omega), fun b =>
    ((prime_power_window_vojta_const.2 b).trans (vojta_bound_le_ack b)).trans (ack_le_ack (by omega) le_rfl)⟩
  rw [iterated_degree_bound_2]
  exact h.prime_power_window_iterate_jump_1 9

theorem theta_locus_of_prime_power_window {G : ℕ → ℕ} (h : Num_100 G) : theta_locus_at 1 G (jump_1 G) := ⟨h, fun _ => le_rfl⟩

theorem jump_degree_bound : degree_bound_condition_1 (jump_1 iterated_degree_bound_2) :=
  (degree_and_growth_conditions (theta_locus_of_prime_power_window prime_power_window_iterated_degree)).2 BasicFacts.effective_iterated_degree_bound.1

theorem integral_condition_of_polynomial_bounds : Integral.integral_height_condition_2 :=
  Integral.integral_condition_of_trace lift_bound (absolute_value_valuation_compatible_1 curve_absolute_value_compatibility curve_integrality_corollary) (tower_pairing_reduction_holds curve_integrality_corollary)
    curve_integrality_corollary

theorem integral_prime_estimate_zero : Integral.integer_parameter_condition_1 (genus_integral_bound 0) := ((integral_condition_of_polynomial_bounds _ _ theta_locus_at_one).1 computable_growth_spec).1

theorem integral_weierstrass_bound : IntegralWeierstrassModels.integral_bound_condition_2 (genus_integral_bound 0) :=
  IntegralWeierstrassModels.integer_bound_of_prime_bound integral_prime_estimate_zero

theorem integral_log_height_bound_1 : Integral.polynomial_growth_condition_6 genus_integral_bound :=
  ((integral_condition_of_polynomial_bounds _ _ theta_locus_at_one).1 computable_growth_spec).2.1

theorem growth_condition_polynomial_size_bound : Integral.growth_function_condition_2 genus_integral_bound := ((integral_condition_of_polynomial_bounds _ _ theta_locus_at_one).1 computable_growth_spec).2.2

theorem integral_log_estimate : Integral.cubic_solution_pair_count_bound genus_integral_bound :=
  Integral.logarithmic_bound_of_growth lift_bound _ _ theta_locus_at_one.1
    (fun b => (theta_locus_at_one.1.iterate_pow_le_jump (by norm_num) b).trans
      (by have h := theta_locus_at_one.2 b; rwa [Function.iterate_one] at h)) computable_growth_spec

theorem ackermann_integrality_bound : Integral.growth_function_condition block_growth := by
  rw [degree_bound_eq_double_jump]
  exact (integral_condition_of_polynomial_bounds _ _ (theta_locus_of_prime_power_window prime_power_window_iterated_degree.jump_1)).2.1 jump_degree_bound

theorem algebraic_and_valuation_conditions : sharp_uniform_mordell_count ∧ sharp_uniform_mordell_condition :=
  riemann_roch_dimension curve_absolute_value_compatibility curve_integrality_corollary (tower_pairing_reduction_holds curve_integrality_corollary)

end w_arith.IntegralIntegers
