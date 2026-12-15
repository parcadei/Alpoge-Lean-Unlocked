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

theorem computable_shifted_ack_1 {B : ℕ → ℕ} {m : ℕ} (hB : B = fun g => ack m (g + 5)) : Computable B := by
  subst hB
  exact computable₂_ack.comp (Computable.const m) (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp

theorem iterate_gap_eq_twice {α : Type} (f : α → α) {x y z : α} (hz : z = f^[11] x) (hy : y = f^[9] x) : z = f (f y) := by
  subst hz hy
  rfl

theorem double_jump_computable {G B : ℕ → ℕ} (hB : B = jump_1 (jump_1 G)) (h : Computable G) : Computable B := by
  subst hB
  exact effective_form_bombieri_lang_height _ (effective_form_bombieri_lang_height _ h)

theorem theta_locus_of_ackermann_bound {G V V' F B : ℕ → ℕ} {k m : ℕ} (small : ∀ b, G b ≤ (ack 4)^[5] b) (hF : F = jump_1 V) (hV : V = V')
    (hV' : V' = jump_1^[7] G) (good : Num_100 V) (hB : B = fun g => ack m (g + 5)) (hm : m = 4 + (k + 8) + 1) :
    theta_locus_at k F B := by
  subst hF hV hV' hm hB
  refine ⟨good.jump_1, fun b => ?_⟩
  rw [← Function.iterate_succ_apply' jump_1 7, ← Function.iterate_add_apply]
  exact ((iterate_jump_le_ack small (k + 8) b).trans (iterate_ack_le_succ _ 5 b)).trans_eq (congrArg (ack _) (Nat.add_comm 5 b))

theorem computable_bound_eq_vojta_jump : computable_growth = jump_1 VojtaEffective_1.vojtaConst_1 := Eq.refl computable_growth

theorem vojta_const_eq_bound : VojtaEffective_1.vojtaConst_1 = vojtaBound_1 E.constantZero_1 blockSize_1 := Eq.refl VojtaEffective_1.vojtaConst_1

theorem vojta_bound_eq_iterated_jump : vojtaBound_1 = fun B s => jump_1^[7] (baseBound_1 B s) := Eq.refl vojtaBound_1

theorem iterated_degree_bound_eq_ack_jump : iterated_degree_bound_2 = jump_1^[9] fun b => ack (4 * b + 21) (b + 5) := Eq.refl iterated_degree_bound_2

theorem theta_locus_shifted_ack {B : ℕ → ℕ} {k m : ℕ} (hB : B = fun g => ack m (g + 5)) (hm : m = 4 + (k + 8) + 1) :
    theta_locus_at k computable_growth B :=
  theta_locus_of_ackermann_bound base_bound_le_ack_iterate computable_bound_eq_vojta_jump vojta_const_eq_bound (congrFun (congrFun vojta_bound_eq_iterated_jump _) _) prime_power_window_vojta_const hB hm

theorem prime_power_window_of_ackermann_bound {V V' B : ℕ → ℕ} (hB : B = jump_1^[9] fun b => ack (4 * b + 21) (b + 5)) (good : Num_100 V)
    (hV : V = V') (le : ∀ g, V' g ≤ ack 12 (g + 5)) : Num_100 B := by
  subst hV
  have h : Num_100 fun b => ack (4 * b + 21) (b + 5) := ⟨fun _ _ h => ack_le_ack (by omega) (by omega), fun b =>
    ((good.2 b).trans (le b)).trans (ack_le_ack (by omega) le_rfl)⟩
  generalize (fun b => ack (4 * b + 21) (b + 5)) = D at hB h
  subst hB
  exact h.prime_power_window_iterate_jump_1 9

theorem theta_locus_of_prime_power_window {G : ℕ → ℕ} (h : Num_100 G) : theta_locus_at 1 G (jump_1 G) := ⟨h, fun _ => by rw [Function.iterate_one]⟩

theorem integral_bound_eq_ack : genus_integral_bound = fun g => ack 14 (g + 5) := Eq.refl genus_integral_bound

theorem field_bound_eq_iterated_ackermann_jump : block_growth = jump_1^[11] fun b => ack (4 * b + 21) (b + 5) := Eq.refl block_growth

theorem computable_integral_bound : Computable genus_integral_bound := computable_shifted_ack_1 integral_bound_eq_ack

theorem degree_bound_eq_double_jump : block_growth = jump_1 (jump_1 iterated_degree_bound_2) := iterate_gap_eq_twice jump_1 field_bound_eq_iterated_ackermann_jump iterated_degree_bound_eq_ack_jump

theorem computable_binary_polynomial_bound : Computable block_growth :=
  double_jump_computable degree_bound_eq_double_jump (computable_iterated_degree_bound effective_form_bombieri_lang_height)

theorem theta_locus_at_one : theta_locus_at 1 computable_growth genus_integral_bound := theta_locus_shifted_ack integral_bound_eq_ack (by norm_num)

theorem prime_power_window_iterated_degree : Num_100 iterated_degree_bound_2 :=
  prime_power_window_of_ackermann_bound iterated_degree_bound_eq_ack_jump prime_power_window_vojta_const vojta_const_eq_bound vojta_bound_le_ack

theorem jump_degree_bound_of_minpoly {G : ℕ → ℕ} (h : Num_100 G) (all : minimal_polynomial_growth_condition G) : degree_bound_condition_1 (jump_1 G) :=
  (degree_and_growth_conditions (theta_locus_of_prime_power_window h)).2 all.1

theorem jump_degree_bound : degree_bound_condition_1 (jump_1 iterated_degree_bound_2) := jump_degree_bound_of_minpoly prime_power_window_iterated_degree BasicFacts.effective_iterated_degree_bound

theorem integral_condition_of_polynomial_bounds : Integral.integral_height_condition_2 :=
  Integral.integral_condition_of_trace lift_bound (absolute_value_valuation_compatible_1 curve_absolute_value_compatibility curve_integrality_corollary) (tower_pairing_reduction_holds curve_integrality_corollary)
    curve_integrality_corollary

structure IntegralFieldBounds (B : ℕ → ℕ) : Prop where
  int : Integral.integer_parameter_condition_1 (B 0)
  growth_sub_sq_le_sub_dist_sq : Integral.polynomial_growth_condition_6 B
  growth_condition_polynomial_size_bound : Integral.growth_function_condition_2 B
  field : Integral.cubic_solution_pair_count_bound B

theorem integral_bounds_of_theta_locus {G B : ℕ → ℕ} (h : theta_locus_at 1 G B) (fibre : linear_ideal_degree_growth_condition G) : IntegralFieldBounds B := by
  obtain ⟨a, b, c⟩ := (integral_condition_of_polynomial_bounds _ _ h).1 fibre
  refine ⟨a, b, c, Integral.logarithmic_bound_of_growth lift_bound _ _ h.1 (fun n => ?_) fibre⟩
  have := h.2 n
  rw [Function.iterate_one] at this
  exact (h.1.iterate_pow_le_jump (by norm_num) n).trans this

theorem tendsto_inner_completion_zero : IntegralFieldBounds genus_integral_bound := integral_bounds_of_theta_locus theta_locus_at_one computable_growth_spec

theorem integral_prime_estimate_zero : Integral.integer_parameter_condition_1 (genus_integral_bound 0) := tendsto_inner_completion_zero.int

theorem integral_weierstrass_bound : IntegralWeierstrassModels.integral_bound_condition_2 (genus_integral_bound 0) :=
  IntegralWeierstrassModels.integer_bound_of_prime_bound integral_prime_estimate_zero

theorem integral_log_height_bound_1 : Integral.polynomial_growth_condition_6 genus_integral_bound := tendsto_inner_completion_zero.growth_sub_sq_le_sub_dist_sq

theorem growth_condition_polynomial_size_bound : Integral.growth_function_condition_2 genus_integral_bound := tendsto_inner_completion_zero.growth_condition_polynomial_size_bound

theorem integral_log_estimate : Integral.cubic_solution_pair_count_bound genus_integral_bound := tendsto_inner_completion_zero.field

theorem integral_field_condition_of_degree_bound {G B : ℕ → ℕ} (hB : B = jump_1 (jump_1 G)) (h : Num_100 G) (fibre : degree_bound_condition_1 (jump_1 G)) :
    Integral.growth_function_condition B := by
  subst hB
  exact (integral_condition_of_polynomial_bounds _ _ (theta_locus_of_prime_power_window h.jump_1)).2.1 fibre

theorem ackermann_integrality_bound : Integral.growth_function_condition block_growth :=
  integral_field_condition_of_degree_bound degree_bound_eq_double_jump prime_power_window_iterated_degree jump_degree_bound

theorem algebraic_and_valuation_conditions : sharp_uniform_mordell_count ∧ sharp_uniform_mordell_condition :=
  riemann_roch_dimension curve_absolute_value_compatibility curve_integrality_corollary (tower_pairing_reduction_holds curve_integrality_corollary)

end w_arith.IntegralIntegers
