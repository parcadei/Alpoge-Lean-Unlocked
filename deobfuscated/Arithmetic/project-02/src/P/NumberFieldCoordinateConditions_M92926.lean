import P.AuxiliaryPolynomialRelations_M69152
import P.Bounded_M85888

open scoped BigOperators
noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial NumberField w_arith.translated_modular_norm w_arith.F
open Ari_102.Pri_101.PrimeSupport_2 (ex)

def finite_polynomial_system_estimate {R : Type} [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C j * X 1, X 1] G

def combined_polynomial_bound_1 (d q r : ℕ) : ℕ := 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 + 100 * d * (r + 1) ^ 4 + integral_degree_bound_5 d

structure ShiftedFractionData (F : Type) [Field F] [NumberField F] (r : ℕ) where
  num : 𝓞 F
  den : 𝓞 F
  shift : ℕ
  zeta : 𝓞 F
  beta : 𝓞 F
  exponent_1 : ℤ
  part : Fin (r ^ 2 + 1) → 𝓞 F
  integral_height_bound_1 : ℤ
  com_108 : 𝓞 F
  left_index_constraint : 𝓞 F
  right_index_constraint : 𝓞 F
  integer_weight_4 : ℤ
  three_pow_degree_threshold_sum : 𝓞 F
  source_polynomial : Polynomial (𝓞 F)
  target_polynomial : Polynomial (𝓞 F)

namespace ShiftedFractionData
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

def gram_form_eq_quadratic_of_sum (R : ShiftedFractionData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : MvPolynomial (Fin 2) (𝓞 F) := finite_polynomial_system_estimate (R.shift : 𝓞 F) G

def value_1 (R : ShiftedFractionData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : 𝓞 F := eval_bivariate (R.gram_form_eq_quadratic_of_sum G) R.num R.den

def local_exponent_sum_sub_correction (R : ShiftedFractionData F r) : 𝓞 F := ∏ j, R.part j ^ (ex r j - 1)

structure Num_100 (R : ShiftedFractionData F r) (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) (B : ℝ) : Prop where
  stalk_maps_of_point_eq : ((R.num : 𝓞 F) - R.shift * R.den) * b = R.den * a
  mab_100 : R.zeta * R.beta = R.exponent_1
  split : (R.integral_height_bound_1 : 𝓞 F) * R.value_1 G = (∏ j, R.part j ^ ex r j) * R.com_108
  exists_integer_of_power_basis_exists_root : R.left_index_constraint * R.num + R.right_index_constraint * R.den = R.integer_weight_4
  scaled_ball_mean_le_integral : R.source_polynomial * bivariate_specialization (R.gram_form_eq_quadratic_of_sum G) + R.target_polynomial * Polynomial.derivative (bivariate_specialization (R.gram_form_eq_quadratic_of_sum G)) =
    Polynomial.C R.three_pow_degree_threshold_sum
  det_den_ne_zero : R.den ≠ 0
  value_ne_zero_iff_is_unit_at : R.value_1 G ≠ 0
  parameters_ne_zero : R.exponent_1 ≠ 0 ∧ R.integral_height_bound_1 ≠ 0 ∧ R.integer_weight_4 ≠ 0 ∧ R.three_pow_degree_threshold_sum ≠ 0
  coeff_top_second_var_ne_zero : eval_bivariate (R.gram_form_eq_quadratic_of_sum G) 0 1 ≠ 0
  exists_homogeneous_substitution : (R.gram_form_eq_quadratic_of_sum G).IsHomogeneous q
  coeff : ∀ i, lie_hom_of_commutator ((R.gram_form_eq_quadratic_of_sum G).coeff i) ≤
    B + q * Real.log (2 * (Module.finrank ℚ F + q + 1)) + Real.log (q + 1)
  finite_set_bound_4 : lie_hom_of_commutator R.three_pow_degree_threshold_sum ≤
    8 * q ^ 2 * (B + q * Real.log (2 * (Module.finrank ℚ F + q + 1)) + Real.log (q + 1) + 1)
  height_bound_at_infinite_place : ∀ w : InfinitePlace F, AbcStatement_1.ht ((a : F) / b) - Module.finrank ℚ F * number_field_log_bound F -
    Real.log (2 * (Module.finrank ℚ F + q + 1)) ≤ Real.log (w (R.num : F))
  numerator_height_le : lie_hom_of_commutator R.num ≤ AbcStatement_1.ht ((a : F) / b) + number_field_log_bound F + Real.log (Module.finrank ℚ F + q + 1)
  denominator_height_le : lie_hom_of_commutator R.den ≤ AbcStatement_1.ht ((a : F) / b) + number_field_log_bound F
  log_norm_span_le : Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) ≤ Module.finrank ℚ F * number_field_log_bound F
  square_corner_bounds_algebra_map : Real.log |(R.exponent_1 : ℝ)| ≤ Module.finrank ℚ F * number_field_log_bound F
  zeta_twist_bound : lie_hom_of_commutator (R.value_1 G * R.zeta ^ r) ≤ log_residue_norm (R.value_1 G) / Module.finrank ℚ F + r * number_field_log_bound F
  beta_bound : lie_hom_of_commutator R.beta ≤ (lie_hom_of_commutator (R.value_1 G) - log_residue_norm (R.value_1 G) / Module.finrank ℚ F) / r + Module.finrank ℚ F * number_field_log_bound F
  log_abs_le_quartic : Real.log |(R.integral_height_bound_1 : ℝ)| ≤ (r : ℝ) ^ 4 * Module.finrank ℚ F * number_field_log_bound F
  partial_product_height_le : ∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) →
    lie_hom_of_commutator (∏ j, R.part j ^ k j) ≤ lie_hom_of_commutator (R.value_1 G) + (r : ℝ) ^ 4 * number_field_log_bound F
  log_residue_norm_lower_bound : (1 - 2 / (r : ℝ)) * log_residue_norm (R.value_1 G) - log_ideal_norm (Ideal.span {R.value_1 G}) ≤ log_residue_norm R.local_exponent_sum_sub_correction
  radical : log_ideal_norm (Ideal.span {R.value_1 G}) ≤
    Module.finrank ℚ F * binary_eval_weight q G a b + Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ)
  log_abs_coefficient_le : Real.log |(R.integer_weight_4 : ℝ)| ≤
    Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) + integral_degree_bound_5 (Module.finrank ℚ F) * number_field_log_bound F
  denominator_degree_bound : lie_hom_of_commutator R.left_index_constraint ≤ Module.finrank ℚ F * lie_hom_of_commutator R.den + integral_degree_bound_5 (Module.finrank ℚ F) * number_field_log_bound F

def derivation_minor_term (R : ShiftedFractionData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) : SevenIndexConstraint r → 𝓞 F :=
  Sum.elim ![R.num, R.den, R.beta, R.value_1 G * R.zeta ^ r, R.zeta, R.com_108, R.num ^ K' * R.local_exponent_sum_sub_correction, R.left_index_constraint,
    R.right_index_constraint] R.part

def shifted_fraction_eval (R : ShiftedFractionData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : 𝓞 F := eval_bivariate (R.gram_form_eq_quadratic_of_sum G) 0 1 * R.three_pow_degree_threshold_sum

end ShiftedFractionData

end w_arith.ridout_form_condition
