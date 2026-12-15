import P.BinaryFormShearLaws_M99866

noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial NumberField Module w_arith.translated_modular_norm w_arith.F
open Ari_102.Pri_101.PrimeSupport_2 (ex)

def log_norm_arithmetic_polynomial_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (a b : 𝓞 F), G ≠ 0 → G.IsHomogeneous q → 0 ≤ B → (∀ i, lie_hom_of_commutator (G.coeff i) ≤ B) → b ≠ 0 → eval_bivariate G a b ≠ 0 →
    ∃ (num den : 𝓞 F) (j : ℕ), ((num : 𝓞 F) - j * den) * b = den * a ∧ den ≠ 0 ∧
      eval_bivariate (finite_polynomial_system_estimate (j : 𝓞 F) G) num den ≠ 0 ∧ eval_bivariate (finite_polynomial_system_estimate (j : 𝓞 F) G) 0 1 ≠ 0 ∧
      (∀ i, lie_hom_of_commutator ((finite_polynomial_system_estimate (j : 𝓞 F) G).coeff i) ≤ B + q * Real.log (2 * (finrank ℚ F + q + 1)) + Real.log (q + 1)) ∧
      (∀ w : InfinitePlace F, AbcStatement_1.ht ((a : F) / b) - finrank ℚ F * number_field_log_bound F -
        Real.log (2 * (finrank ℚ F + q + 1)) ≤ Real.log (w (num : F))) ∧
      lie_hom_of_commutator num ≤ AbcStatement_1.ht ((a : F) / b) + number_field_log_bound F + Real.log (finrank ℚ F + q + 1) ∧
      lie_hom_of_commutator den ≤ AbcStatement_1.ht ((a : F) / b) + number_field_log_bound F ∧
      Real.log (Ideal.absNorm (Ideal.span {num, den}) : ℝ) ≤ finrank ℚ F * number_field_log_bound F

def bounded_bezout_for_bivariate_specialization : Prop := ∀ (F : Type) [Field F] [NumberField F] (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B' : ℝ),
  1 ≤ q → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → eval_bivariate G 0 1 ≠ 0 → 0 ≤ B' →
    (∀ i, lie_hom_of_commutator (G.coeff i) ≤ B') →
    ∃ (h_loc_24364 : 𝓞 F) (u w : Polynomial (𝓞 F)), h_loc_24364 ≠ 0 ∧
      u * bivariate_specialization G + w * Polynomial.derivative (bivariate_specialization G) = Polynomial.C h_loc_24364 ∧
      lie_hom_of_commutator h_loc_24364 ≤ 8 * q ^ 2 * (B' + 1)

def exists_shifted_fraction_prime_power_window : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ)
  (a b : 𝓞 F), 3 ≤ q → 2 ≤ r → G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) → 0 ≤ B →
    (∀ i, lie_hom_of_commutator (G.coeff i) ≤ B) → b ≠ 0 → eval_bivariate G a b ≠ 0 → ∃ R : ShiftedFractionData F r, R.Num_100 q G a b B

def prime_power_window_vanishing : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : ShiftedFractionData F r), R.Num_100 q G a b B →
    ∀ i, eval (R.derivation_minor_term G K') (rational_shadow_estimate (𝓞 F) r K' (R.gram_form_eq_quadratic_of_sum G) R.exponent_1 R.integral_height_bound_1 R.integer_weight_4 i) = 0

def log_norm_lower_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : ShiftedFractionData F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.Num_100 q G a b B →
  (combined_polynomial_bound_1 (finrank ℚ F) q r : ℝ) * (number_field_log_bound F + B) ≤ AbcStatement_1.ht ((a : F) / b) →
    (∀ i, lie_hom_of_commutator ((R.gram_form_eq_quadratic_of_sum G).coeff i) ≤ combined_polynomial_bound_1 (finrank ℚ F) q r * (number_field_log_bound F + B)) ∧
    r * derivation_finset_prod R.exponent_1 ≤ combined_polynomial_bound_1 (finrank ℚ F) q r * (number_field_log_bound F + B) ∧
    derivation_finset_prod R.integral_height_bound_1 ≤ combined_polynomial_bound_1 (finrank ℚ F) q r * (number_field_log_bound F + B) ∧
    derivation_finset_prod R.integer_weight_4 ≤ combined_polynomial_bound_1 (finrank ℚ F) q r * (number_field_log_bound F + B) ∧
    lie_hom_of_commutator (R.shifted_fraction_eval G) ≤ combined_polynomial_bound_1 (finrank ℚ F) q r * (number_field_log_bound F + B) ∧
    R.num ≠ 0 ∧ R.shifted_fraction_eval G ≠ 0 ∧
    lie_hom_of_commutator R.num ≤ AbcStatement_1.ht ((a : F) / b) + combined_polynomial_bound_1 (finrank ℚ F) q r * (number_field_log_bound F + B) ∧
    lie_hom_of_commutator R.den ≤ AbcStatement_1.ht ((a : F) / b) + combined_polynomial_bound_1 (finrank ℚ F) q r * (number_field_log_bound F + B) ∧
    finrank ℚ F * (AbcStatement_1.ht ((a : F) / b) - combined_polynomial_bound_1 (finrank ℚ F) q r * (number_field_log_bound F + B)) ≤
      derivation_finset_prod (Algebra.norm ℤ R.num)

def log_norm_arithmetic_evaluation_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : ShiftedFractionData F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.Num_100 q G a b B →
  (combined_polynomial_bound_1 (finrank ℚ F) q r : ℝ) * (number_field_log_bound F + B) ≤ AbcStatement_1.ht ((a : F) / b) →
    0 ≤ log_residue_norm (R.value_1 G) / finrank ℚ F ∧
    log_residue_norm (R.value_1 G) / finrank ℚ F ≤
      q * AbcStatement_1.ht ((a : F) / b) + combined_polynomial_bound_1 (finrank ℚ F) q r * (number_field_log_bound F + B) ∧
    lie_hom_of_commutator R.beta ≤ (q * AbcStatement_1.ht ((a : F) / b) - log_residue_norm (R.value_1 G) / finrank ℚ F +
      combined_polynomial_bound_1 (finrank ℚ F) q r * (number_field_log_bound F + B)) / r ∧
    lie_hom_of_commutator (R.value_1 G * R.zeta ^ r) ≤
      log_residue_norm (R.value_1 G) / finrank ℚ F + combined_polynomial_bound_1 (finrank ℚ F) q r * (number_field_log_bound F + B)

def log_norm_number_field_degree_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : ShiftedFractionData F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.Num_100 q G a b B →
  (combined_polynomial_bound_1 (finrank ℚ F) q r : ℝ) * (number_field_log_bound F + B) ≤ AbcStatement_1.ht ((a : F) / b) →
    finrank ℚ F * (K' * (AbcStatement_1.ht ((a : F) / b) - combined_polynomial_bound_1 (finrank ℚ F) q r * (number_field_log_bound F + B)) +
      (1 - 2 / (r : ℝ)) * (log_residue_norm (R.value_1 G) / finrank ℚ F) - binary_eval_weight q G a b -
      combined_polynomial_bound_1 (finrank ℚ F) q r * (number_field_log_bound F + B)) ≤ derivation_finset_prod (Algebra.norm ℤ (R.num ^ K' * R.local_exponent_sum_sub_correction))

def log_norm_number_field_coefficient_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F))
  (B : ℝ) (a b : 𝓞 F) (R : ShiftedFractionData F r), 3 ≤ q → 2 ≤ r → 0 ≤ B → R.Num_100 q G a b B →
  (combined_polynomial_bound_1 (finrank ℚ F) q r : ℝ) * (number_field_log_bound F + B) ≤ AbcStatement_1.ht ((a : F) / b) →
    ∀ x, lie_hom_of_commutator (R.derivation_minor_term G K' x) ≤ (2 * K' + 9 * finrank ℚ F * q) * AbcStatement_1.ht ((a : F) / b)

def exists_controlled_fraction : Prop :=
  polynomial_field_condition → height_div_sub_le_log_max → has_common_zero_2 → binary_form_shear_laws → specialized_integral_coeff_bound → arithmetic_point_stability → log_norm_arithmetic_polynomial_bound
def evaluation_of_height_and_degree_bounds : Prop := has_bounded_height_point → specialization_degree_and_separability → bounded_bezout_constant_for_derivative → bounded_bezout_for_bivariate_specialization
def exists_auxiliary_arithmetic_data : Prop := log_norm_arithmetic_polynomial_bound → bounded_bezout_for_bivariate_specialization → binary_form_shear_laws → squarefree_polynomial_transform → homogeneous_ratio_invariance → binary_eval_shear_invariance →
  polynomial_inverse_criterion → has_smooth_point → MatrixSplittingConditions → ideal_norm_and_size_estimates → exists_shifted_fraction_prime_power_window
def root_height_upper_bound : Prop := polynomial_height_condition_2 → arithmetic_point_stability → log_norm_arithmetic_evaluation_condition
def log_norm_lower_bound_1 : Prop := arithmetic_point_stability → log_norm_number_field_degree_condition
def auxiliary_coeff_height_bound : Prop := polynomial_height_condition_2 → arithmetic_point_stability → log_norm_number_field_coefficient_condition

end w_arith.ridout_form_condition
