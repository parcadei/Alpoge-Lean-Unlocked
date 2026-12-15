import P.LogNormLowerBound_M37230

open scoped BigOperators
noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial NumberField
open Ari_102.Pri_101.PrimeSupport_2 (ex)

namespace prime_power_window_vanishing

theorem seven_index_eval_identity {S : Type} [CommRing S] {r : ℕ} (z : SevenIndexConstraint r → S) (G : MvPolynomial (Fin 2) S) :
    eval z (padic_coordinate_eval S r G) = eval_bivariate G (z SevenIndexConstraint.auxiliary_variable_polynomial_transform) (z SevenIndexConstraint.exists_common_polynomial_denominator) := by
  have h : padic_coordinate_eval S r G = rename ![SevenIndexConstraint.auxiliary_variable_polynomial_transform, SevenIndexConstraint.exists_common_polynomial_denominator] G := by
    rw [padic_coordinate_eval, rename_eq_aeval]
    congr 2
    funext i
    fin_cases i <;> rfl
  rw [h, eval_rename, eval_bivariate]
  congr 2
  funext i
  fin_cases i <;> rfl

variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem eval_shifted_monomial (R : ShiftedFractionData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) :
    eval (R.derivation_minor_term G K') (seven_index_polynomial_1 (𝓞 F) r) = ∏ j, R.part j ^ ex r j := by
  simp [seven_index_polynomial_1, map_prod, ShiftedFractionData.derivation_minor_term]

theorem eval_seven_index_polynomial (R : ShiftedFractionData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) :
    eval (R.derivation_minor_term G K') (seven_index_polynomial (𝓞 F) r) = R.local_exponent_sum_sub_correction := by
  simp [seven_index_polynomial, map_prod, ShiftedFractionData.derivation_minor_term, ShiftedFractionData.local_exponent_sum_sub_correction]

theorem eval_shifted_coordinate (R : ShiftedFractionData F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) :
    eval (R.derivation_minor_term G K') (padic_coordinate_eval (𝓞 F) r (R.gram_form_eq_quadratic_of_sum G)) = R.value_1 G := by
  rw [seven_index_eval_identity]
  rfl

end prime_power_window_vanishing

open prime_power_window_vanishing in
theorem vanishing_on_prime_power_window : prime_power_window_vanishing := by
  intro F _ _ q r K' G B a b R hR i
  have wed_100 := eval_shifted_coordinate R G K'
  have hp := eval_shifted_monomial R G K'
  have hg := eval_seven_index_polynomial R G K'
  match i with
  | 0 =>
    simp only [rational_shadow_estimate, Matrix.cons_val_zero, map_sub, map_mul, map_pow, eval_C, eval_X, wed_100]
    simp only [ShiftedFractionData.derivation_minor_term, Sum.elim_inl, Matrix.cons_val]
    rw [← hR.mab_100]
    ring
  | 1 =>
    simp only [rational_shadow_estimate, Matrix.cons_val_one, Matrix.cons_val_zero, map_sub, map_mul, eval_C, eval_X, wed_100, hp]
    simp only [ShiftedFractionData.derivation_minor_term, Sum.elim_inl, Matrix.cons_val]
    linear_combination hR.split
  | 2 =>
    simp only [rational_shadow_estimate, Matrix.cons_val, map_sub, map_mul, eval_C, eval_X]
    simp only [ShiftedFractionData.derivation_minor_term, Sum.elim_inl, Matrix.cons_val]
    linear_combination hR.mab_100
  | 3 =>
    simp only [rational_shadow_estimate, Matrix.cons_val, map_sub, map_mul, map_pow, eval_X, hg]
    simp only [ShiftedFractionData.derivation_minor_term, Sum.elim_inl, Matrix.cons_val, sub_self]
  | 4 =>
    simp only [rational_shadow_estimate, Matrix.cons_val, map_sub, map_add, map_mul, eval_C, eval_X]
    simp only [ShiftedFractionData.derivation_minor_term, Sum.elim_inl, Matrix.cons_val]
    linear_combination hR.exists_integer_of_power_basis_exists_root

end w_arith.ridout_form_condition
