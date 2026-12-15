import P.PrimePolynomialReduction_M47801
import P.PolynomialHeightConditionHolds_M07113

noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index aeval_sum_eq_zero_iff exists_integral_lift_of_integer augmented_witt_coordinate augmented_variable_hom evaluation_comp_substitution eval_eq_of_truncate_eq exists_truncated_witt_eval)

theorem witt_eval_eq_eval_scaled_variables : scaled_witt_evaluation_formula := by
  intro ι s n k τ p _ P x v _ hx wed_100
  rw [show augmented_variable_hom (s := s) (φ := Unit) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ P =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (fun l => exists_universal_support_polynomial p (fun _ : augmented_variable_index ι Unit s => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (Sum.inl l) *
        augmented_witt_coordinate (ι := ι) (φ := Unit) (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (exists_integral_lift_of_integer n k τ l)) P from rfl, evaluation_comp_substitution]
  refine eval_eq_of_truncate_eq (fun l => ?_) P
  obtain ⟨b, hb1, hb2⟩ := exists_truncated_witt_eval (n := n) k τ x hx l
  have hinv : WittVector.truncate n v ^ exists_integral_lift_of_integer n k τ l * WittVector.truncate n (x aeval_sum_eq_zero_iff) ^ exists_integral_lift_of_integer n k τ l = 1 := by
    rw [← mul_pow, ← map_mul, wed_100, map_one, one_pow]
  have hb : b = WittVector.truncate n v ^ exists_integral_lift_of_integer n k τ l := by
    calc b = (WittVector.truncate n v ^ exists_integral_lift_of_integer n k τ l * WittVector.truncate n (x aeval_sum_eq_zero_iff) ^ exists_integral_lift_of_integer n k τ l) * b := by
          rw [hinv, one_mul]
      _ = WittVector.truncate n v ^ exists_integral_lift_of_integer n k τ l := by rw [mul_assoc, hb2, mul_one]
  change WittVector.truncate n (WittVector.map _ _) = _
  rw [hb1, hb, map_mul, map_pow, mul_comm]

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
