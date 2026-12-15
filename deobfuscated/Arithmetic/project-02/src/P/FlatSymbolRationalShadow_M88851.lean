import P.BlockPolynomialEvaluation_M21775

noncomputable section
namespace w_arith.Flat.One
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial translated_modular_norm w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace finite_place_sum_bounds

variable {p : ℕ} [Fact p.Prime] {r m : ℕ}

theorem flat_symbol_rational_shadow (f : AdmissiblePolynomialFamily r) :
    Flat.symbol p (m + 1) f.rational_shadow_estimate =
      exists_universal_support_polynomial p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) (.inr (f, 2)) *
              (exists_universal_support_polynomial p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) (.inl 1) -
                (coordinate_derivative_of_simple_root f.1 : WittVector p (NormalizedMomentBounds p (m + 1) (SevenIndexConstraint r))) * exists_universal_support_polynomial p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) (.inl 0)) -
        exists_universal_support_polynomial p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) (.inr (f, 0)) ^ f.e * exists_universal_support_polynomial p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) (.inr (f, 1)) := by
  rw [Flat.symbol, ← coe_eval₂Hom]
  simp only [AdmissiblePolynomialFamily.rational_shadow_estimate, exists_branched_fibers_and_pullback, map_sub, map_mul, map_pow, map_intCast, eval₂Hom_X']

theorem coordinate_weight_balance (f : AdmissiblePolynomialFamily r) : f.e * f.weighted_norm_mul_le 0 + f.weighted_norm_mul_le 1 = f.weighted_norm_mul_le 2 + 1 := by
  obtain ⟨j, _ | i⟩ := f
  · show r * 1 + 2 = r + 1 + 1
    omega
  · show (i + 1 : ℕ) * 4 + (8 * (i + 1 : ℕ) + 9) = 12 * (i + 1 : ℕ) + 8 + 1
    omega

theorem truncate_witt_product_eq (f : AdmissiblePolynomialFamily r) (w : WittVector p (NormalizedMomentBounds p (m + 1) (SevenIndexConstraint r)))
    (hw : WittVector.truncate (m + 1) (exists_universal_support_polynomial p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) (.inr (f, 2)) * w) =
      WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((exists_universal_support_polynomial p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) (.inr (f, 2))).coeff 0 ^ (m + 1)))) :
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((exists_universal_support_polynomial p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) (.inr (f, 2))).coeff 0 ^ (m + 1)) *
          exists_universal_support_polynomial p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) (.inl 1)) =
      WittVector.truncate (m + 1)
        (WittVector.map C (coordinate_derivative_of_simple_root f.1 : WittVector p (padic_matrix_set_transform p)) *
            (WittVector.teichmuller p ((exists_universal_support_polynomial p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) (.inr (f, 2))).coeff 0 ^ (m + 1)) *
              exists_universal_support_polynomial p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) (.inl 0)) +
          exists_universal_support_polynomial p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) (.inr (f, 0)) ^ f.e *
            (exists_universal_support_polynomial p (constant_multi_index (SevenIndexConstraint r) m) (padic_matrix_set_transform p) (.inr (f, 1)) * w) +
          Flat.symbol p (m + 1) f.rational_shadow_estimate * w) := by
  rw [flat_symbol_rational_shadow, map_intCast]
  simp only [map_add, map_mul, map_sub, map_pow] at hw ⊢
  rw [← hw]
  ring

end finite_place_sum_bounds
end w_arith.Flat.One
