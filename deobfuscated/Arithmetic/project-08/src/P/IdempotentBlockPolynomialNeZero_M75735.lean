import P.PrimeSubmoduleBound_M80970
import P.TruncateEqIffCoeffEq_M14500

noncomputable section
namespace w_arith.A
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm

theorem idempotent_block_polynomial_ne_zero (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : IntegralLieBracketBasis r) :
    idempotent_block_polynomial p K r m y ≠ 0 := by
  have wed_100 : (exists_universal_support_polynomial p (block_index r m) K y).coeff 0 = X (⟨(y, 0), Nat.succ_pos m⟩ : RelationTerm (block_index r m)) :=
    MultivariatePolynomialTheory.support_polynomial_top_coeff (p := p) (K := K) (⟨(y, 0), Nat.succ_pos m⟩ : RelationTerm (block_index r m))
  have hx : idempotent_block_polynomial p K r m y = (exists_universal_support_polynomial p (block_index r m) K y).coeff 0 ^ p ^ (block_index r m y - 1) := by
    simp only [idempotent_block_polynomial, disjoint_average_norm_dist_bounds, aeval_X]
  rw [hx, wed_100]
  exact pow_ne_zero _ (X_ne_zero _)

theorem prime_polynomial_criterion_7 : polynomial_presentation_condition_3 := by
  intro p _ r m g WittCoordinateLift h_arg_9987 h
  have h0 : (idempotent_block_polynomial p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m IntegralLieBracketBasis.exists_bounded_projective_scaling * idempotent_block_polynomial p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m IntegralLieBracketBasis.loc_100) ^ g ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (idempotent_block_polynomial_ne_zero p _ r m _) (idempotent_block_polynomial_ne_zero p _ r m _))
  exact mul_left_cancel₀ h0 h

end w_arith.A
