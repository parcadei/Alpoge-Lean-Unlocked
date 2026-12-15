module
public import P.DyadicScaleBounds_M53251

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem witt_polynomial_evaluation_compatibility : constant_coeff_eq_lo_condition := by
  intro p _ Φ
  have hu : ∀ i : Fin 2, WittVector.constantCoeff (exists_universal_support_polynomial p not_independent_of_single_generator (preserves_product_and_polynomial p) i) = X (commuting_span_involution_bound i 0) := fun i => by
    show (exists_universal_support_polynomial p not_independent_of_single_generator (preserves_product_and_polynomial p) i).coeff 0 = _
    simp [exists_universal_support_polynomial, WittVector.coeff_mk, commuting_span_involution_bound]
  show WittVector.constantCoeff (aeval (exists_universal_support_polynomial p not_independent_of_single_generator (preserves_product_and_polynomial p)) Φ) = lo p (local_pair_of_polynomial p Φ)
  induction Φ using MvPolynomial.induction_on with
  | C n => simp [lo, local_pair_of_polynomial]
  | add f g hf hg => simp only [map_add, local_pair_of_polynomial] at hf hg ⊢; rw [hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, local_pair_of_polynomial, aeval_X, hu] at hf ⊢
    rw [hf]
    simp [lo]

end w_arith.Roth_1.NaturalScalarFamilyCondition
