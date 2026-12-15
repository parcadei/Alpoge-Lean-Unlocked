module
public import P.DyadicScaleBounds_M53251

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem weighted_euler_identity {R : Type*} [CommRing R] (a b δ : ℕ) (f : MvPolynomial (Fin 2) R)
    (hf : f.IsWeightedHomogeneous (w_arith.Roth_1.wt a b) δ) :
    (a : MvPolynomial (Fin 2) R) * X 0 * pderiv 0 f + (b : MvPolynomial (Fin 2) R) * X 1 * pderiv 1 f =
      (δ : MvPolynomial (Fin 2) R) * f := by
  have key : ∀ m ∈ f.support,
      (a : MvPolynomial (Fin 2) R) * X 0 * pderiv 0 (monomial m (f.coeff m)) +
        (b : MvPolynomial (Fin 2) R) * X 1 * pderiv 1 (monomial m (f.coeff m)) =
      (δ : MvPolynomial (Fin 2) R) * monomial m (f.coeff m) := by
    intro m hm
    have hw : Finsupp.weight (w_arith.Roth_1.wt a b) m = δ := hf (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hw
    simp only [w_arith.Roth_1.wt, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hw
    rw [mul_assoc, mul_assoc, X_mul_pderiv_monomial, X_mul_pderiv_monomial, nsmul_eq_mul, nsmul_eq_mul, ← hw]
    push_cast
    ring
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl key

theorem block_matrix_derivative_identity (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ)
    (hΨ : IsWeightedHomogeneous (w_arith.Roth_1.wt a b) Ψ δ) :
    (a : local_pair_relation p) * X 0 ^ p * pderiv 0 (local_pair_of_polynomial p Ψ) ^ p + (b : local_pair_relation p) * X 1 ^ p * pderiv 1 (local_pair_of_polynomial p Ψ) ^ p =
      (δ : local_pair_relation p) * local_pair_of_polynomial p Ψ ^ p := by
  haveI : CharP (preserves_product_and_polynomial p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (preserves_product_and_polynomial p)).injective p
  haveI : CharP (local_pair_relation p) p := charP_of_injective_algebraMap (algebraMap (preserves_product_and_polynomial p) (local_pair_relation p)).injective p
  have hn : ∀ n : ℕ, (n : local_pair_relation p) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have hf : (local_pair_of_polynomial p Ψ).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) δ := by
    intro d hd
    apply hΨ
    intro h0
    apply hd
    rw [local_pair_of_polynomial, coeff_map, h0, map_zero]
  calc (a : local_pair_relation p) * X 0 ^ p * pderiv 0 (local_pair_of_polynomial p Ψ) ^ p + (b : local_pair_relation p) * X 1 ^ p * pderiv 1 (local_pair_of_polynomial p Ψ) ^ p
      = ((a : local_pair_relation p) * X 0 * pderiv 0 (local_pair_of_polynomial p Ψ) + (b : local_pair_relation p) * X 1 * pderiv 1 (local_pair_of_polynomial p Ψ)) ^ p := by
        rw [add_pow_char, mul_pow, mul_pow, mul_pow, mul_pow, hn, hn]
    _ = ((δ : local_pair_relation p) * local_pair_of_polynomial p Ψ) ^ p := by rw [weighted_euler_identity a b δ _ hf]
    _ = (δ : local_pair_relation p) * local_pair_of_polynomial p Ψ ^ p := by rw [mul_pow, hn]

theorem lo_variable (p : ℕ) [Fact p.Prime] (i : Fin 2) : lo p (X i) = X (commuting_span_involution_bound i 0) := by
  simp [lo]

theorem polynomial_bound_of_two_estimates (h_arg_10062 : constant_coeff_eq_lo_condition) (h_arg_1144 : auxiliary_vanishing_condition) : auxiliary_polynomial_condition := by
  intro p _ a b δ Ψ hΨ
  have hE := congrArg (lo p) (block_matrix_derivative_identity p a b δ Ψ hΨ)
  simp only [map_add, map_mul, map_pow, map_natCast, lo_variable] at hE
  rw [h_arg_1144 p Ψ, h_arg_10062 p Ψ]
  simp only [exists_map_of_aeval_eq_zero_iff, auxiliary_coeff_poly, auxiliary_polynomial_coefficient, matrix_pair_compatible_1, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_neg, Polynomial.eval₂_pow, Polynomial.eval₂_natCast, Polynomial.eval₂_C, Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_mul, map_pow, map_natCast, lo_variable]
  constructor
  · linear_combination (-(X (commuting_span_involution_bound 1 1) : Pol_101 (preserves_product_and_polynomial p) not_independent_of_single_generator)) * hE
  · linear_combination (-(X (commuting_span_involution_bound 0 1) : Pol_101 (preserves_product_and_polynomial p) not_independent_of_single_generator)) * hE

end w_arith.Roth_1.NaturalScalarFamilyCondition
