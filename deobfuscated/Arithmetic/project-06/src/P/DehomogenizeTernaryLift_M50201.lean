import P.NormKroneckerEqMul_M89961
import P.FixedOrFixedIffAdEigenvalue_M80113
import P.AdBracketEigenvalueAdd_M25162
import P.FgAdjoinAndIsTranscendenceBasis_M80410

noncomputable section
namespace w_arith.IntegralPoints_1
open Polynomial

namespace irreducible_derivative_bound

variable {K : Type} [Field K]

theorem dehomogenize_ternary_lift (a N : ℕ) (G : K[X][X]) : dehomogenized_polynomial (ternary_polynomial_lift a N G) = G := by
  simp only [dehomogenized_polynomial, ternary_polynomial_lift, Polynomial.sum_def, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, one_pow, mul_one]
  conv_rhs => rw [G.as_sum_support_C_mul_X_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  conv_rhs => rw [(G.coeff i).as_sum_support_C_mul_X_pow, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Polynomial.algebraMap_apply]

theorem derivative_dehomogenized_polynomial (P : MvPolynomial (Fin 3) K) : derivative (dehomogenized_polynomial P) = dehomogenized_polynomial (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [dehomogenized_polynomial]
  | add P Q hP hQ => simp only [dehomogenized_polynomial, map_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [dehomogenized_polynomial, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    rw [hP]; fin_cases j <;> simp [MvPolynomial.pderiv_X] <;> ring

theorem outer_derivative_dehomogenized_polynomial (P : MvPolynomial (Fin 3) K) : D.det_eq_vandermonde_sum (dehomogenized_polynomial P) = dehomogenized_polynomial (MvPolynomial.pderiv 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [dehomogenized_polynomial, Polynomial.algebraMap_apply, D.vandermonde_operator_on_constants]
  | add P Q hP hQ => simp only [dehomogenized_polynomial, map_add, D.vandermonde_sum_additive] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [dehomogenized_polynomial, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    fin_cases j
    · simp [MvPolynomial.pderiv_X, D.coeff_deriv_mul_const, hP]; ring
    · simp [MvPolynomial.pderiv_X, D.vandermonde_transform_mul_variable, hP]; ring
    · simpa [MvPolynomial.pderiv_X, Pi.single_apply] using hP

theorem dehomogenized_polynomial_eq_sum (P : MvPolynomial (Fin 3) K) :
    dehomogenized_polynomial P = ∑ m ∈ P.support, C (C (P.coeff m) * X ^ m 0) * X ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  simp only [dehomogenized_polynomial, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [Polynomial.algebraMap_apply]; ring

theorem differential_height_data_dehomogenized {a N d e : ℕ} (hN : 1 ≤ N) {P : MvPolynomial (Fin 3) K}
    (hP : P.IsWeightedHomogeneous (exponent_triple a N) d) (hd : d = 2 * N * e) : D.DifferentialHeightData a e (dehomogenized_polynomial P) := by
  rw [D.fixed_or_fixed_iff_ad_eigenvalue]
  intro i j hij
  rw [dehomogenized_polynomial_eq_sum, finsetSum_coeff, finsetSum_coeff] at hij
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul_X_pow', coeff_C] at hm0
  by_cases h1 : m 1 ≤ i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hm0
    split_ifs at hm0 with h2
    · rw [coeff_C_mul_X_pow] at hm0
      split_ifs at hm0 with h3
      · have hw := hP (MvPolynomial.mem_support_iff.mp hm)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at hw
        rw [show exponent_triple a N 0 = 2 * N from rfl, show exponent_triple a N 1 = 2 * N * a from rfl, show exponent_triple a N 2 = 1 from rfl,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, hd] at hw
        have hi : i = m 1 := by omega
        subst hi h3
        have key : 2 * N * (m 0 + a * m 1) ≤ 2 * N * e := by rw [← hw]; nlinarith [Nat.zero_le (m 2)]
        exact_mod_cast Nat.le_of_mul_le_mul_left key (by omega)
      · exact (hm0 rfl).elim
    · exact (hm0 (by simp)).elim
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hm0; exact (hm0 (by simp)).elim

theorem nat_degree_norm_derivative_le {a N : ℕ} {G : K[X][X]} (hm : G.Monic) (exists_weighted_homogeneous_monic_relation : G.natDegree = N) (hN : 1 ≤ N)
    (hw : D.DifferentialHeightData a (a * N) G) : (Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))).natDegree ≤ a * N * (N - 1) := by
  have hw' : D.DifferentialHeightData a ((a * N : ℕ) : ℤ) G := by push_cast; exact hw
  have hd : D.DifferentialHeightData a ((a * (N - 1) : ℕ) : ℤ) (derivative G) := by
    have := (D.number_field_polynomial_hypothesis_holds_3 K a).2.2.2.2.1 _ _ hw
    convert this using 1; push_cast [Nat.cast_sub hN]; ring
  have h1 := D.polynomial_matrix_field_criterion K a N (a * (N - 1)) G (derivative G) hm exists_weighted_homogeneous_monic_relation hw' hd N le_rfl
  rw [Nat.sub_self] at h1
  have hnorm : Algebra.norm K[X] (AdjoinRoot.mk G (derivative G)) = C ((-1) ^ G.natDegree) *
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hm).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff 0 := by
    rw [Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hm).basis, Matrix.det_eq_sign_charpoly_coeff]
    simp
  rw [hnorm]
  calc _ ≤ _ := natDegree_C_mul_le _ _
    _ ≤ N * (a * (N - 1)) := h1
    _ = a * N * (N - 1) := by ring

end irreducible_derivative_bound

theorem irreducible_derivative_estimate : irreducible_derivative_bound := by
  intro p _ K _ _ a N l G C0 hD hirr hC
  have hm := hD.shape.monic
  have exists_weighted_homogeneous_monic_relation := hD.shape.deg
  have hN := hD.N2
  have hw : D.DifferentialHeightData a (a * N) G := by
    intro i hi
    have nonnegative_scale_3 : i ≤ N := exists_weighted_homogeneous_monic_relation ▸ le_natDegree_of_ne_zero hi
    have h : (G.coeff i).natDegree + a * i ≤ a * N :=
      calc (G.coeff i).natDegree + a * i ≤ a * (N - i) + a * i := Nat.add_le_add_right (hD.shape.wt i) _
        _ = a * N := by rw [← mul_add, Nat.sub_add_cancel nonnegative_scale_3]
    exact_mod_cast h
  have h1 : dehomogenized_polynomial (MvPolynomial.pderiv 1 (ternary_polynomial_lift a N G)) = derivative G := by
    rw [← irreducible_derivative_bound.derivative_dehomogenized_polynomial, irreducible_derivative_bound.dehomogenize_ternary_lift]
  have h0 : dehomogenized_polynomial (MvPolynomial.pderiv 0 (ternary_polynomial_lift a N G)) = D.det_eq_vandermonde_sum G := by
    rw [← irreducible_derivative_bound.outer_derivative_dehomogenized_polynomial, irreducible_derivative_bound.dehomogenize_ternary_lift]
  have h2 := irreducible_derivative_bound.dehomogenize_ternary_lift a N G
  have hX1 : dehomogenized_polynomial (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) = X := by simp [dehomogenized_polynomial]
  have h_loc_24386 : dehomogenized_polynomial (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) = C X := by simp [dehomogenized_polynomial]
  refine ⟨D.monic_polynomial_transform G hm, ?_⟩
  refine ⟨hD.a1, hN, hm, exists_weighted_homogeneous_monic_relation, hw, hirr, rfl, hD.ne, irreducible_derivative_bound.nat_degree_norm_derivative_le hm exists_weighted_homogeneous_monic_relation (by omega) hw,
    D.monic_transform_height_bound D.number_field_polynomial_hypothesis_holds_3 D.polynomial_matrix_field_criterion hm exists_weighted_homogeneous_monic_relation (by omega) hw,
    D.minpoly_derivative_remainder_identity G hm, ?_, ?_, ?_, ?_⟩
  · have := irreducible_derivative_bound.differential_height_data_dehomogenized (e := p * a * N) (by omega) hC.hom (by ring)
    exact_mod_cast this
  · rw [irreducible_derivative_bound.derivative_dehomogenized_polynomial, hC.bounded_relation_complexity_of_projection 1]
    simp only [dehomogenized_polynomial] at h1 h2 hX1 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, hX1]
  · rw [irreducible_derivative_bound.outer_derivative_dehomogenized_polynomial, hC.bounded_relation_complexity_of_projection 0]
    simp only [dehomogenized_polynomial] at h0 h2 h_loc_24386 ⊢
    simp only [map_sub, map_mul, map_pow, h0, h2, h_loc_24386, D.sum_vanishes_iff_on_uniqueness_sets]
  · refine ⟨(l : K[X][X]), -1, fun h hΔ hn => hD.R h hΔ ?_⟩
    rwa [neg_one_mul, ← sub_eq_add_neg] at hn

end w_arith.IntegralPoints_1
