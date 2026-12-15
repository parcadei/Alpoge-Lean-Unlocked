module
public import P.PolynomialEstimateOfPrimeIdeal_M04309

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

private theorem padic_transform_constant_coeff (p : ℕ) [Fact p.Prime] {ι : Type} (n : ℕ) (hn : 1 ≤ n) (z : ι → ℤ) (l : ι) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z)
      ((exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l).coeff 0) = (z l : PrimeLocalAnalysis.padic_matrix_set_transform p) := by
  have hu : (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l).coeff 0 =
      X (⟨(l, 0), hn⟩ : RelationTerm (fun _ : ι => n)) := by
    simp only [exists_universal_support_polynomial, WittVector.coeff_mk, dif_pos (show 0 < n from hn)]
    rfl
  rw [hu]
  exact (aeval_X _ _).trans (map_intCast (WittVector.constantCoeff (p := p) (R := PrimeLocalAnalysis.padic_matrix_set_transform p)) (z l))

theorem multivariate_polynomial_identity_13 : polynomial_reduction_condition_7 := by
  intro p _ n r H F x y hn hxy
  haveI : CharP (PrimeLocalAnalysis.padic_matrix_set_transform p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeLocalAnalysis.padic_matrix_set_transform p)).injective p
  rw [map_pow, map_mul, disjoint_average_norm_dist_bounds, aeval_X, aeval_X, map_mul, map_pow, map_pow,
    padic_transform_constant_coeff p n hn, padic_transform_constant_coeff p n hn, ← mul_pow]
  refine pow_ne_zero _ (pow_ne_zero _ ?_)
  have hx : (bivariate_coefficient_vector r F x y (Sum.inl 0) : PrimeLocalAnalysis.padic_matrix_set_transform p) * (bivariate_coefficient_vector r F x y (Sum.inl 1) : PrimeLocalAnalysis.padic_matrix_set_transform p) =
      ((x * y : ℤ) : PrimeLocalAnalysis.padic_matrix_set_transform p) := by
    simp [bivariate_coefficient_vector]
  rw [hx]
  intro h0
  exact hxy ((CharP.intCast_eq_zero_iff (PrimeLocalAnalysis.padic_matrix_set_transform p) p (x * y)).1 h0)

end w_arith.Roth_1
