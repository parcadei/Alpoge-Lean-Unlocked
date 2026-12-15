import P.ExistsPadicPolynomialPair_M42982

section

noncomputable section
namespace ExplicitBounds_1.PolynomialGrowthBounds
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem polynomial_specialization_condition_77 : tower_polynomial_condition := by
  intro p _ n d F hd hF hp hsq
  obtain ⟨α, β, hfac, hα, hαβ⟩ := exists_padic_polynomial_pair p d F hd hF hp hsq
  refine ⟨α, β, fun j _ => ?_, fun i => Or.inl (hα i), hαβ⟩
  have key : eval_bivariate_int_polynomial_witt p n F = eval₂Hom
      (WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n))))
      (exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p))
          (MvPolynomial.map (Int.castRingHom (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) F) := by
    rw [eval_bivariate_int_polynomial_witt, coe_eval₂Hom, eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  have szp_100 : eval_bivariate_int_polynomial_witt p n F = ∏ i, witt_pair_lift p n (α i) (β i) := by
    rw [key, hfac, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp [witt_pair_lift]
  rw [szp_100]

end ExplicitBounds_1.PolynomialGrowthBounds
