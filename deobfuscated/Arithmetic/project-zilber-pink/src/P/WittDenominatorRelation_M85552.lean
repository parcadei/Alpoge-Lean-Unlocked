import P.MvPolynomialCoordinateCondition_M29530

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1

namespace polynomial_degree_bound_10

theorem witt_denominator_relation (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    eval_witt_bivariate p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      (exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.exists_common_polynomial_denominator - WittVector.map C (θ v) * exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform) *
        witt_block_coordinate p K r m g₀ θ v := by
  simp only [eval_witt_bivariate, witt_block_coordinate, eval₂_mul, eval₂_C, eval₂_prod, eval₂_sub, eval₂_X, binary_witt_lift_1,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  ring

end polynomial_degree_bound_10

theorem polynomial_degree_bound_holds : polynomial_degree_bound_10 := by
  intro p _ K _ r m q g₀ θ v w h
  rw [polynomial_degree_bound_10.witt_denominator_relation, mul_assoc, map_add, map_mul _ (_ - _), h, ← map_mul, ← map_add]
  generalize (WittVector.teichmuller p ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) :
    WittVector p (Pol_101 K (block_index r m))) = t
  generalize exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.exists_common_polynomial_denominator = b
  generalize exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform = a
  generalize WittVector.map C (θ v) = s
  exact congrArg _ (by ring)

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
