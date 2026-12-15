module
public import P.MatrixSubstitution_M39432

@[expose] public section

noncomputable section

namespace w_arith.witt_homogeneous_certificate.operator_compatibility

open MvPolynomial

private lemma homogeneous_one_fin_zero_eq_zero {K : Type} [Field K] {g : MvPolynomial (Fin 0) K}
    (hg : g.IsHomogeneous 1) : g = 0 := by
  by_contra eva_108
  have h := hg.totalDegree eva_108
  rw [eq_C_of_isEmpty g, totalDegree_C] at h
  exact absurd h (by decide)

theorem multivariate_polynomial_bound_17 : homogeneous_polynomial_condition := by
  intro m ι K _ _ _ f _ _ g hg
  rw [homogeneous_one_fin_zero_eq_zero hg]
  exact Ideal.zero_mem _

end w_arith.witt_homogeneous_certificate.operator_compatibility
