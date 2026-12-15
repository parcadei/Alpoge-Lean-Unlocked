module
public import P.VariableMemDegreeOne_M99097

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma localized_variable_ratio_ne_zero :
    HomogeneousLocalization.Away.mk binary_polynomial_spaces (variable_mem_degree_one 0) 1 (X 1)
      (by simpa using variable_mem_degree_one 1) ≠ 0 := by
  intro h
  have h' := congrArg HomogeneousLocalization.val h
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero,
    Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at h'
  obtain ⟨⟨m, hm⟩, hm0⟩ := h'
  obtain ⟨k, rfl⟩ := hm
  simp only [mul_eq_zero, pow_eq_zero_iff', X_ne_zero, false_and, or_self] at hm0

theorem scheme_integrality : scheme_condition := by
  intro _ _ h
  apply localized_variable_ratio_ne_zero
  unfold generic_rational_function at h
  have h1 := ((Scheme.germToFunctionField_injective base_scheme_1 (standard_chart 0)).eq_iff'
    (map_zero _)).mp h
  have h2 := congrArg
    (Proj.basicOpenIsoAway binary_polynomial_spaces (X 0) (variable_mem_degree_one 0) one_pos).inv.hom h1
  simpa using h2

end w_arith.V.SchemeSetting_1
