import P.BoundedFamilyFinsetSum_M89598
noncomputable section
namespace w_arith.EffectiveForm_1
open MvPolynomial PolynomialRelations_1

theorem intermediate_field_polynomial_evaluation_1 : polynomial_extension_condition_17 := by
  intro T D
  have local_basis_condition := T.bounded
  exact {
    graph := scalar_family_of_reindex D
    eq := scalar_family_eq D
    ne := fun h h' => D.not (scalar_family_eq D h h')
    zero := scalar_family_zero local_basis_condition D
    one := scalar_family_one local_basis_condition D
    nat := scalar_family_nat_cast local_basis_condition D
    int := scalar_family_int_cast local_basis_condition D
    add := scalar_family_add local_basis_condition D
    sub := scalar_family_sub local_basis_condition D
    neg := scalar_family_neg local_basis_condition D
    mul := scalar_family_mul local_basis_condition D
    inv := scalar_family_inv local_basis_condition D
    div := scalar_family_div local_basis_condition D
    pow := scalar_family_pow local_basis_condition D
    ite := scalar_family_ite D
    sum := scalar_family_finset_sum local_basis_condition D
    prod := scalar_family_finset_product local_basis_condition D
    det := scalar_family_det local_basis_condition D
    aeval := scalar_family_aeval local_basis_condition D
    elim := parameterized_family_sum
    indep := linear_independence_matrix_condition_2 local_basis_condition D }

end w_arith.EffectiveForm_1
