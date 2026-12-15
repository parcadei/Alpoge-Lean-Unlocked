module
public import P.PolynomialSpecializationCondition_M63833

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.Pol_100
open MvPolynomial

theorem polynomial_coordinate_criterion_1 : polynomial_specialization_condition_51 := by
  intro ι _ _ T ρ
  refine ⟨fun k => ∑ l, (complementary_jacobian T ρ).adjugate l k • pderiv (l : ι), fun k j => ?_⟩
  have h := congrFun (congrFun (Matrix.mul_adjugate (complementary_jacobian T ρ)) j) k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  change (∑ l, (complementary_jacobian T ρ).adjugate l k • pderiv (l : ι)) (ρ j) = _
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  by_cases hkj : k = j
  · subst hkj
    simpa [complementary_jacobian, mul_comm] using h
  · simpa [complementary_jacobian, mul_comm, hkj, Ne.symm hkj] using h

end w_arith.Variants_1.residue_model_polynomial_vector_condition.Pol_100
