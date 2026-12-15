module
public import P.MvPolynomialLiftingCondition_M21334
public import P.HomogeneousEliminationData_M34780

@[expose] public section

noncomputable section
namespace w_arith.ridout_form_condition.ValuationOperatorBounds
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace support_exponent_lower_bound

theorem shear_mul_inverse {A : Type} [CommRing A] (θ : A) : parameter_matrix_2 θ * !![-θ, 1; 1, 0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [parameter_matrix_2]

end support_exponent_lower_bound

theorem support_exponent_bound_of_lifting (hF : mv_polynomial_lifting_condition) : support_exponent_lower_bound := by
  intro p _ K _ _ _ m q θ μ₁ μ₂ T Q hP v e he I a ha
  have : Infinite (PolynomialIdentities_1.HomogeneousEliminationData K m) :=
    Infinite.of_injective _ (algebraMap K (PolynomialIdentities_1.HomogeneousEliminationData K m)).injective
  refine PolynomialIdentities_1.support_exponent_ge ?_ ha
  have eva_108 : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : RelationTerm (exponent_vector 3 (m + 1))) ≠ relation_term_value m :=
    fun l hl h => hl (congrArg (fun w : RelationTerm (exponent_vector 3 (m + 1)) => w.1.1) h)
  rw [map_coordinate_eval, hF p K m _ (PolynomialIdentities_1.homogeneous_elimination_map K m) (θ v) e]
  refine PolynomialIdentities_1.inverse_matrix_substitution_1 hP v (support_exponent_lower_bound.shear_mul_inverse (θ v)) he ?_ ?_ ?_ I
  · rw [PolynomialIdentities_1.constant_coeff_eq_variable_image]; exact PolynomialIdentities_1.univariate_projection_variable
  · rw [PolynomialIdentities_1.constant_coeff_eq_variable_image]; exact PolynomialIdentities_1.eval_zero_ne_zero_of_ne_distinguished (eva_108 2 (by decide))
  · rw [PolynomialIdentities_1.constant_coeff_eq_variable_image]; exact PolynomialIdentities_1.eval_zero_ne_zero_of_ne_distinguished (eva_108 0 (by decide))

end w_arith.ridout_form_condition.ValuationOperatorBounds
