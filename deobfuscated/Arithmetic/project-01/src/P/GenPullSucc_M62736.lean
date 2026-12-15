import P.DegreeExpressionLeCutoff_M67783

noncomputable section
namespace w_arith.FixedDegree_1.arithmetic_polynomial_system
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.AllDegreesForm_1
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace Data_1
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : Data_1 p α β κ)

private theorem generic_point_restricts_to_witt_lift : D.exi_109 ∘ Sum.inl = D.mapped_polynomial_witt_lift := rfl

private theorem witt_coordinate_eval_eq_algebra_map (F : AnalyticCoordinateData (padic_matrix_set_transform p) D.n α) :
    ev (padic_matrix_set_transform p) (fun _ : α => D.n) D.mapped_polynomial_witt_lift F = algebraMap _ D.Field F := by
  have h : ev (padic_matrix_set_transform p) (fun _ : α => D.n) D.mapped_polynomial_witt_lift = IsScalarTower.toAlgHom (padic_matrix_set_transform p) (AnalyticCoordinateData (padic_matrix_set_transform p) D.n α) D.Field := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [ev_variable, IsScalarTower.coe_toAlgHom', mapped_polynomial_witt_lift, WittVector.map_coeff]
    simp [exists_universal_support_polynomial, v.2]
    rfl
  rw [h, IsScalarTower.coe_toAlgHom']

private theorem universal_support_polynomial_estimate (P : MvPolynomial α (witt_vector_ring p)) :
    witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) D.mapped_polynomial_witt_lift P =
      WittVector.map (algebraMap (AnalyticCoordinateData (padic_matrix_set_transform p) D.n α) D.Field) (witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (exists_universal_support_polynomial p _ (padic_matrix_set_transform p)) P) := by
  rw [witt_vector_mv_polynomial_eval, witt_vector_mv_polynomial_eval, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
  congr 1

theorem pull_left_eq_sum_coordinate_data : pull p (padic_matrix_set_transform p) D.n .inl D.padic_coordinate_data = sum_coordinate_data p (padic_matrix_set_transform p) D.n (β := β) D.den := by
  have h := congrArg (fun w => WittVector.coeff w 0) (w_arith.V.is_adapted_family.WittBaseChange.witt_eval_substitution (p := p) (K := padic_matrix_set_transform p) D.n
    (Sum.inl : α → α ⊕ β) id D.den)
  simp only [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, id] at h
  rw [padic_coordinate_data, map_pow, sum_coordinate_data, witt_vector_mv_polynomial_eval, witt_vector_mv_polynomial_eval, coe_eval₂Hom, coe_eval₂Hom, MvPolynomial.algebraMap_eq]
  exact congrArg (· ^ p ^ (D.n - 1)) h

theorem generic_denominator_constant_coeff_ne_zero : (witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (D.exi_109 ∘ .inl) D.den).coeff 0 ≠ 0 := by
  rw [generic_point_restricts_to_witt_lift, universal_support_polynomial_estimate, WittVector.map_coeff]
  refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h0 => D.denominator_ne_zero_3 ?_
  rw [← pull_left_eq_sum_coordinate_data, padic_coordinate_data, h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), map_zero]

theorem witt_denominator_mul_lift_eq_one : witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) D.mapped_polynomial_witt_lift D.den * D.witt_lift = 1 := by
  have : CharP D.Field p :=
    charP_of_injective_algebraMap (algebraMap (padic_matrix_set_transform p) D.Field).injective p
  exact Ring.mul_inverse_cancel _ (WittVector.isUnit_of_coeff_zero_ne_zero _ D.generic_denominator_constant_coeff_ne_zero)

theorem padic_numerator_evaluation (l : β) :
    witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (D.exi_109 ∘ .inl) D.den * D.exi_109 (.inr l) = witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (D.exi_109 ∘ .inl) (D.num l) := by
  rw [generic_point_restricts_to_witt_lift, show D.exi_109 (.inr l) = D.witt_lift * witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) D.mapped_polynomial_witt_lift (D.num l) from rfl,
    ← mul_assoc, witt_denominator_mul_lift_eq_one, one_mul]

theorem gen_pull_succ (F : AnalyticCoordinateData (padic_matrix_set_transform p) D.n α) : D.eval_padic_coordinates (pull p (padic_matrix_set_transform p) D.n .inl F) = algebraMap _ D.Field F := by
  rw [eval_padic_coordinates, (D.cartier_image_condition_1 Sum.inl Sum.inl_injective).2.2.1, generic_point_restricts_to_witt_lift, witt_coordinate_eval_eq_algebra_map]

theorem padic_evaluation_injective : Function.Injective (ev (padic_matrix_set_transform p) (fun _ : α => D.n) (D.exi_109 ∘ .inl)) := by
  intro F G h
  rw [generic_point_restricts_to_witt_lift, witt_coordinate_eval_eq_algebra_map, witt_coordinate_eval_eq_algebra_map] at h
  exact IsFractionRing.injective _ _ h

theorem exists_valued_spanning_family (h : admissible_sequence_family p D.n D.den D.num D.ρ D.u (D.τ ∘ .inl) D.γ D.k D.len) :
    ∃ 𝒞 : ℕ → Submodule (padic_matrix_set_transform p) D.Field, D.ValuedSpanningFamily 𝒞 := by
  obtain ⟨𝒞, h𝒞⟩ := h D.Field D.exi_109 D.witt_lift D.witt_denominator_mul_lift_eq_one fun _ => rfl
  exact ⟨𝒞, h𝒞⟩

end Data_1
end w_arith.FixedDegree_1.arithmetic_polynomial_system
