import P.GenPullSucc_M62736
import P.CartierImageCondition_M76262

noncomputable section
namespace w_arith.FixedDegree_1.arithmetic_polynomial_system
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.AllDegreesForm_1
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace Data_1
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : Data_1 p α β κ)

private theorem extend_boolean_coordinates_pull (F : AnalyticCoordinateData (padic_matrix_set_transform p) D.n α) : D.extend_boolean_coordinates_1 (pull p (padic_matrix_set_transform p) D.n .inl F) = D.relation_term_substitution F := by
  have h1 : pull p (padic_matrix_set_transform p) D.n (Sum.inl : α → α ⊕ β) F =
      ev (padic_matrix_set_transform p) _ (fun s => exists_universal_support_polynomial p (fun _ : α ⊕ β => D.n) (padic_matrix_set_transform p) (Sum.inl s)) F := rfl
  rw [extend_boolean_coordinates_1, relation_term_substitution, h1, w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.witt_rename_ev]
  simp only [w_arith.V.is_adapted_family.WittBaseChange.map_support_polynomial]
  rfl

private theorem mapped_relation_evaluation (l : β) :
    WittVector.map (pull p (padic_matrix_set_transform p) D.n (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool)).toRingHom
      (rel p (padic_matrix_set_transform p) D.n D.den D.num l) = D.cubic_splitting_height_estimate (some (.inl l)) := by
  simp only [rel, cubic_splitting_height_estimate, graph_equations, witt_vector_mv_polynomial_eval, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub, map_mul,
    w_arith.V.is_adapted_family.WittBaseChange.witt_eval_substitution, w_arith.V.is_adapted_family.WittBaseChange.map_support_polynomial, eval₂_sub,
    eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def]

theorem transfer {b e : ℕ} (hb : 1 ≤ b) (h_loc_1268 : 2 * b ≤ D.k') (he : e * D.N ≤ b) {A : AnalyticCoordinateData (padic_matrix_set_transform p) D.n (α ⊕ β)}
    {Q : AnalyticCoordinateData (padic_matrix_set_transform p) D.n α} (hA : A ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 b) (hQ : Q ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 b)
    (h : algebraMap _ D.Field D.padic_coordinate_data ^ e * D.eval_padic_coordinates A = algebraMap _ D.Field Q) :
    D.relation_term_substitution D.padic_coordinate_data ^ (e + D.n * (2 * b - 1)) * D.extend_boolean_coordinates_1 (D.T A) -
      D.relation_term_substitution D.padic_coordinate_data ^ (D.n * (2 * b)) * D.relation_term_substitution Q ∈
        D.analytic_coordinate_submodule * weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (2 * b + D.n * D.N * (2 * b) : ℕ) := by
  obtain ⟨h_le_1636, hpd⟩ : ∃ h_le_1636, pull p (padic_matrix_set_transform p) D.n (Sum.inl : α → α ⊕ β) D.padic_coordinate_data = h_le_1636 := ⟨_, rfl⟩
  have h_loc_15222 : sum_coordinate_data p (padic_matrix_set_transform p) D.n (β := β) D.den = h_le_1636 := D.pull_left_eq_sum_coordinate_data.symm.trans hpd
  obtain ⟨A', hA'⟩ : ∃ A', A' = h_le_1636 ^ e * A - pull p (padic_matrix_set_transform p) D.n (Sum.inl : α → α ⊕ β) Q := ⟨_, rfl⟩
  have h_loc_6259 : ev (padic_matrix_set_transform p) _ D.exi_109 A' = 0 := by
    change D.eval_padic_coordinates A' = 0
    rw [hA', map_sub, map_mul, map_pow, ← hpd, D.gen_pull_succ, D.gen_pull_succ, h, sub_self]
  have h_mem_816 : flag_vanishing_condition p (padic_matrix_set_transform p) D.n D.den D.num A' :=
    D.tangent_finrank_eq_trdeg_of_adjoin_eq_top p (padic_matrix_set_transform p) α β D.Field D.n D.den D.num D.exi_109 A' D.cast_index_pos D.padic_evaluation_injective D.generic_denominator_constant_coeff_ne_zero
      D.padic_numerator_evaluation h_loc_6259
  have h_gt_5 := D.cartier_image_condition_1 (Sum.inl : α → α ⊕ β) Sum.inl_injective
  have h_loc_9844 : pull p (padic_matrix_set_transform p) D.n (Sum.inl : α → α ⊕ β) Q ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 b :=
    h_gt_5.1 1 b Q (by rw [Pi.one_comp]; exact hQ)
  have ten_101 : h_le_1636 ^ e ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (e * D.N : ℕ) := by
    have := pow_mem_weight_filtration_4 (w_arith.V.is_adapted_family.ArithmeticPolynomials_4.sum_coordinate_of_degree_le (β := β) D.cast_index_pos D.denominator_bound_1) e
    rw [h_loc_15222] at this
    simpa [Nat.cast_mul] using this
  have h_mem_181 : A' ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 ((2 * b : ℕ) : ℝ) := by
    have hb' : (e : ℝ) * D.N ≤ b := by exact_mod_cast he
    rw [hA']
    refine sub_mem (w_arith.V.is_adapted_family.ArithmeticPolynomials_4.mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 ten_101 hA) ?_)
      (w_arith.V.is_adapted_family.ArithmeticPolynomials_4.mem_binary_padic_weight_filtration_of_le h_loc_9844 ?_)
    · push_cast; linarith
    · push_cast; linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  have hT := D.mem_associated_submodule (2 * b) A' (by omega) h_mem_181 h_mem_816
  rw [h_loc_15222] at hT
  have h_loc_16018 : D.T A' = h_le_1636 ^ e * D.T A - pull p (padic_matrix_set_transform p) D.n (Sum.inl : α → α ⊕ β) Q * h_le_1636 ^ D.n := by
    have h_loc_3705 : D.T (pull p (padic_matrix_set_transform p) D.n (Sum.inl : α → α ⊕ β) Q) = pull p (padic_matrix_set_transform p) D.n (Sum.inl : α → α ⊕ β) Q * h_le_1636 ^ D.n := by
      rw [← mul_one (pull p (padic_matrix_set_transform p) D.n (Sum.inl : α → α ⊕ β) Q), D.le_map_matrix_of_local_hom, D.T_one, mul_one, h_loc_15222]
    rw [hA', map_sub, h_loc_3705, ← hpd, ← map_pow, D.le_map_matrix_of_local_hom]
  have hlo_102 : h_le_1636 ^ (e + D.n * (2 * b - 1)) * D.T A - h_le_1636 ^ (D.n * (2 * b)) * pull p (padic_matrix_set_transform p) D.n (Sum.inl : α → α ⊕ β) Q =
      h_le_1636 ^ (D.n * (2 * b - 1)) * D.T A' := by
    have h2 : D.n * (2 * b) = D.n * (2 * b - 1) + D.n := by
      rw [← Nat.mul_succ]; congr 1; omega
    rw [h_loc_16018, h2]
    ring
  have h_loc_13536 : (associated_submodule_2 p (padic_matrix_set_transform p) D.n (2 * b) (rel p (padic_matrix_set_transform p) D.n D.den D.num)).map D.extend_boolean_coordinates_1.toLinearMap ≤ D.analytic_coordinate_submodule :=
    ((D.cartier_image_condition_1 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).2.2.2.2 (some ∘ Sum.inl) _ D.cubic_splitting_height_estimate (2 * b)
      ((Option.some_injective _).comp Sum.inl_injective) fun l j _ => by
        rw [Function.comp_apply, ← D.mapped_relation_evaluation l]).trans (w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.witt_associated_submodule_mono h_loc_1268 _)
  have exists_weighted_homogeneous_monic_relation : ∀ c : ℝ, (weight_filtration_1 p _ (padic_matrix_set_transform p) 1 c).map D.extend_boolean_coordinates_1.toLinearMap ≤ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 c := by
    rintro c _ ⟨B, hB, rfl⟩
    exact (D.cartier_image_condition_1 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).1 1 c B (by rw [Pi.one_comp]; exact hB)
  have h1 := Submodule.mem_map_of_mem (f := D.extend_boolean_coordinates_1.toLinearMap) hT
  rw [Submodule.map_mul] at h1
  rw [← hlo_102] at h1
  have h2 := mul_le_mul' h_loc_13536 (exists_weighted_homogeneous_monic_relation _) h1
  rw [AlgHom.toLinearMap_apply, map_sub, map_mul, map_mul, map_pow, map_pow, ← hpd, D.extend_boolean_coordinates_pull,
    D.extend_boolean_coordinates_pull] at h2
  exact h2

end Data_1
end w_arith.FixedDegree_1.arithmetic_polynomial_system
