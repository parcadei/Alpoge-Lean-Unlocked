import P.PlacePolynomialVanishingCondition_M46287
import P.IsPolynomialMap_M46160
import P.SubmoduleMulMono_M14841

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.ridout_form_condition

theorem invariant_polynomial_relation (h_arg_5862 : mapped_polynomial_mem_witt_relation_span) (h_arg_9568 : mv_polynomial_expansion) (h_loc_21587 : polynomial_factorization_condition) (h_loc_22189 : is_polynomial_map_1)
    (h_loc_12608 : binary_form_membership) (h_loc_8631 : univariate_reduction_condition) (h_loc_16911 : polynomial_system_vanishing_condition) (h_arg_10534 : polynomial_relation_condition_2) (h_loc_15041 : multivariate_degree_bound_3)
    (hInv : witt_atlas_condition) (h_arg_9618 : polynomial_relation_hypothesis_3) (hRoot : multivariate_elimination_condition) (h_le_2504 : multivariate_polynomial_degree_condition) (h_arg_6780 : polynomial_expansion_condition)
    (h_arg_14371 : mv_polynomial_coordinate_condition) (h_loc_15176 : product_of_powers_dvd) (h_loc_22416 : polynomial_atlas_condition) (h_ne_79 : polynomial_elimination_reduction)
    (h_arg_11005 : place_polynomial_vanishing_condition) : number_field_polynomial_condition_17 := by
  intro q s l m κ d r k hC hd hq hr hl hk p _ hp L τ hτ
  have hE : 1 ≤ geometric_stage_bound d q s l m κ (d + 1) := by
    unfold geometric_stage_bound arithmetic_growth_bound_1
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hX : 0 < 100 * d * q * r ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)) (by positivity)
  have hY : 0 < arithmetic_growth_bound q m + arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m + geometric_stage_bound d q s l m κ (d + 1) := by omega
  have hSB : theta_table_size d q r s l m κ =
      100 * d * q * r ^ 4 * (arithmetic_growth_bound q m + arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m + geometric_stage_bound d q s l m κ (d + 1)) := rfl
  have rea_104 : r ^ 2 < p := by
    have h1 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ 4 ≤ 100 * d * q * r ^ 4 := Nat.le_mul_of_pos_left _ (by
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    have h3 := Nat.le_mul_of_pos_right (100 * d * q * r ^ 4) hY
    omega
  have hκ : κ < p := by
    have h1 : κ ≤ geometric_stage_bound d q s l m κ (d + 1) := by
      unfold geometric_stage_bound arithmetic_growth_bound_1
      have : 1 ≤ (8 * d) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 := Nat.le_mul_of_pos_left (arithmetic_growth_bound q m + arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m + geometric_stage_bound d q s l m κ (d + 1)) hX
    omega
  have cert : ∀ i, ∃ (h : MvPolynomial (Fin 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      disjoint_average_norm_dist_bounds p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) h ∈
        witt_polynomial_submodule p (PrimeLocalAnalysis.padic_matrix_set_transform p) m (L.root i) (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ :=
    fun i => hC p (PrimeLocalAnalysis.padic_matrix_set_transform p) (L.root i) (r ^ 2) (L.root_constant_coeff_injective i) rea_104 hκ
  choose h δ hh using cert
  refine ⟨coordinate_degree_bound d (lifting_degree_bound q s l m) (geometric_stage_bound d q s l m κ) δ, ?_⟩
  rw [← h_loc_8631 (PrimeLocalAnalysis.padic_matrix_set_transform p) d r (lifting_degree_bound q s l m) (geometric_stage_bound d q s l m κ) h δ]
  have h_le_515 : 2 * (theta_table_size d q r s l m κ / 2) ≤ k := by omega
  refine w_arith.A.filtered_derivative_induction (F := fun j => disjoint_average_norm_dist_bounds p (polynomial_multi_index d r m) (PrimeLocalAnalysis.padic_matrix_set_transform p)
    (auxiliary_coefficient_polynomial_1 (PrimeLocalAnalysis.padic_matrix_set_transform p) d r (lifting_degree_bound q s l m) (geometric_stage_bound d q s l m κ) h δ j)) hd h_le_515 ?_ ?_ ?_
  · exact h_arg_11005 hInv h_arg_9618 hRoot h_le_2504 h_arg_6780 h_arg_14371 h_loc_15176 h_loc_22416
      (h_ne_79 hInv h_arg_9618 hRoot h_le_2504 h_arg_6780 h_arg_14371 h_loc_15176 h_loc_22416) h_loc_16911 h_arg_10534 h_loc_15041 h_arg_5862 h_arg_9568 q s l m κ d r k hd (by omega) hr hl hk p hp L h δ
      (fun i => ⟨(hh i).2.1, (hh i).2.2.1, (hh i).2.2.2⟩) τ hτ
  · intro j hj _
    exact h_loc_22189 h_arg_5862 h_arg_9568 h_loc_21587 q s l m κ d r k hd (by omega) hr hk p hp L h δ
      (fun i => ⟨(hh i).1, (hh i).2.1, (hh i).2.2.1⟩) j hj
  · intro j hj1 hj2
    obtain ⟨h1, h2⟩ := h_loc_12608 q s l m κ d r hd (by omega) hr p (PrimeLocalAnalysis.padic_matrix_set_transform p) h δ
      (fun i => ⟨(hh i).2.1, (hh i).2.2.1⟩) τ hτ j hj1 hj2
    exact ⟨mem_iff_support_weight_le.2 fun a ha => le_trans (mem_iff_support_weight_le.1 h1 a ha) (by exact_mod_cast hk), h2⟩

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition
