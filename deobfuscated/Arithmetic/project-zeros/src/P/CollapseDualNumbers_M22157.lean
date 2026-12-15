module
public import P.NormSqLowerBoundNear_M89301

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open dedekind_bound_1

theorem collapse_dual_numbers (h₁ : modular_submodule_condition) (h₂ : residue_submodule_condition) : False := by
  obtain ⟨a, e, K, n₀, ha, he, hK, L⟩ := hom_congruence_of_trace_nondegenerate h₁ h₂
  obtain ⟨cp, hlo_148⟩ := exists_finite_encoding
  obtain ⟨e', lie_bracket_eq_zero_of_ne, hP⟩ := exists_homogeneous_polynomial ⟨a, e, K, n₀, cp⟩ ha he hK
  obtain ⟨x, c, c₂, C, hc, hcx, hc₂, h_arg_9044, hxC, hW⟩ := exi_100 e'
  have h_loc_9582 : c ^ 8 ≤ x := (Nat.pow_le_pow_right (by omega) lie_bracket_eq_zero_of_ne).trans hcx
  obtain ⟨C', hT⟩ := wronskian_bounds_of_group_data hc h_loc_9582 h_arg_9044 hxC hc₂ hW
  obtain ⟨C₂, hX⟩ := exists_bound_of_wronskian (hc.trans ((Nat.le_self_pow (by norm_num) c).trans h_loc_9582)) hT
  obtain ⟨C₃, hY⟩ := card_le_pow_of_binary_map_height_bound (by omega) hc hcx h_arg_9044 hxC hc₂ hW hT
  obtain ⟨quadratic_forms_eq_sum_embeddings, β, paired_coordinate_map_1, h_le_7507, hq⟩ := exists_sign_labeling h₁ (x + 1)
  obtain ⟨P, h⟩ := hP ⟨e', x, C, C₂, C₃, quadratic_forms_eq_sum_embeddings, β, paired_coordinate_map_1⟩ rfl h_le_7507
  set k : subgroup_set_condition := ⟨a, e, K, n₀, cp⟩
  obtain ⟨φ, hφ⟩ := hq P.C₀ P.C₀' P.n h.x1 h.deformed_anticommutator h.cubic_parameter_bound
  obtain ⟨ε⟩ := norm_sq_lower_bound_near P.T' (P.l + 1)
  obtain ⟨ψ, hψ, hΘ⟩ := hlo_148 P.T (P.H + 1) P.π P.q P.b P.ThetaAdditionLaw h.l1 (Nat.succ_pos _) h.height_succ_le_pow_two h.base_le_threshold h.exists_square_decomposition_of_quartic
    (le_trans (by omega) h.exi_119) h.exists_affine_fourth_power_repr h.count_le_succ_height_mul_pi
  obtain ⟨cn⟩ : Nonempty (Fin (P.H + 1) × Fin P.π ⊕ Fin P.ArithmeticProjectorData × Bool ⊕ Fin P.skew_adjoint_of_hermitian_contraction ↪ modular_matrix_space P.T) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Nat.mul_comm, Nat.add_assoc] using h.exi_119)
  have h0 : card (@Val.WeightedColumnData Val.aeval_zero_of_universal_vanishing) = 0 := Fintype.card_eq_zero_iff.2 ⟨nofun⟩
  have hfac : card (@padic_presentation_condition Val.aeval_zero_of_universal_vanishing) = 6561 := by rw [@card_padic_presentation Val.aeval_zero_of_universal_vanishing, h0]; simp
  obtain ⟨V₁, E, v1, v2, v3, -, hE, h_loc_13446, hS⟩ := L Val.aeval_zero_of_universal_vanishing P.D₁ 1 (P.l + 1) P.I₁ P.Co P.coordinate_map_condition P.no
    (k.a * P.I₁ + 1) P.γ₁ P.padic_subfield_condition nofun h.def_101 h.ist_100 h.matrix_criterion_of_valuation_reduction h.parameter_product_le_1 h.cubic_threshold_le h.order_dvd_two_pow h.mul_count_le_two_pow_succ h.parameter_product_le_degree h.one_le_gamma h.gamma_le_two_pow_index le_rfl
    (by rw [hfac]; exact h.offset_add_mul_lt_two_pow)
  have hPl : card (P.modular_coordinate_reindexing k ε ψ cn).PadicComplexValuation = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.skew_adjoint_of_hermitian_contraction) := by simp
  refine finite_encoding_criterion (h.fin ε ψ cn φ fun v => (hφ.1 v).trans (by exact_mod_cast h.scaled_sum_le_degree)) (E := E) hψ
    (fun Kv _ => ?_) (fun z => ⟨(integral_test_bound_mono h.padic_field_derivation h.D1 _).trans (hE z).1, (hE z).2⟩) (fun f hf => ?_)
    fun j => eli_100 h L hX hY h_le_7507 hφ v1 v2 (by simpa [h0] using v3)
      (h_loc_13446 P.q₁ h.scaled_gamma_left_le_pow_two (by rw [hfac]; exact h.first_threshold_lower_bound) h.index_add_margin_le_q h.level_succ_le_q) ε ψ cn j
  · obtain ⟨Θ, hR, hx⟩ := hΘ Kv
    exact ⟨Θ, by simpa [Nat.mul_assoc] using hR, hx⟩
  · have commuting_matrix_polynomial_relation := hS P.T' P.T P.y P.n₁ P.σ₁ ε (P.modular_coordinate_reindexing k ε ψ cn).PadicComplexValuation ⟨P.DifferentialGeneratingSystem k, P.left_dyadic_scale, 1, 1, P.c₁, P.σ₁⟩
      (fun b => cond b (16 * k.a * 2 ^ (k.a * P.I₁) * P.n₁) (2 ^ P.T * ((P.H + 1) * card P.complex_parameter_condition_1))) h.mixed_anticommutator_eq_scaled_delta
      (hPl ▸ h.scaled_height_le_y) rfl h.nine_mul_y_mul_pow_le_two_pow h.two_pow_mul_sigma_le_n h.D1 rfl (differential_flat h) h.auxiliary_cost_le h.auxiliary_size_bounds_1 (by rw [hPl]; exact h.combined_cost_le_scaled_card)
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) f hf
    exact exists_independent_configuration commuting_matrix_polynomial_relation le_rfl (by simp) h.evr_100 h.blm_100 (Nat.two_pow_pos _) h.def_100 h.height_succ_le_pow_two h.adjoint_relation_of_local_coordinates h.base_le_threshold h.par_102 h.auxiliary_height_bound

end
end Ari_102.PolynomialEliminationData
