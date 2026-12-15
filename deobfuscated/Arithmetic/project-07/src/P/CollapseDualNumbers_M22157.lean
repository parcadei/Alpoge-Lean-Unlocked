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
  obtain ⟨a, e, K, n₀, a1, e1, K1, L⟩ := hom_congruence_of_trace_nondegenerate h₁ h₂
  obtain ⟨cp, hp⟩ := exists_finite_encoding
  obtain ⟨e', differential_control_of_integrality, par⟩ := exists_homogeneous_polynomial ⟨a, e, K, n₀, cp⟩ a1 e1 K1
  obtain ⟨x, c, c₂, C, c2, complex_of_rooted_direction_system, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, xC, W⟩ := exi_100 e'
  have polynomial_criterion_of_valuation_bounds : c ^ 8 ≤ x := (Nat.pow_le_pow_right (by omega) differential_control_of_integrality).trans complex_of_rooted_direction_system
  obtain ⟨C₁, exists_rational_intertwiner_of_weight_vanishing⟩ := wronskian_bounds_of_group_data c2 polynomial_criterion_of_valuation_bounds integer_ring_criterion_of_saturation xC curve_point_vanishing_of_fiber_hypotheses W
  obtain ⟨C₂, X⟩ := exists_bound_of_wronskian (c2.trans ((Nat.le_self_pow (by omega) c).trans polynomial_criterion_of_valuation_bounds)) exists_rational_intertwiner_of_weight_vanishing
  obtain ⟨C₃, Y⟩ := card_le_pow_of_binary_map_height_bound (by omega) c2 complex_of_rooted_direction_system integer_ring_criterion_of_saturation xC curve_point_vanishing_of_fiber_hypotheses W exists_rational_intertwiner_of_weight_vanishing
  obtain ⟨n₁, β, K', K0, q⟩ := exists_sign_labeling h₁ (x + 1)
  obtain ⟨P, h⟩ := par ⟨e', x, C, C₂, C₃, n₁, β, K'⟩ rfl K0
  obtain ⟨φ, hφ⟩ := q _ _ _ h.x1 h.deformed_anticommutator h.cubic_parameter_bound
  obtain ⟨ε⟩ := norm_sq_lower_bound_near P.T' (P.l + 1)
  obtain ⟨ψ, p1, p2⟩ := hp P.T (P.H + 1) P.π P.q P.b P.ThetaAdditionLaw h.l1 P.H.succ_pos h.height_succ_le_pow_two h.base_le_threshold h.exists_square_decomposition_of_quartic
    (le_trans (by omega) h.exi_119) h.exists_affine_fourth_power_repr h.count_le_succ_height_mul_pi
  obtain ⟨cn⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (P.H + 1) × Fin P.π ⊕ Fin P.ArithmeticProjectorData × Bool ⊕ Fin P.skew_adjoint_of_hermitian_contraction)
    (β := modular_matrix_space P.T) (by simpa [add_assoc] using h.exi_119)
  have c0 : card Val.aeval_zero_of_universal_vanishing.WeightedColumnData = 0 := Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))
  have cf : card (@padic_presentation_condition Val.aeval_zero_of_universal_vanishing) = 6561 := by rw [card_padic_presentation, c0]; rfl
  obtain ⟨V₁, E, v1, v2, v3, -, integer_height_one_prime, v6, h_le_5573⟩ := L Val.aeval_zero_of_universal_vanishing P.D₁ 1 (P.l + 1) P.I₁ P.Co P.coordinate_map_condition P.no (a * P.I₁ + 1) P.γ₁ P.padic_subfield_condition
    Val.affine_relation_system h.def_101 h.ist_100 h.matrix_criterion_of_valuation_reduction h.parameter_product_le_1 h.cubic_threshold_le h.order_dvd_two_pow h.mul_count_le_two_pow_succ h.parameter_product_le_degree h.one_le_gamma h.gamma_le_two_pow_index le_rfl (cf ▸ h.offset_add_mul_lt_two_pow)
  have coordinate_field_const : card (P.modular_coordinate_reindexing ⟨a, e, K, n₀, cp⟩ ε ψ cn).PadicComplexValuation = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.skew_adjoint_of_hermitian_contraction) := by simp
  refine finite_encoding_criterion (h.fin ε ψ cn φ fun v => (hφ.1 v).trans (by exact_mod_cast h.scaled_sum_le_degree)) (E := E) p1
    (fun Kv _ => by simpa using p2 Kv) (fun z => ⟨(integral_test_bound_mono h.padic_field_derivation h.D1 _).trans (integer_height_one_prime z).1, (integer_height_one_prime z).2⟩) (fun f hf => ?_)
    fun j => eli_100 h L X Y K0 hφ v1 v2 (by rwa [c0, Nat.zero_add] at v3) (v6 P.q₁ h.scaled_gamma_left_le_pow_two (cf ▸ h.first_threshold_lower_bound) h.index_add_margin_le_q h.level_succ_le_q) ε ψ cn j
  exact exists_independent_configuration (𝓛 := P.modular_coordinate_reindexing ⟨a, e, K, n₀, cp⟩ ε ψ cn) (P := ⟨P.DifferentialGeneratingSystem _, P.left_dyadic_scale, 1, 1, P.c₁, P.σ₁⟩)
    (h_le_5573 P.T' P.T P.y P.n₁ P.σ₁ ε _ _ (cond · (16 * a * 2 ^ (a * P.I₁) * P.n₁) (2 ^ P.T * ((P.H + 1) * card P.complex_parameter_condition_1))) h.mixed_anticommutator_eq_scaled_delta
      (coordinate_field_const ▸ h.scaled_height_le_y) rfl h.nine_mul_y_mul_pow_le_two_pow h.two_pow_mul_sigma_le_n h.D1 rfl (differential_flat h) h.auxiliary_cost_le h.auxiliary_size_bounds_1 (coordinate_field_const ▸ h.combined_cost_le_scaled_card)
      (Nat.le_mul_of_pos_right _ (by positivity)) f hf) le_rfl (by simp) h.evr_100 h.blm_100 (by positivity) h.def_100 h.height_succ_le_pow_two h.adjoint_relation_of_local_coordinates h.base_le_threshold
    h.par_102 h.auxiliary_height_bound

end
end Ari_102.PolynomialEliminationData
