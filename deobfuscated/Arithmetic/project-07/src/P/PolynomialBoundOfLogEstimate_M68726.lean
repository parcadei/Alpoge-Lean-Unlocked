import P.ExistsUniformRelationBounds_M72764
import P.OneLeConstantSize_M01112

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem polynomial_bound_of_log_estimate (hf : polynomial_specialization_condition_11) (wed_100 : polynomial_frame_condition_1) (hs : evaluation_bound_of_negligible_height) (h_loc_5274 : encoding_polynomial_degree_hypothesis) : logarithmic_polynomial_condition := by
  intro ι κ φ _ _ _ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation Q J z ρ u g τ γ blo_104 hH
  have h_loc_7132 : (0 : ℝ) < J := lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos Q) (one_le_constant_size k)) blo_104
  obtain ⟨hz, hρ, hu⟩ := hH
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨by
    by_contra h
    push_neg at h
    have h0 : 0 ≤ derivation_finset_prod (z l) := Real.log_nonneg (le_max_left _ _)
    have : τ l * J < 0 := mul_neg_of_neg_of_pos h h_loc_7132
    linarith [(hz l).1], (hz l).2⟩
  obtain ⟨x, hA, hG, h_loc_1503⟩ := hf ι φ s k c1 curve_point_vanishing_of_fiber_hypotheses (by omega) valuation_extension_of_approximation g τ γ (fun j f => derivation_finset_prod (eval z (u j f)) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hu j hj).1 f).2.1, div_nonneg (Real.log_nonneg (le_max_left _ _)) h_loc_7132.le, by
      rw [div_le_iff₀ h_loc_7132]; linarith [((hu j hj).1 f).2.2.2]⟩, (hu j hj).2.2.1, (hu j hj).2.2.2⟩)
  exact ⟨x, wed_100 hs h_loc_5274 ι κ φ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation Q J z ρ u g τ γ x blo_104 ⟨hz, hρ, hu⟩ hA
    (fun i f hi => ((h_loc_1503 i f).1 hi).2), hA, hG⟩

theorem polynomial_growth_reduction (h1 : exists_dvd_of_box_dimension) (h_loc_7839 : term_presentation_condition) (h1f : integer_witt_filtration_le_of_congr) (h2 : card_common_zeros_le_of_not_dvd) (h_arg_3365 : polynomial_reduction_condition_37) (h_arg_8352 : polynomial_specialization_condition_11) (h_arg_10821 : polynomial_frame_condition_1) (h_arg_12921 : evaluation_bound_of_negligible_height) (h_loc_102 : polynomial_elimination_condition_11) (hlo_156 : exists_rational_representation) (h_loc_3669 : polynomial_elimination_uniformity)
    (h_loc_5274 : encoding_polynomial_degree_hypothesis) : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), bounded_index_polynomial_system_condition ι κ φ n s k := by
  intro ι κ φ _ _ _ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation
  obtain ⟨hk, hwf⟩ := h_arg_3365 ι κ φ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation
  refine ⟨finite_variable_data_list ι κ φ n s k, ?_, ?_⟩
  · intro T hT
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hT
    exact ⟨hwf x, hk, le_rfl⟩
  · intro Q J z ρ u g τ γ blo_104 hH
    obtain ⟨x, hV, hF⟩ := polynomial_bound_of_log_estimate h_arg_8352 h_arg_10821 h_arg_12921 h_loc_5274 ι κ φ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation Q J z ρ u g τ γ blo_104 hH
    refine ⟨paired_variable_data ι κ φ n s k x, List.mem_map.2 ⟨x, by simp, rfl⟩, integer_constraint_entry (s := s) (k := k) n z ρ u, hV, ?_⟩
    intro p _ N hp hN size_le_theta_pow hR
    exact h_loc_3669 h1 h_loc_7839 h1f h2 h_loc_102 hlo_156 h_loc_5274 ι κ φ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation z ρ u g τ γ x p N _ _
      (fun i f => derivation_finset_prod (eval z (u i f)) / J) (fun c => ⟨(hH.2.1 c).1.1, by rw [(hH.2.1 c).2]; exact dvd_zero _⟩)
      (fun j hj f => ((hH.2.2 j hj).1 f).1.1) hp hN size_le_theta_pow (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hF.2 hR hF.1

theorem polynomial_height_reduction (h1 : exists_dvd_of_box_dimension) (h_loc_7839 : term_presentation_condition) (h1f : integer_witt_filtration_le_of_congr) (h2 : card_common_zeros_le_of_not_dvd) (h_arg_3365 : polynomial_reduction_condition_37) (h_arg_8352 : polynomial_specialization_condition_11) (h_arg_10821 : polynomial_frame_condition_1) (h_arg_12921 : evaluation_bound_of_negligible_height) (h_loc_102 : polynomial_elimination_condition_11) (hlo_156 : exists_rational_representation) (h_loc_3669 : polynomial_elimination_uniformity)
    (h_loc_5274 : encoding_polynomial_degree_hypothesis) : constant_size_condition constantSizeC_1 :=
  constant_size_of_polynomial_bound (polynomial_growth_reduction h1 h_loc_7839 h1f h2 h_arg_3365 h_arg_8352 h_arg_10821 h_arg_12921 h_loc_102 hlo_156 h_loc_3669 h_loc_5274)

theorem prime_polynomial_reduction (h1 : exists_dvd_of_box_dimension) (h_loc_7839 : term_presentation_condition) (h1f : integer_witt_filtration_le_of_congr) (h2 : card_common_zeros_le_of_not_dvd) (h_arg_3365 : polynomial_reduction_condition_37) (h_arg_8352 : polynomial_specialization_condition_11) (h_arg_10821 : polynomial_frame_condition_1) (h_arg_12921 : evaluation_bound_of_negligible_height)
    (h_arg_5760 : elimination_condition_of_polynomial_size) (h_arg_3696 : arithmetic_growth_condition_1) (h_arg_2509 : uniform_polynomial_relation_condition) (h_arg_7721 : witt_evaluation_of_elimination) (h_arg_7848 : lattice_compatibility_of_initial_term_power) (h_arg_13831 : lattice_compatibility_of_monomial_remainder) (hlo_156 : exists_rational_representation) (h_loc_3669 : polynomial_elimination_uniformity) (h_loc_5274 : encoding_polynomial_degree_hypothesis) :
    constant_size_condition constantSizeC_1 :=
  polynomial_height_reduction h1 h_loc_7839 h1f h2 h_arg_3365 h_arg_8352 h_arg_10821 h_arg_12921 (h_arg_5760 h1f h_loc_5274 h_arg_3696 h_arg_2509 h_arg_7721 h_arg_7848 h_arg_13831) hlo_156 h_loc_3669 h_loc_5274

end w_arith.ConstantTuple_1
