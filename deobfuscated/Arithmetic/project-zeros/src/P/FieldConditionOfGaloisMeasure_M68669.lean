module

public import P.IntegerScaleCutoff_M33881
public import P.GaloisFieldMeasureCondition_M09036
public import P.PeriodSeriesRelation_M59154

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem field_condition_of_galois_measure (hq : uniform_measure_condition) (hh : com_125.Field.Quantitative_1.galois_field_measure_condition L) : number_field_measure_condition_5 L := by
  intro w₀ β₀ hβ₀ h_loc_4690
  obtain ⟨ϖ, hgen, hconj, ind_103⟩ := DiscreteScaleBounds.exists_witt_coefficients_of_support_bound (L := L)
  obtain ⟨c₁, C, hc₁, hQ⟩ := hq β₀ hβ₀ h_loc_4690
  obtain ⟨c₁', C', h_loc_10947, hB⟩ := DiscreteScaleBounds.exists_positive_scale_threshold w₀ ϖ hβ₀ h_loc_4690 hc₁ C
  refine ⟨c₁', C', h_loc_10947, fun ϑ δ theta_pos_1 hδ A => ?_⟩
  set EventuallyRingHom : ℝ := max A 0 with h_loc_15843
  have h_ne_zero_861 : 0 ≤ EventuallyRingHom := le_max_right _ _
  obtain ⟨h_loc_12572, h_le_5650, hB1⟩ := hB ϑ theta_pos_1 δ hδ
  obtain ⟨h₀', h_arg_8613, h_loc_3705⟩ := hQ ϑ h_loc_12572 theta_pos_1 h_le_5650 (3 * EventuallyRingHom + 12)
  refine ⟨max h₀' (2 * EventuallyRingHom + 8), lt_max_of_lt_left h_arg_8613, fun a => ?_⟩
  obtain ⟨aQ, differential_coefficient_eval, h_le_3344⟩ := h_loc_3705 a
  obtain ⟨h_arg_6506, submodule_independence⟩ := hB1 EventuallyRingHom a aQ h_ne_zero_861
  obtain ⟨c₀, h_arg_1506, hc₀, hR1⟩ := DiscreteScaleBounds.primitive_generator_conjugate_bound w₀ hgen hconj ind_103 hβ₀ h_loc_4690 EventuallyRingHom a aQ h_arg_6506 h_ne_zero_861
  obtain ⟨a', x₂, finite_module_eq⟩ := submodule_independence c₀ h_arg_1506
  obtain ⟨c, h_loc_16318, h_le_389⟩ := hR1 differential_coefficient_eval
  refine ⟨a', c, fun B => ?_⟩
  obtain ⟨xQ, h_loc_21546⟩ := h_le_3344 B
  obtain ⟨x₁, h_loc_21996⟩ := h_le_389 B
  refine ⟨max (max xQ x₁) (max x₂ 1), fun x hx η hη complex_coordinates n hn hn' => ?_⟩
  have hxQ : xQ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx₂ : x₂ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have h_loc_18821 : η ≤ x ^ (-h₀') :=
    le_trans complex_coordinates (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _)))
  have h_loc_9023 : η ≤ x ^ (-(2 * EventuallyRingHom + 8)) :=
    le_trans complex_coordinates (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_right _ _)))
  have h_loc_20824 : (n : ℝ) ≤ x ^ (0.95 : ℝ) :=
    le_trans hn' (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hn1 : 1 ≤ n := by
    have h1 : (1 : ℝ) ≤ n := le_trans (Real.one_le_rpow hx1 theta_pos_1.le) hn
    exact_mod_cast h1
  obtain ⟨N, M, f, hN, hM, hsize, h_mem_156, h_loc_18941, h_loc_21504⟩ := h_loc_21546 x hxQ η hη h_loc_18821 n hn h_loc_20824
  obtain ⟨⟨hK1, h_loc_5694, h_le_6544, h_arg_9120, h_arg_1046, h_loc_23470⟩, hfin⟩ :=
    finite_module_eq x hx₂ η hη h_loc_9023 n hn1 hn hn' N M f hN hM hsize h_mem_156 h_loc_18941
  refine ⟨DiscreteScaleBounds.field_extension_bound_1 N n M (DiscreteScaleBounds.quartic_coordinate EventuallyRingHom x), DiscreteScaleBounds.extension_degree_bound_in_four_parameters N n M (DiscreteScaleBounds.quartic_coordinate EventuallyRingHom x),
    DiscreteScaleBounds.extension_degree_profile (n := n) (M := M) f (DiscreteScaleBounds.quartic_coordinate EventuallyRingHom x),
    DiscreteScaleBounds.extended_index_family (n := n) (M := M) f (DiscreteScaleBounds.quartic_coordinate EventuallyRingHom x) η x, hK1, h_loc_5694, h_le_6544, h_arg_9120, h_arg_1046, h_loc_23470, ?_⟩
  intro w hw sc h h_arg_4524 τ q _ tangent_size_one_of_height_axioms rat_norm_inv_two_le_one J
  obtain ⟨G, m, ν, sc', hnz, h_le_2285, h_loc_23757, h_lt_867, h_loc_10146, hn'', hT', lie_bracket_eq_zero_of_ne, hτ', h_arg_8796, h_arg_8392, h_arg_10422, h_arg_3285, ⟨h_le_6736⟩,
    matrix_submodule_condition_23, h_loc_5653, h_le_316, hnx, h_loc_16993⟩ :=
    h_loc_21996 x hx₁ η hη h_loc_9023 n hn1 hn' N M f hN hM hsize h_mem_156 w hw sc h h_arg_4524 q tangent_size_one_of_height_axioms rat_norm_inv_two_le_one
  haveI := hnz
  have h_le_3732 : 1 ≤ h := h_le_2285.exists_group_factorization.2.2.2.2.2.2.1
  obtain ⟨⟨congruent_one_pow, h_loc_23481, h_loc_16574, he, h_lt_646, h_le_1164⟩, dimension_eq_1, polynomial_data_16, submodule_norm_bounds⟩ :=
    hfin h h_le_3732 h_lt_867 q (DiscreteScaleBounds.auxiliary_dimension_bound_1 q (DiscreteScaleBounds.quartic_coordinate EventuallyRingHom x) (x ^ c₀) m) tangent_size_one_of_height_axioms rat_norm_inv_two_le_one h_arg_8392 h_arg_3285 ν h_loc_5653 h_le_316 τ
  have hP := h_loc_21504 (DiscreteScaleBounds.auxiliary_dimension_bound_1 q (DiscreteScaleBounds.quartic_coordinate EventuallyRingHom x) (x ^ c₀) m) h_arg_8392 h_arg_10422 w.exists_derivation_over_algebraic_extension sc' h h_arg_8796
  have projection_factor_idempotent : (0 : ℝ) ≤ x ^ (-(3 * EventuallyRingHom + 12)) := Real.rpow_nonneg (by linarith) _
  have hW := DiscreteScaleBounds.differential_membership_iff w sc h f q (DiscreteScaleBounds.quartic_coordinate EventuallyRingHom x) w₀ ϖ h_le_2285 τ hN hM hn1 matrix_submodule_condition_23 projection_factor_idempotent congruent_one_pow h_loc_23481
    (h_loc_16574.trans h_loc_23757) h_loc_5653 he (h_lt_646.trans h_loc_23757) (h_le_1164.trans h_loc_23757) h_loc_16993 sc' h_loc_10146 hn'' hT' lie_bracket_eq_zero_of_ne hτ' hP ⟨h_le_6736⟩ x hnx J
  exact DiscreteScaleBounds.scaled_measure_bound.mono hW dimension_eq_1 polynomial_data_16
    (submodule_norm_bounds.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left A 0))))

end ExtendedRiemannHypothesis_1
