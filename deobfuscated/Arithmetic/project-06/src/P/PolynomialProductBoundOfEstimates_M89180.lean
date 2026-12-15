import P.IntegerLogSizeInfinitePlaceLaws_M20832

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField
open w_arith.translated_modular_norm (lie_hom_of_commutator)
open w_arith.E.finsupp_integer_weight_compatibility (augmented_variable_index base_or_paired_fiber_index aeval_sum_eq_zero_iff augmented_variable packing_parameter_bound_1 inv_forty_mul_sixth_power exists_integral_lift_of_integer trace_projected_ad_mul_ad diagonal_homeomorph level_operator_weight augmented_variable_weight transform_filtered_polynomial determinant_equations_of_special_linear polynomial_size_bound_of_real_parameter)

private theorem weight_nonneg_of_depth_bound {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (blo_104 : 0 < J)
    (h : lie_hom_of_commutator x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ lie_hom_of_commutator x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 blo_104
  linarith

theorem polynomial_product_bound_of_estimates (hH : integer_log_size_infinite_place_laws) (hW : number_field_polynomial_hypothesis_1) (hP : filtration_condition_2) : polynomial_product_bound := by
  intro F _ _ ι _ n s k _ hn hnk hs J z u g τ γ M blo_104 hz hu hM h_loc_9014
  have h_le_4907 : ∀ l, 0 ≤ τ l := fun l => weight_nonneg_of_depth_bound blo_104 (hz l).1
  exact ⟨h_le_4907, (hW ι n s k τ u hn hnk fun l => ⟨h_le_4907 l, (hz l).2⟩).2.1,
    hP hH F ι n s k hn hnk hs J z u g τ γ M blo_104 hz hu hM h_loc_9014⟩

theorem number_field_prime_criterion_6 (hN : prime_log_bounds_of_vojta) (hH : integer_log_size_infinite_place_laws) (hO : augmented_coordinate_log_bound) (h_loc_15241 : first_pair_augmented_coordinate_bounds) (hSC : last_pair_augmented_coordinate_bounds) : number_field_polynomial_condition_34 := by
  intro hT F _ _ ι _ n s k _ hn hnk _ Q' J z u τ q c blo_104 hz h_loc_19390 hq rat_norm_inv_two_le_one hc
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨h_loc_16021, -, hlo_102, h_le_8739, hQq, h_loc_16921⟩ := hN hT F k Q' q J hk blo_104 hq rat_norm_inv_two_le_one
  have hz' : ∀ l, lie_hom_of_commutator (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4 :=
    fun l => ⟨(hz l).1, weight_nonneg_of_depth_bound h_loc_16021 (hz l).1, (hz l).2⟩
  have h_loc_12522 := hO F ι n s k hn hnk Q' J z u τ q c h_loc_16021 hq h_le_8739 hz'
  have h_loc_5112 := h_loc_15241 hH F ι n s k hn hnk Q' J z u τ q c h_loc_16021 hq h_le_8739 hQq hz' (fun j => (h_loc_19390 j j.2).1)
  have h_loc_13714 := hSC hH F ι n s k hn hnk Q' J z u τ q c h_loc_16021 hq h_le_8739 hQq h_loc_16921 hz' (fun j => h_loc_19390 j j.2)
    (fun j => hc j j.2)
  refine ⟨?_, hlo_102⟩
  rintro (l | ⟨⟩ | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact h_loc_12522.1 l
  · exact h_loc_12522.2
  · fin_cases a
    · exact h_loc_5112 j 0 (Or.inl rfl)
    · exact h_loc_5112 j 1 (Or.inr rfl)
    · exact h_loc_13714 j 2 (Or.inl rfl)
    · exact h_loc_13714 j 3 (Or.inr rfl)

theorem number_field_bound_of_local_estimates (hS : relative_log_height_polynomial_condition) (hV : comparison_family_condition) : lattice_period_condition := by
  intro F _ _ ι κ _ _ n s k _ _ hn hnk _ integral_transform_congruence Q' J z ρ u τ q c blo_104 hQ hτ hρ hq
  obtain ⟨h_mem_816, mat_106⟩ := hV F ι κ n s k J z ρ u τ q c hq fun i => (hρ i).2
  exact ⟨fun i => ⟨hS F ι κ n s k hn hnk integral_transform_congruence Q' J ρ u τ blo_104 hQ hτ (fun i => (hρ i).1) i, h_mem_816 i⟩, mat_106⟩

theorem number_field_bound_of_weight_estimate (hM : finite_rank_condition) (hW : section_condition) : exponent_encoding_condition := by
  intro F _ _ ι κ _ _ n s k τ ρ u R _ σ hτ hρ
  refine ⟨?_, hW F ι κ n k τ ρ R σ hτ hρ⟩
  rintro (i | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact hM ι s (𝓞 F) R σ (exists_integral_lift_of_integer n k τ) (weighted_polynomial_index n k τ ρ i) (ρ i)
  · fin_cases a <;> simp [relativeLogHeight_1]

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
