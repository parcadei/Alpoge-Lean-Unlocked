module
public import P.CoefficientField_M36851

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

theorem polynomial_degree_of_finite_data (h_gt_5 : rank_coeff_mem_coefficient_field)
    (hdesc : ∀ g M : ℕ, genus_level_condition_1 g M)
    (h_arg_6268 : ∀ (g M : ℕ) (hM : 0 < M), positive_level_condition_3 g M hM)
    (h_loc_1736 : coefficient_field_polynomial_relation_condition) (h_arg_9720 : coefficient_field_polynomial_degree_condition)
    (hB : period_frame_polynomial_span_condition) (hχ : mv_polynomial_degree_condition_4) (hT : admissible_rank_indices_map_shift)
    (wed_100 : theta_coordinates_ne_zero) (h_loc_19963 : theta_data_equivalence_of_period_relation) (aev_102 : level_coefficient_degree_condition)
    (h_loc_9962 : coefficient_field_polynomial_factor_condition) (hhom : polynomial_support_condition_5)
    (hprime : number_field_measure_condition) (h_loc_11411 : uniform_model_arithmetic_height_condition) (h_loc_4213 : prime_eq_of_equal_transcendence_degree)
    (h_arg_3342 : polynomial_coefficient_condition_8) (house_zero_2 : chart_polynomial_condition) : positive_level_condition_on_multiples := by
  intro g
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_pos, fun M hM _ => house_zero_2 M hM⟩
  obtain ⟨M₁, hM₁, h₁⟩ := h_arg_9720 hB hχ hT wed_100 h_loc_19963 aev_102 g
  refine ⟨2 * M₁, by positivity, fun M hM hdvd => ?_⟩
  have h_loc_17252 : 2 ∣ M := Dvd.dvd.trans ⟨M₁, rfl⟩ hdvd
  have h2 : 2 ≤ M := Nat.le_of_dvd hM h_loc_17252
  exact h_loc_9962 hhom hprime h_loc_11411 h_loc_4213 h_arg_3342 g M hM hg h2 h_loc_17252
    (h₁ M hM (Dvd.dvd.trans ⟨2, by ring⟩ hdvd)
      (h_loc_1736 h_gt_5 g M hM (hdesc g M) (h_arg_6268 g M hM)))

theorem theta_property_of_divisible_levels (h_loc_14065 : arithmetic_polynomial_bound_22)
    (hcyc : primitive_root_embedding_coprime_power) (hbij : number_field_polynomial_bound_7) (aev_102 : level_coefficient_degree_condition)
    (hrefl : twisted_theta_ideal_eq_period_ideal_of_trivial) (h_arg_4676 : arithmetic_polynomial_relation) (ring_hom_ext_of_surjective_mod : complex_embeddings_conjugate_by_ring_aut)
    (hconj : positive_level_condition_on_multiples)
    (hN : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → siegel_coefficient_evaluation_identity g M hM)
    (hB : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      ∃ N₁ : ℕ, 0 < N₁ ∧ number_field_degree_bound_condition g M hM N₁) : polynomial_condition_over_number_field_1 := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := hconj g
  obtain ⟨M₂, hM₂, h₂⟩ := hN g
  obtain ⟨M₃, h_loc_4806, h₃⟩ := hB g
  refine ⟨M₁ * M₂ * M₃, by positivity, fun M hM hdvd => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃, by ring⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂, by ring⟩ hdvd
  obtain ⟨N₁, hN₁, hb⟩ := h₃ M hM d₃
  exact ⟨N₁, hN₁, h_loc_14065 hcyc hbij aev_102 hrefl g M hM N₁ (h_arg_4676 hcyc ring_hom_ext_of_surjective_mod g M hM (h₁ M hM d₁))
    (h₂ M hM d₂) hb⟩

end w_arith.AbelianHeights_1
