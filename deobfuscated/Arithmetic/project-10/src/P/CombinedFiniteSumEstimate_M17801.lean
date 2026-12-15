module
public import P.NumberFieldExtensionProperty_M49231
public import P.PadicCurveRelation_M58766
public import P.ExistsFieldEstimateOfSmooth_M96125

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open AbcStatement_1 Corollaries_1.PrimeWeights_3

theorem combined_finite_sum_estimate {C₁ C₂ : ℕ → ℕ} (h₁ : uniform_finite_set_bound C₁)
    (h₂ : dedekind_ideal_count_condition C₂) (h_arg_4869 : finite_computability_condition_1) (h_arg_4807 : finite_computability_condition_2) (filtered_interpolant : integer_pair_region_finite)
    (h_le_5208 : finite_prime_condition_8) (h_arg_10365 : finite_prime_condition_40) (h_arg_342 : finite_prime_estimate_3)
    (h_loc_9872 : szpiro_pair_rescaling_prime_factor_bound) (h_loc_6431 : prime_finset_condition_12) (h_arg_4135 : prime_count_condition_1) (h_arg_4082 : prime_sum_condition)
    (h_loc_10044 : prime_product_condition) : prime_count_bounds C₁ C₂ :=
  h_loc_10044 h_arg_10365 h_arg_342 filtered_interpolant (h_arg_4082 h_loc_9872 h_arg_4807) C₁ C₂
    (h_arg_4135 h_loc_9872 C₁ C₂ (h_loc_6431 h_le_5208 h_arg_4869 C₁ C₂ h₁ h₂))

theorem weierstrass_prime_estimate_of_finite_sums (h₁ : finite_set_bound_of_measure_estimates) (h₂ : finite_count_bound_of_uniform_measure_bound)
    (h_loc_18119 : ∀ C₁ C₂, uniform_finite_set_bound C₁ → dedekind_ideal_count_condition C₂ → prime_count_bounds C₁ C₂)
    (h_arg_4869 : finite_computability_condition_1) (h_loc_13026 : finite_measure_hypothesis_1) (hCoeff : prime_set_estimate) (h_loc_2340 : prime_residue_condition_86)
    (h_loc_10044 : prime_weight_condition_9) : curve_prime_asymptotic_condition :=
  fun K C hK hC => h_loc_10044 hCoeff h_loc_13026 _ _ (h₂ K C hK hC) (h_loc_2340 h_arg_4869 _ (h₁ K C hK hC))
    (h_loc_18119 _ _ (h₁ K C hK hC) (h₂ K C hK hC))

theorem weierstrass_prime_condition_of_local_bounds (h : curve_prime_asymptotic_condition)
    (h_arg_9910 : prime_family_bound_spec local_discriminant_exponent) (h_loc_1847 : curve_prime_order_condition) :
    weierstrass_prime_condition_7 := by
  intro K C hK hC n X hX
  obtain ⟨hfin, hb⟩ := h K C hK hC local_discriminant_exponent h_arg_9910 n X hX
  have himage := (h_loc_1847 X).image_eq
  refine ⟨himage ▸ hfin.image _, ?_⟩
  rw [← himage, (h_loc_1847 X).injOn.ncard_image]
  exact hb

theorem prime_bound_of_weierstrass_prime_condition (h : weierstrass_prime_condition_7) : curve_prime_asymptotic_bound := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := exists_field_estimate_of_smooth hA
  obtain ⟨C, hC⟩ := exists_finset_bound_of_polynomial hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨combined_prime_bound (combined_measure_bound K C) (combined_growth_bound_1 (combined_measure_bound K C)) n, fun X hX => ?_⟩
  obtain ⟨hfin, hb⟩ := h K C hK hC n X hX
  refine ⟨hfin, hb.trans ?_⟩
  gcongr

theorem weierstrass_prime_asymptotics_of_estimates (h : curve_prime_asymptotic_bound) (hPos : curve_prime_asymptotic_equivalence)
    (h_arg_9910 : prime_family_bound_spec local_discriminant_exponent) (h_arg_12501 : prime_cardinality_bound_2) :
    weierstrass_prime_asymptotics :=
  fun hA hC => h_arg_12501 (hPos local_discriminant_exponent h_arg_9910).2 (h hA hC)

end Corollaries_1.ConductorCount_1
