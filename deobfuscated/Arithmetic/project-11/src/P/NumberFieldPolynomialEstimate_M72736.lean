import P.PolynomialHeightBound_M87940

noncomputable section
namespace ExplicitBounds_1.ArithmeticCoordinates
open w_arith
open NumberField Polynomial _root_.ExplicitBounds_1.Curves_1

theorem number_field_polynomial_estimate_12 : ternary_bound_condition_1 polynomial_degree_bound_14 := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst h_loc_15676 hJt
  rw [← zero_add Q] at h_loc_15676
  obtain ⟨exists_normalized_moment_derivative, hX1, hXD, eval2_smul_of_is_homogeneous⟩ := specialization_degree_lower_bounds a N d F hd G α β lam hD s t hst
  have hc1 := (combined_polynomial_bound_dominates (Curves_1.combine_ternary_degree_bounds
      (Curves_1.derived_degree_bound Curves_1.auxiliary_degree_bound_2)
    Curves_1.arithmetic_degree_bound) (Curves_1.combined_degree_bound_3
        (Curves_1.recursive_degree_estimate_1 Curves_1.auxiliary_degree_bound_2) Curves_1.logarithmic_degree_bound_parameter)
    (Curves_1.ternary_function_degree_bound Curves_1.auxiliary_degree_bound_2) a N d 0 Q).2.2.2.1
  have hcR : (Curves_1.combine_ternary_degree_bounds (Curves_1.derived_degree_bound Curves_1.auxiliary_degree_bound_2)
      Curves_1.arithmetic_degree_bound a N d : ℝ) *
      local_polynomial_height G α β lam < AbcStatement_1.ht t :=
    (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hc1) (by linarith)).trans h_loc_15676
  rcases eval2_smul_of_is_homogeneous with h_loc_18716 | ⟨rational_matrix_algebra_extension_condition, α₁, β₁, h_arg_5326, m0, z, hne_107, h_mem_428, combine_polynomial_atlases, h_loc_20484, h_loc_17461, nonvanishing_on_closed_ball_of_frequently, commute_adjoin_of_commute_pow, hlo_150, hz,
    hlo, height_linear_forms_le, hm0, h_loc_8439, hei_103, hxz⟩
  · linarith
  obtain ⟨E₃, specialize_rename_eq_aeval, h_arg_5632, h_arg_7680⟩ := weighted_monic_integral_estimate a N d F hd rational_matrix_algebra_extension_condition α₁ β₁ h_arg_5326 _
    (by positivity) hne_107 h_mem_428 hei_103 combine_polynomial_atlases h_loc_20484 h_loc_17461 nonvanishing_on_closed_ball_of_frequently
  set c1 := Curves_1.combine_ternary_degree_bounds (Curves_1.derived_degree_bound Curves_1.auxiliary_degree_bound_2)
      Curves_1.arithmetic_degree_bound
  have hΛ : 0 ≤ (c1 a N d : ℝ) * local_polynomial_height G α β lam := by positivity
  have h_loc_8973 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤
      AbcStatement_1.ht t + c1 a N d * local_polynomial_height G α β lam := by simpa [Curves_1.weight_vector] using hz 0
  have h_loc_9725 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤
      AbcStatement_1.ht t + c1 a N d * local_polynomial_height G α β lam := by simpa [Curves_1.weight_vector] using hz 2
  obtain ⟨E, h_loc_1940, h_arg_3007, h_loc_1640, h_loc_16582⟩ := weighted_monic_height_estimate_1 a N d F hd rational_matrix_algebra_extension_condition m0 z E₃ _ _ hΛ
    (by linarith) specialize_rename_eq_aeval hne_107 combine_polynomial_atlases commute_adjoin_of_commute_pow h_loc_8973 h_loc_9725 hm0 h_loc_8439 hei_103 hxz fun q => (hlo_150 q).2.2
  obtain ⟨h_loc_7132, -, h_le_1874, one_sub_commutes_ad, h_le_4907, h_le_7537, h_loc_6533, h_loc_878, h_le_2154, h_loc_15008, h_arg_4865⟩ :=
    height_window_inequality c1 (Curves_1.combined_degree_bound_3 (Curves_1.recursive_degree_estimate_1 Curves_1.auxiliary_degree_bound_2) Curves_1.logarithmic_degree_bound_parameter)
      (Curves_1.ternary_function_degree_bound Curves_1.auxiliary_degree_bound_2) a N d 0 Q hD.a1 hD.N2 exists_normalized_moment_derivative _ _ _
          (derivation_finset_prod E) hX1 h_loc_15676 hlo height_linear_forms_le
      (by linarith)
  have h_loc_16021 : (J₀ : ℝ) ≤ ((10 * max a d : ℕ) : ℝ) * AbcStatement_1.ht t :=
    hJt.trans (le_mul_of_one_le_left ((Nat.cast_nonneg J₀).trans hJt)
      (by exact_mod_cast (by omega : 1 ≤ 10 * max a d)))
  generalize ((10 * max a d : ℕ) : ℝ) * AbcStatement_1.ht t = J at *
  generalize (AbcStatement_1.ht t + c1 a N d * local_polynomial_height G α β lam) / J = τ at *
  refine ⟨J, rational_matrix_algebra_extension_condition, m0, z, τ, E, h_loc_16021, (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)).trans h_le_1874,
    h_le_4907, fun l => ⟨?_, ?_⟩, fun i => ⟨(hlo_150 i).1, fun m => ?_, (hlo_150 i).2.2⟩, h_le_2154, h_loc_15008, h_loc_1940, h_arg_4865,
    fun p _ σ h_loc_19534 hkp => ?_⟩
  · exact (hz l).trans_eq (by linear_combination (-(Curves_1.weight_vector a l)) * h_le_7537)
  · fin_cases l <;> simp [Curves_1.weight_vector] <;> linarith
  · exact (mul_le_mul_of_nonneg_left ((hlo_150 i).2.1 m) (Nat.cast_nonneg Q)).trans one_sub_commutes_ad
  · obtain ⟨h_loc_10291, h_ne_zero_1021, h_ne_zero_299, hx', hm', h_loc_22248⟩ := h_loc_16582 p σ h_loc_19534
    exact ⟨_, _, _, h_loc_10291, h_arg_7680 p σ (fun h => h_loc_19534 (h.trans h_arg_3007)) hkp, h_ne_zero_1021, h_ne_zero_299, hx', hm', h_loc_22248⟩

end ExplicitBounds_1.ArithmeticCoordinates
