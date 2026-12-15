import P.IntegralMatrixEstimate_M97086

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField w_arith MvPolynomial NumberFieldCoordinates EffectiveSubspace_1.NumberFieldCoordinates

theorem number_field_independence_estimate_1 : fueter_polya_statement := by
  intro pre_100 cN coordinate_field_const finite_point_modification filtered_interpolant h_loc_6447 h_arg_14099 h_arg_3328 h_loc_1383 N q d t u hN F _ _ hd B dif_105 T h_loc_6440 arithmetic_parameter_bound_3 y hli c a
      J hc1 nor_101
    height_bihomogeneous_le polynomial_relation_iff h_le_7598 h_loc_11950 hinf hfin hvol blo_104 h_loc_6340 ξ hξ h_arg_11728 h_arg_4997
  have exists_normalized_moment_derivative : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hlH : 0 ≤ Real.log (integral_matrix_family_height B) := Real.log_nonneg (one_le_matrix_family_height B)
  have h_le_3732 : 1 ≤ packing_matrix_height B := by unfold packing_matrix_height; linarith
  have h_le_1965 : Real.log (integral_matrix_family_height B) ≤ packing_matrix_height B - 1 := by unfold packing_matrix_height; linarith
  have hY : pre_100 N q d t u + cN N q d t u + coordinate_field_const N q d t u + 1 ≤ coordinate_field_bound_1 pre_100 cN coordinate_field_const N q d t u := by
    unfold coordinate_field_bound_1; exact Nat.le_mul_of_pos_left _ (by positivity)
  have submodule_norm_bounds : 4 ≤ coordinate_field_bound_1 pre_100 cN coordinate_field_const N q d t u := by
    unfold coordinate_field_bound_1
    exact le_trans (by omega : 4 ≤ 4 * 1) (Nat.mul_le_mul (by omega) (by omega))
  have hcF : ∀ k : ℕ, k ≤ coordinate_field_bound_1 pre_100 cN coordinate_field_const N q d t u → (k : ℝ) * packing_matrix_height B ≤ J := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)) blo_104
  have differential_compatibility_5 : 4 ≤ J := by
    have h_loc_6363 : (4 : ℝ) ≤ coordinate_field_bound_1 pre_100 cN coordinate_field_const N q d t u := by exact_mod_cast submodule_norm_bounds
    nlinarith
  have h_loc_16021 : 0 ≤ J := by linarith
  obtain ⟨num, ε, θ, hI⟩ := finite_point_modification N q d t u hN F hd B dif_105 h_loc_6440 y hli c J hc1 nor_101 hinf
      (hcF _ (by omega))
  obtain ⟨eva_110, y', A, M, hF⟩ :=
    filtered_interpolant N q d t u hN F hd B dif_105 T arithmetic_parameter_bound_3 y hli a J height_bihomogeneous_le polynomial_relation_iff h_le_7598 h_loc_11950 hfin hI.coordinate_norm_le
        (hcF _ (by omega)) h_loc_6340
  obtain ⟨j₁, j₂, sec_103, M₀, a', cc, gg, s₀, t₀, h', hP⟩ :=
    h_loc_6447 N q d t u hN F hd B y hli J hI.coordinate_norm_le (hcF _ (by omega)) ξ hξ h_arg_11728 h_arg_4997
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have matrix_comparison_of_local_data : 0 < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have h_le_2022 : 0 ≤ h' := by
    by_contra hneg
    push_neg at hneg
    have := mul_nonpos_of_nonneg_of_nonpos matrix_comparison_of_local_data.le hneg.le
    linarith [hP.h_pos]
  have hle_103 : w_arith.derivation_finset_prod M ≤ J := hF.lower_bound_eq_1.trans (hcF _ (by omega))
  have h_loc_21733 : w_arith.derivation_finset_prod M₀ ≤ J := hP.integrality_witness_eq.trans (hcF _ (by omega))
  have hsize := auxiliary_matrix_place_estimate hN exists_normalized_moment_derivative h_loc_16021 hI hF hP
  refine ⟨integral_matrix_parameters (t := t) B (infinite_place_index num h_loc_6440) y ε θ eva_110 y' A a' cc gg s₀ t₀,
      infinite_place_index num h_loc_6440, M, M₀, sec_103, j₁, j₂,
    enumerated_place_coefficient num c, h', ?_⟩
  refine
    { rel := ?_
      coeff := ?_
      size := hsize
      weight := ?_
      valuation_det_le_of_span := normalized_coordinate_bounds_1 num hc1 nor_101
      hb := h_le_2022
      valuation_automorphy_factor_le := hP.valuation_automorphy_factor_le
      derivation_criterion_of_generators := hP.derivation_criterion_of_generators
      height_data_reindex := ?_
      ne := ?_
      small := ?_ }
  · exact auxiliary_matrix_specialization (t := t) B (infinite_place_index num h_loc_6440) y ε θ eva_110 y' A a' cc gg s₀ t₀ M M₀ sec_103
        j₁ j₂ hF.local_family_eq hF.dedekind_identity
      hP.exists_compatible_ring_extension hP.primitive_extension_bound hP.pow_mem_span_of_homogeneous
  · intro x m
    refine generator_bound_of_house_le _ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) ?_
    exact (house_coeff_le_height_2 _ m).trans ((auxiliary_entry_height_le hN B
        (infinite_place_index num h_loc_6440) M M₀ sec_103 hP.valuation_automorphy_factor_le j₁ j₂ x).trans
      ((representation_defect_bound (by omega) B M M₀).trans (Real.exp_le_exp.2
        (coordinate_height_combination pre_100 cN coordinate_field_const (by omega) h_le_3732 h_le_1965 hF.lower_bound_eq_1 hP.integrality_witness_eq))))
  · exact auxiliary_variable_weight_le hN exists_normalized_moment_derivative (normalized_coordinate_bounds_1 num hc1 nor_101) h_le_2022 hP.h_le
  · have h_loc_23798 : ∀ n : ℕ, n ≤ self_pairing_eq_one_of_not_isomorphic N q d t u → (n : ℝ) * J ≤ self_pairing_eq_one_of_not_isomorphic N q d t u * J := fun n hn =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h_loc_16021
    obtain ⟨hNB, -, h_loc_15222, -, -, hwB, hlo_156⟩ := auxiliary_polynomial_bound_lower_bounds N q d t u
    have h_loc_24226 : d * initial_kappa_bound N q d t ≤ self_pairing_eq_one_of_not_isomorphic N q d t u := by
      have := auxiliary_bound_fourth_pow_le N q d t u
      have h2 : d * initial_kappa_bound N q d t ≤ auxiliary_polynomial_bound N q d t u * auxiliary_polynomial_bound N q d t u := Nat.mul_le_mul h_loc_15222 hwB
      have h3 : auxiliary_polynomial_bound N q d t u * auxiliary_polynomial_bound N q d t u ≤ auxiliary_polynomial_bound N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have h_le_4383 : 2 * d * N ≤ self_pairing_eq_one_of_not_isomorphic N q d t u := by
      have := auxiliary_bound_fourth_pow_le N q d t u
      have h2 : d * N ≤ auxiliary_polynomial_bound N q d t u * auxiliary_polynomial_bound N q d t u := Nat.mul_le_mul h_loc_15222 hNB
      have h3 : auxiliary_polynomial_bound N q d t u * auxiliary_polynomial_bound N q d t u ≤ auxiliary_polynomial_bound N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 2 * d * N = 2 * (d * N) := by ring
      omega
    intro j hj
    cases j with
    | zero =>
      have hz : integral_matrix_parameters (t := t) B (infinite_place_index num h_loc_6440) y ε θ eva_110 y' A a' cc gg s₀ t₀ (auxiliary_index_rec 0) =
          (∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ * ∏ g, eva_110 g ^ fueter_polya_count N q t := rfl
      rw [hz]
      have hφ : translated_modular_norm.lie_hom_of_commutator ((∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ * ∏ g, eva_110 g ^ fueter_polya_count N q t) ≤
          (initial_kappa_bound N q d t : ℝ) * J :=
        hsize (auxiliary_variable_index_1.exists_scaled_comparison_maps)
      have h_ne_zero_999 : Algebra.norm ℤ ((∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ) ≠ 0 :=
          Algebra.norm_ne_zero_iff.2 hI.exists_weighted_pullback_1
      have hu0 : ∀ g, Algebra.norm ℤ (eva_110 g) ≠ 0 := fun g => Algebra.norm_ne_zero_iff.2 (hF.window_unit_ne_zero g)
      have hnorm : (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ * ∏ g, eva_110 g ^ fueter_polya_count N q t) : ℝ) =
          (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ) : ℝ) *
            ∏ g, ((Algebra.norm ℤ (eva_110 g) : ℤ) : ℝ) ^ fueter_polya_count N q t := by
        simp only [map_mul, map_prod, map_pow]
        push_cast
        ring
      have hsum : Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ) : ℝ)| +
          ∑ g, (fueter_polya_count N q t : ℝ) * Real.log |(Algebra.norm ℤ (eva_110 g) : ℝ)| ≤
          w_arith.derivation_finset_prod (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ * ∏ g, eva_110 g ^ fueter_polya_count N q t)) := by
        refine le_trans (le_of_eq ?_) (log_abs_int_le _)
        rw [hnorm]
        simp only [Real.log_abs]
        rw [Real.log_mul (by exact_mod_cast h_ne_zero_999)
          (Finset.prod_ne_zero_iff.2 fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g)),
          Real.log_prod (fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g))]
        simp only [Real.log_pow]
      refine ⟨?_, h_arg_14099 N q d t u _ _ _ _ _ J hN exists_normalized_moment_derivative (by linarith) hvol hI.kappa_inequality hF.local_exponent_sum_sub_correction hsum⟩
      calc w_arith.derivation_finset_prod (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ * ∏ g, eva_110 g ^ fueter_polya_count N q t))
          ≤ d * translated_modular_norm.lie_hom_of_commutator ((∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ * ∏ g, eva_110 g ^ fueter_polya_count N q t) := (h_loc_1383 d F hd _).1
        _ ≤ d * ((initial_kappa_bound N q d t : ℝ) * J) := mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg _)
        _ = ((d * initial_kappa_bound N q d t : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := h_loc_23798 _ h_loc_24226
    | succ j =>
      have hz : integral_matrix_parameters (t := t) B (infinite_place_index num h_loc_6440) y ε θ eva_110 y' A a' cc gg s₀ t₀
          (auxiliary_index_rec (j + 1)) = cc := rfl
      rw [hz]
      have h_loc_16871 : Algebra.norm ℤ cc ≠ 0 := Algebra.norm_ne_zero_iff.2 hP.coefficient_condition_eq
      refine ⟨?_, h_arg_3328 N q d t u h' _ J hN exists_normalized_moment_derivative (by linarith) hP.h_pos hP.h_le
        (hP.norm.trans (log_abs_int_le _)) (j + 1) (by omega) hj⟩
      have h_loc_20091 : (1 : ℝ) ≤ d := by exact_mod_cast exists_normalized_moment_derivative
      have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hcc : (1 + 1 / (4 * (d : ℝ))) * h' * J ≤ 2 * N * J :=
        mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) h_loc_16021
      calc w_arith.derivation_finset_prod (Algebra.norm ℤ cc) ≤ d * translated_modular_norm.lie_hom_of_commutator cc := (h_loc_1383 d F hd _).1
        _ ≤ d * (2 * N * J) := mul_le_mul_of_nonneg_left (hP.size_bound.trans hcc) (Nat.cast_nonneg _)
        _ = ((2 * d * N : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := h_loc_23798 _ h_le_4383
  · show Algebra.norm ℤ ((∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ
        cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det ≠ 0
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hF.modulus_ne_zero_1)
        hP.integer_ring_data_eq) ?_
    · exact Algebra.norm_ne_zero_iff.2 hI.exists_weighted_pullback_1
    · exact Algebra.norm_ne_zero_iff.2 hP.g_ne_zero
    · exact Algebra.norm_ne_zero_iff.2 hP.coefficient_condition_eq
    · exact Finset.prod_ne_zero_iff.2 fun f _ => Algebra.norm_ne_zero_iff.2 (dif_105 f)
  · show w_arith.derivation_finset_prod (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ
        cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det) ≤ self_pairing_eq_one_of_not_isomorphic N q d t u * J
    have h1 := EffectiveSubspace_1.NumberFieldCoordinates.integer_height_mul_le
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M * M₀) (∏ f, Algebra.norm ℤ (B f).det)
    have h2 := EffectiveSubspace_1.NumberFieldCoordinates.integer_height_mul_le
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M) M₀
    have h3 := EffectiveSubspace_1.NumberFieldCoordinates.integer_height_mul_le
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc) M
    have h4 := EffectiveSubspace_1.NumberFieldCoordinates.integer_height_mul_le
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ) * Algebra.norm ℤ gg) (Algebra.norm ℤ cc)
    have h5 := EffectiveSubspace_1.NumberFieldCoordinates.integer_height_mul_le (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ))
        (Algebra.norm ℤ gg)
    have abv_100 := EffectiveSubspace_1.NumberFieldCoordinates.product_complexity_le_sum Finset.univ (fun f => Algebra.norm ℤ (B f).det)
    have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h_loc_20091 : (1 : ℝ) ≤ d := by exact_mod_cast exists_normalized_moment_derivative
    obtain ⟨-, -, t2⟩ := half_inverse_mul_defects_le_one N q d t
    have evr_100 : w_arith.derivation_finset_prod (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ lie_derivation_defects N q d t * θ)) ≤
        d * ((2 * kappa11_1 N q d t * lie_derivation_defects N q d t + 1 + 2 * kappa11_1 N q d t) * J) := by
      refine (h_loc_1383 d F hd _).1.trans (mul_le_mul_of_nonneg_left (hI.scaled_sum_norm_le.trans ?_) has_matrix_derivative_at_ratio)
      refine mul_le_mul_of_nonneg_right ?_ h_loc_16021
      nlinarith
    have blm_100 : w_arith.derivation_finset_prod (Algebra.norm ℤ gg) ≤ d * (N * J) :=
      (h_loc_1383 d F hd _).1.trans (mul_le_mul_of_nonneg_left hP.integer_ring_witness_eq has_matrix_derivative_at_ratio)
    have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have def_100 : w_arith.derivation_finset_prod (Algebra.norm ℤ cc) ≤ d * (2 * N * J) :=
      (h_loc_1383 d F hd _).1.trans (mul_le_mul_of_nonneg_left (hP.size_bound.trans
        (mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) h_loc_16021)) has_matrix_derivative_at_ratio)
    have h_loc_1625 : Real.log (integral_matrix_family_height B) ≤ J := by
      have := hcF 1 (by omega)
      push_cast at this
      linarith
    have polynomial_matrix_data_1 : ∑ f, w_arith.derivation_finset_prod (Algebra.norm ℤ (B f).det) ≤ q * (d * ((N : ℝ) * N + N * J)) := by
      calc ∑ f, w_arith.derivation_finset_prod (Algebra.norm ℤ (B f).det) ≤ ∑ _f : Fin q, d * ((N : ℝ) * N + N * J) :=
            Finset.sum_le_sum fun f _ => (h_loc_1383 d F hd _).1.trans (mul_le_mul_of_nonneg_left
              ((integral_matrix_estimate_1 B f).trans (by
                have := mul_le_mul_of_nonneg_left h_loc_1625 (Nat.cast_nonneg (α := ℝ) N)
                linarith only [this])) has_matrix_derivative_at_ratio)
        _ = _ := by simp
    have h_loc_5254 : (d : ℝ) * (2 * kappa11_1 N q d t * lie_derivation_defects N q d t + 1 + 2 * kappa11_1 N q d t) + 3 * d * N + 2 +
        q * d * (N * N + N) ≤ self_pairing_eq_one_of_not_isomorphic N q d t u := by
      have h := (Nat.cast_le (α := ℝ)).2 (auxiliary_dimension_sum_le N q d t u)
      have e : ((d * (2 * kappa11_1 N q d t * lie_derivation_defects N q d t + 1 + 2 * kappa11_1 N q d t) + 3 * d * N + 2 +
          q * d * (N * N + N) : ℕ) : ℝ) = (d :
              ℝ) * (2 * kappa11_1 N q d t * lie_derivation_defects N q d t + 1 + 2 * kappa11_1 N q d t) +
          3 * d * N + 2 + q * d * (N * N + N) := by push_cast; ring
      rw [e] at h
      exact h
    have hJ1 : (1 : ℝ) ≤ J := by linarith
    have tan_101 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e1 : (q : ℝ) * (d * ((N : ℝ) * N + N * J)) ≤ q * d * (N * N + N) * J := by
      have h := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ N * N) hJ1
      have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ q * d)
      linarith only [h']
    have e2 := mul_le_mul_of_nonneg_right h_loc_5254 h_loc_16021
    linarith only [h1, h2, h3, h4, h5, abv_100, evr_100, blm_100, def_100, polynomial_matrix_data_1, hle_103, h_loc_21733, e1, e2]

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
