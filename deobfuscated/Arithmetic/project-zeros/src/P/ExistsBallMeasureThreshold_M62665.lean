module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.CubicSplittingHeightData_M71756
public import P.SquareCornerBoundsMap_M16091
public import P.RescaledIntervalsEqMin_M58647
public import P.UltrascaleSizeUpperBound_M17051

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

theorem exists_ball_measure_threshold (hH : galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (q q₁ q₁' q₂ q₃ : ℕ) [NeZero q] [NeZero q₁] [NeZero q₁'] [NeZero q₂] [NeZero q₃] (a b : σ → RootEnumerationCertificate)
      (m r : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em : ℝ),
    CubicSplittingHeightData ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em →
    ∀ Y : RationalBoxApproximation_1 w sc h η σ q q₁ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em,
    ∃ (h_arg_13010 : ∀ α, ResidueCellEstimate w sc q ((rescale_root_certificate (a α) (1 / 2)).concatenate_intervals h η))
      (h_arg_11793 : ∀ α, ResidueCellEstimate w sc q₂ ((root_certificate_sub_const (a α) (1 / 2)).concatenate_intervals h η)),
    (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (h_arg_13010 α)) ∧ (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (h_arg_11793 α)) ∧
    SquareCornerBounds (prime_power_residue_family_condition.square_corner_bounds_map_1 (1 / 2) (fun _ : σ => q₂) Y.y) (Inv_100.box (Inv_100.wei_100 fun α => (h_arg_13010 α).toInv_100) (Inv_100.wei_100 fun α => (h_arg_11793 α).toInv_100))
      ((e + prime_power_residue_family_condition.neg_mul_error_bound sc 9) * Real.sqrt (Fintype.card σ)) := by
  obtain ⟨h_arg_4160, hG⟩ := FiniteWeightSum.ultrascale_size_upper_bound hH
  refine ⟨max h_arg_4160 20, fun ce hce => ?_⟩
  obtain ⟨cG, combine_polynomial_atlases⟩ := hG ce (le_trans (le_max_left _ _) hce)
  refine ⟨max cG 3000, fun c hc => ?_⟩
  intro Θ B x w sc h η σ _ _ q q₁ q₁' q₂ q₃ _ _ _ _ _ a b m r k₀ D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em H Y
  have h_le_1902 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  have h_le_6064 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have hco_100 := combine_polynomial_atlases c (le_trans (le_max_left _ _) hc)
  have h_loc_7234 : (100 : ℝ) ≤ Θ := H.step.ge
  have h_le_5806 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_loc_7234
  have ten_101 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_5806 h_le_6064) H.step.pow_le
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have grading_compatibility_of_conjugation : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 adj_101.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact le_trans (pow_le_pow_right₀ h_le_5806 (by norm_num)) ten_101
  have h_le_2888 : 100 * Θ ≤ Θ ^ 2 := by nlinarith
  have key : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have h_loc_22471 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := by
    unfold prime_power_residue_family_condition.modular_divisibility_data_condition_1
    refine ⟨?_, le_trans H.step.log_growth_bound_1 key, ?_⟩
    · calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
        _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 2500
        _ ≤ Θ ^ 3000 := pow_le_pow_right₀ h_le_5806 (by norm_num)
        _ ≤ sc.T := ten_101
    · rw [H.exists_normal_closure_valuations.eval_fderiv_eq_sum, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg adj_101.le, Real.rpow_natCast]
      exact inv_anti₀ (pow_pos adj_101 _) (pow_le_pow_right₀ pol_110 h_le_1902)
  have h_loc_23734 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := H.step.names.trans key
  have h_loc_22993 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
  have h_loc_14045 : (q₃ : ℝ) ≤ q₁' := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_1243) H.mul_tenth_pow_le
  have h_loc_11571 : (q₁' : ℝ) ≤ q₂ := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_1243) H.scaled_modulus_le
  have h_loc_19725 : (q₂ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_ne_zero_1243) H.second_modulus_mul_time_pow_le
  have h_loc_21223 : (q₃ : ℝ) ≤ q₂ := h_loc_14045.trans h_loc_11571
  have h_loc_22371 : (q₃ : ℝ) ≤ q := h_loc_21223.trans h_loc_19725
  have tan_101 : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_ne_zero_463 : (0 : ℝ) < q₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₂))
  have h_loc_6499 : (q₂ : ℝ) * sc.T ^ 4 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) h_ne_zero_463.le) H.second_modulus_mul_time_pow_le
  have hlq : Real.log q ≤ Θ := H.measure_eq_1
  have h_loc_6827 : Real.log q₂ ≤ Θ := (Real.log_le_log h_ne_zero_463 h_loc_19725).trans H.measure_eq_1
  have h_loc_3903 : Real.log sc.T ≤ Θ := by
    have h1 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ pol_110) H.exists_normal_closure_valuations.scale_pow_le_2
    calc Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log adj_101 (le_mul_of_one_le_left adj_101.le h1)
      _ ≤ Θ := H.step.hT
  have h_loc_5194 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  obtain ⟨N, hN1, h_le_1119, h_le_5243⟩ : ∃ N : ℕ, sc.T ≤ N ∧ (0 : ℝ) < N ∧ Real.log N ≤ 1 + Θ := by
    refine ⟨⌈sc.T⌉₊, Nat.le_ceil _, lt_of_lt_of_le adj_101 (Nat.le_ceil _), ?_⟩
    have hN2 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by have := Nat.ceil_lt_add_one adj_101.le; linarith
    calc Real.log ⌈sc.T⌉₊ ≤ Real.log (2 * sc.T) := Real.log_le_log (lt_of_lt_of_le adj_101 (Nat.le_ceil _)) hN2
      _ = Real.log 2 + Real.log sc.T := Real.log_mul (by norm_num) adj_101.ne'
      _ ≤ 1 + Θ := by linarith
  have h_le_7275 : 0 < N := Nat.cast_pos.mp h_le_1119
  obtain ⟨Q, h_ne_zero_368, hQ, h_arg_13764⟩ : ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ 11 * Θ + 10 := by
    refine ⟨q * N ^ 10, Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne q)) (pow_pos h_le_7275 _), ?_, ?_⟩
    · push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ adj_101.le hN1 10) tan_101.le
    · push_cast
      rw [Real.log_mul tan_101.ne' (pow_ne_zero _ h_le_1119.ne'), Real.log_pow]
      push_cast
      linarith
  haveI : NeZero Q := ⟨h_ne_zero_368.ne'⟩
  have h_lt_421 : (0 : ℝ) < Q := Nat.cast_pos.mpr h_ne_zero_368
  obtain ⟨Q₂, h_loc_5132, hQ₂, h_arg_8387⟩ : ∃ Q₂ : ℕ, 0 < Q₂ ∧ (Q : ℝ) * sc.T ^ 10 ≤ Q₂ ∧
      Real.log Q₂ ≤ 21 * Θ + 20 := by
    refine ⟨Q * N ^ 10, Nat.mul_pos h_ne_zero_368 (pow_pos h_le_7275 _), ?_, ?_⟩
    · push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ adj_101.le hN1 10) h_lt_421.le
    · push_cast
      rw [Real.log_mul h_lt_421.ne' (pow_ne_zero _ h_le_1119.ne'), Real.log_pow]
      push_cast
      linarith
  haveI : NeZero Q₂ := ⟨h_loc_5132.ne'⟩
  have h_le_4437 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_le_7035 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_loc_12305 : (q₃ : ℝ) ≤ Q := h_loc_22371.trans (le_trans (le_mul_of_one_le_right tan_101.le h_ne_zero_1243) hQ)
  have h_loc_4091 : (q₃ : ℝ) ≤ Q₂ := h_loc_12305.trans (le_trans (le_mul_of_one_le_right h_lt_421.le h_ne_zero_1243) hQ₂)
  have selected_weight_index : ∀ P : RootEnumerationCertificate, P.AffineRelationSystem m 0 (integer_scale η) → ∀ f : ℕ → ℝ → ℝ≥0, P.concatenate_intervals h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₃ : ℝ) ≤ Q' → Real.log Q' ≤ Θ → ∃ ζ : ResidueCellEstimate w sc Q' f, prime_power_residue_family_condition.ResidueMomentBounds ζ := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (hco_100 Θ B x w sc h η (Fintype.card σ) m q₃ H.exists_normal_closure_valuations H.step H.nat_abs_le_level_bound H.scale_product_le_third_modulus P hP).1 Q' h1 h2
  have h_loc_6288 : ∀ P : RootEnumerationCertificate, P.AffineRelationSystem m 0 (integer_scale η) → ∀ f : ℕ → ℝ → ℝ≥0, P.concatenate_intervals h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₃ : ℝ) ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.InvariantPairApproximation sc Q' f) := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (hco_100 Θ B x w sc h η (Fintype.card σ) m q₃ H.exists_normal_closure_valuations H.step H.nat_abs_le_level_bound H.scale_product_le_third_modulus P hP).2 Q' h1
      (h2.trans h_loc_22993)
  have ha := H.box_parametrization_affine_relations
  obtain ⟨ζ, hζ, h_loc_19040⟩ := Y.mab_100
  suffices hlo_102 : ∀ (am ar : σ → ℕ → ℝ → ℝ≥0),
      am = (fun α j μ => min ((a α).concatenate_intervals h η j μ) (1 / 2)) →
      ar = (fun α j μ => (a α).concatenate_intervals h η j μ - 1 / 2) →
      ∃ (h_arg_13010 : ∀ α, ResidueCellEstimate w sc q (am α)) (h_arg_11793 : ∀ α, ResidueCellEstimate w sc q₂ (ar α)),
        (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (h_arg_13010 α)) ∧ (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (h_arg_11793 α)) ∧
        SquareCornerBounds (prime_power_residue_family_condition.square_corner_bounds_map_1 (1 / 2) (fun _ : σ => q₂) Y.y)
          (Inv_100.box (Inv_100.wei_100 fun α => (h_arg_13010 α).toInv_100) (Inv_100.wei_100 fun α => (h_arg_11793 α).toInv_100))
          ((e + prime_power_residue_family_condition.neg_mul_error_bound sc 9) * Real.sqrt (Fintype.card σ)) by
    exact hlo_102 (fun α => (rescale_root_certificate (a α) (1 / 2)).concatenate_intervals h η) (fun α => (root_certificate_sub_const (a α) (1 / 2)).concatenate_intervals h η)
      (funext fun α => NonnegativeEstimates.rescaled_intervals_eq_min _ _ _ _) (funext fun α => NonnegativeEstimates.concatenate_intervals_scale _ _ _ _)
  intro am ar ham ball_subset_of_local_bounds
  subst ham ball_subset_of_local_bounds
  choose h_arg_13010 h_loc_3135 using fun α => selected_weight_index _ (NonnegativeEstimates.rescale_affine_relations (ha α) (1 / 2)) _
    (NonnegativeEstimates.rescaled_intervals_eq_min (a α) (1 / 2) h η) q h_loc_22371 hlq
  choose h_arg_11793 h_loc_11328 using fun α => selected_weight_index _ (NonnegativeEstimates.affine_relation_system_scale (ha α) (1 / 2)) _
    (NonnegativeEstimates.concatenate_intervals_scale (a α) (1 / 2) h η) q₂ h_loc_21223 h_loc_6827
  choose h_arg_8863 h_arg_10171 using fun α => selected_weight_index _ (NonnegativeEstimates.affine_relation_system_scale (ha α) (1 / 2)) _
    (NonnegativeEstimates.concatenate_intervals_scale (a α) (1 / 2) h η) q h_loc_22371 hlq
  choose h_arg_10522 h_arg_5955 using fun α => selected_weight_index _ (NonnegativeEstimates.affine_relations_scale_1 (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
    (NonnegativeEstimates.concatenate_intervals_smul (1 / 2) (a α) h η) q h_loc_22371 hlq
  choose h_arg_3883 h_arg_11413 using fun α => selected_weight_index _ (NonnegativeEstimates.affine_relations_average (ha α) (NonnegativeEstimates.rescale_affine_relations (ha α) (1 / 2))) _
    (NonnegativeEstimates.concatenate_half_add_min (a α) (1 / 2) h η) q h_loc_22371 hlq
  choose h_arg_11529 h_arg_12076 using fun α => selected_weight_index _ (NonnegativeEstimates.affine_relations_average (ha α) (NonnegativeEstimates.affine_relation_system_scale (ha α) (1 / 2))) _
    (NonnegativeEstimates.concatenate_half_add_sub (a α) (1 / 2) h η) q h_loc_22371 hlq
  have h_le_2373 := fun α => And.intro (h_loc_6288 _ (ha α) _ rfl Q h_loc_12305 h_le_4437)
    (And.intro (h_loc_6288 _ (NonnegativeEstimates.rescale_affine_relations (ha α) (1 / 2)) _ (NonnegativeEstimates.rescaled_intervals_eq_min (a α) (1 / 2) h η) Q h_loc_12305 h_le_4437)
      (h_loc_6288 _ (NonnegativeEstimates.affine_relation_system_scale (ha α) (1 / 2)) _ (NonnegativeEstimates.concatenate_intervals_scale (a α) (1 / 2) h η) Q h_loc_12305 h_le_4437))
  have h_loc_5423 := fun α => And.intro
    (h_loc_6288 _ (NonnegativeEstimates.affine_relations_scale_1 (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
      (NonnegativeEstimates.concatenate_intervals_smul (1 / 2) (a α) h η) Q h_loc_12305 h_le_4437)
    (And.intro (h_loc_6288 _ (NonnegativeEstimates.affine_relations_average (ha α) (NonnegativeEstimates.rescale_affine_relations (ha α) (1 / 2))) _
        (NonnegativeEstimates.concatenate_half_add_min (a α) (1 / 2) h η) Q h_loc_12305 h_le_4437)
      (h_loc_6288 _ (NonnegativeEstimates.affine_relations_average (ha α) (NonnegativeEstimates.affine_relation_system_scale (ha α) (1 / 2))) _
        (NonnegativeEstimates.concatenate_half_add_sub (a α) (1 / 2) h η) Q h_loc_12305 h_le_4437))
  have h_loc_10239 := fun α => h_loc_6288 _ (NonnegativeEstimates.rescale_affine_relations (ha α) (1 / 2)) _
    (NonnegativeEstimates.rescaled_intervals_eq_min (a α) (1 / 2) h η) Q₂ h_loc_4091 h_le_7035
  have h_le_4015 : (sc.T)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) sc.hundred_le_thirtieth_power
    norm_num at h1 ⊢
    linarith
  have hsplit := prime_power_residue_family_condition.ultrascale_profile_estimate_1 (w := w) (sc := sc) (q := fun _ : σ => q) (q' := fun _ : σ => q₂)
    (Q := fun _ : σ => Q) (a := fun α => (a α).concatenate_intervals h η) (θ := 1 / 2) h_le_4015 (by norm_num) h_loc_22471 h_loc_23734
    ζ h_arg_13010 h_arg_11793 h_arg_8863 hζ h_loc_3135 h_loc_11328 h_arg_10171 h_arg_10522 h_arg_3883 h_arg_11529 h_arg_5955 h_arg_11413 h_arg_12076 (fun _ => h_loc_6499) (fun _ => hQ) (fun _ => h_le_4437)
    h_le_2373 h_loc_5423 (fun _ : σ => Q₂) (fun _ => hQ₂) (fun _ => h_le_7035) h_loc_10239
  have h_loc_15793 := prime_power_residue_family_condition.SquareCornerBounds.square_corner_bounds_map_1 (q' := fun _ : σ => q₂) (1 / 2) h_loc_19040
  have hlo_101 : prime_power_residue_family_condition.rational_ultrascale_residue_scale sc ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by
    unfold prime_power_residue_family_condition.rational_ultrascale_residue_scale prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hs : 0 ≤ Real.sqrt (Fintype.card σ) := Real.sqrt_nonneg _
  refine ⟨h_arg_13010, h_arg_11793, h_loc_3135, h_loc_11328, fun X hX => ?_⟩
  refine (dist_triangle _ ((prime_power_residue_family_condition.square_corner_bounds_map_1 (1 / 2) (fun _ : σ => q₂) (Inv_100.wei_100 fun α => (ζ α).toInv_100)).Y X) _).trans
    ((add_le_add (h_loc_15793 X hX) (hsplit X hX)).trans ?_)
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hlo_101 hs)

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2
