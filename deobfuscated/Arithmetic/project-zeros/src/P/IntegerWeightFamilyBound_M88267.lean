module
public import P.ExistsUniformBallExponent_M02168
public import P.ComparisonOfZeroCornerBounds_M72005
public import P.RareErrorFrameBound_M28188
public import P.SiegelUniformizationFstOfProd_M67785
public import P.EventuallyExpNegLeRpow_M76403

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem integer_weight_family_bound : ∃ C₁ c₁ : ℕ, ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {ε Θ : ℝ} {κ m k N MonotoneOrbitBounds q' : ℕ} [NeZero N] [NeZero MonotoneOrbitBounds] [NeZero q']
      {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} {h_arg_8394 : Finset (NormalizedWeightCoordinates κ k → ℤ)} {ϖ : ℝ≥0} {R i₀ kl linear_approximation_filter : ℕ} {δ : ℝ},
    FiniteMeasureScaleBounds c sc g → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (domain_weight_vector 𝓔 N) →
    (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    Θ ^ (1000 * C) ≤ sc.T → 1 ≤ k → k < m → Function.Injective (domain_weight_vector h_arg_8394 MonotoneOrbitBounds) → h_arg_8394.Nonempty →
    (∀ x α, |(domain_weight_vector h_arg_8394 MonotoneOrbitBounds x α : ℝ)| ≤ MonotoneOrbitBounds * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C) →
    (MonotoneOrbitBounds : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 ≤ N → (q' : ℝ) * sc.T ^ c ≤ MonotoneOrbitBounds →
    FiniteIndexData.dist_le_of_observable_family_close (lattice_span_locus_mono (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (prime_power_residue_family_condition.neg_mul_error_bound sc 7) →
    FiniteIndexData.SquareCornerBounds (SurjectiveParabolicLieEndomorphism (w := w) h_arg_8394 MonotoneOrbitBounds ϖ R) (FiniteIndexData.square_corner_bounds_map (5 * k : ℝ≥0) id (lattice_span_locus_mono h_arg_8394 MonotoneOrbitBounds ϖ R)) (prime_power_residue_family_condition.neg_mul_error_bound sc 6) → 0 ≤ δ →
    ∀ ζ : ∀ β : NormalizedWeightCoordinates κ k, ResidueCellEstimate w sc q' (normalized_ball_weight g i₀ kl linear_approximation_filter β), (∀ β, prime_power_residue_family_condition.ResidueMomentBounds (ζ β)) →
    Le (twist_equivariant_map (𝓔 := h_arg_8394) (N₁ := q')) (lattice_span_locus_mono (w := w) h_arg_8394 MonotoneOrbitBounds ϖ R)
      (Inv_100.smul (5 * k : ℝ≥0) (Inv_100.wei_100 fun β => (ζ β).toInv_100)) δ →
    Le (marked_fiber_weight (k := k) 𝓔 N (N₁ := q')) (lattice_span_locus_mono (w := w) 𝓔 N ϖ R)
      (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 ((m - k : ℕ) : ℝ≥0)) (Inv_100.smul ((4 * m + k : ℕ) : ℝ≥0) (Inv_100.wei_100 fun β => (ζ β).toInv_100)))
      (C₁ * (δ + (m + 1) * prime_power_residue_family_condition.neg_mul_error_bound sc 7)) := by
  obtain ⟨Co, bounded_field_representation_one⟩ := SignedPairingIdentities.exists_uniform_ball_exponent
  refine ⟨3 * Co + 108, 12, ?_⟩
  intro C c hC hc w sc g ε Θ κ m k N MonotoneOrbitBounds q' _ _ _ 𝓔 h_arg_8394 ϖ R i₀ kl linear_approximation_filter δ h_loc_2635 h_loc_22471 hε hκ h_loc_10017 h_loc_6687 hΘ h_loc_16224 h_loc_18456 hϖ
    h_loc_5338 h_le_864 hinj noe_100 h_le_5243 h_loc_23623 theta_pow_le_scale_1 val_151 global_bound_of_local_estimates_1 h_arg_6130 eva_108 h_arg_9471 h_loc_15795 hq' orbit_height h_loc_19040 hδ ζ hζ hle
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_6399 : (62500 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (62500 : ℝ) ≤ 10 ^ 5) (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) h_loc_22471.1)
  have integral_finset : 1 ≤ C := by omega
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have hm1 : 1 ≤ m := by omega
  have h_le_2578 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast global_bound_of_local_estimates_1.le
  have h_loc_9783 : (k : ℝ) ≤ Θ := hkm'.trans h_loc_10017
  have h_le_1469 : (1 : ℝ) ≤ κ := by
    have : 0 < κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
    exact_mod_cast this
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have h_loc_16874 : (1 : ℝ) ≤ MonotoneOrbitBounds := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne MonotoneOrbitBounds)
  have h_loc_1521 : (1 : ℝ) ≤ C := by exact_mod_cast integral_finset
  have h_le_2271 : Θ ^ 1000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_5806 (by omega)) theta_pow_le_scale_1
  have h_le_1600 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := SignedMeasurePairings.le_thousandth_root_of_pow_le (by linarith) h_le_2271
  have h_loc_15499 : Θ ^ C ≤ sc.T ^ (1 / 1000 : ℝ) :=
    SignedMeasurePairings.le_thousandth_root_of_pow_le (by positivity) (by rw [← pow_mul, mul_comm]; exact theta_pow_le_scale_1)
  have h_le_2145 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_5806 (by norm_num)) h_le_2271
  have h_le_2966 : Θ ^ 3 ≤ Θ ^ C := pow_le_pow_right₀ h_le_5806 (by omega)
  have h_le_5333 : Θ ^ 11 ≤ Θ ^ C := pow_le_pow_right₀ h_le_5806 (by omega)
  have h_loc_3903 : Real.log sc.T ≤ Θ := by
    have hme_102 : sc.T ≤ sc.T ^ c := le_self_pow₀ pol_110 (by omega)
    exact (Real.log_le_log adj_101 (hme_102.trans h_loc_23623)).trans h_le_5243
  have h_le_1001 : 0 < prime_power_residue_family_condition.neg_mul_error_bound sc 6 := Real.rpow_pos_of_pos adj_101 _
  have h_le_1058 : prime_power_residue_family_condition.neg_mul_error_bound sc 6 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num)
  have hlo : Real.log (prime_power_residue_family_condition.neg_mul_error_bound sc 6)⁻¹ ≤ Θ := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [Real.log_inv, Real.log_rpow adj_101]
    have : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
    linarith
  have h_le_6837 : prime_power_residue_family_condition.neg_mul_error_bound sc 6 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_le_7831 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 := (Real.rpow_pos_of_pos adj_101 _).le
  have h_mem_2083 : sc.T ^ c ≤ g.β := h_loc_2635.2.2.2.1
  have h_ne_zero_1094 : 0 < (ϖ : ℝ) := by rw [hϖ]; have := g.beta_condition; positivity
  have h_le_632 : 2 / 5 * sc.T ≤ (ϖ : ℝ) := by
    rw [hϖ]
    have he : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.inv_sq_pos; positivity)
    have hme_102 : sc.T ≤ sc.T ^ c := le_self_pow₀ pol_110 (by omega)
    have h_ne_zero_1056 := g.beta_condition
    have : sc.T ≤ g.β * Real.exp (i₀ * g.η) := hme_102.trans (h_mem_2083.trans (le_mul_of_one_le_right h_ne_zero_1056.le he))
    linarith
  have h_le_3351 : Θ ^ C ≤ (R : ℝ) / ϖ := by rw [le_div_iff₀ h_ne_zero_1094, mul_comm]; exact h_loc_5338
  have h_loc_18083 : 100 / (ϖ : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by
    have h1 : 100 / (ϖ : ℝ) ≤ 250 / sc.T := by rw [div_le_div_iff₀ h_ne_zero_1094 adj_101]; linarith
    exact h1.trans (SignedMeasurePairings.inv_scale_le_neg_mul_error sc h_loc_6399)
  have h_loc_25002 : (MonotoneOrbitBounds : ℝ) ≤ N := by
    have hP1 : 1 ≤ (C : ℝ) ^ k := one_le_pow₀ h_loc_1521
    have hP2 : 1 ≤ ((κ : ℝ) * k) ^ C :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le h_le_1469 (by exact_mod_cast val_151))
    have h_loc_4302 : 1 ≤ sc.T ^ 4 := one_le_pow₀ pol_110
    calc (MonotoneOrbitBounds : ℝ) ≤ MonotoneOrbitBounds * (C : ℝ) ^ k := le_mul_of_one_le_right (by positivity) hP1
      _ ≤ MonotoneOrbitBounds * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C := le_mul_of_one_le_right (by positivity) hP2
      _ ≤ MonotoneOrbitBounds * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 := le_mul_of_one_le_right (by positivity) h_loc_4302
      _ ≤ N := h_loc_15795
  have h_le_6256 : Real.log MonotoneOrbitBounds ≤ Θ := (Real.log_le_log (by linarith) h_loc_25002).trans h_le_5243
  obtain ⟨h_arg_5642, h_arg_4889⟩ := SignedMeasurePairings.one_le_scale_product (A := (N : ℝ)) (κ := (κ : ℝ)) (j := m) (C := C) hΘ hN1 h_le_5243
    integral_finset h_loc_16224 h_le_1469 h_loc_6687 hm1 h_loc_10017
  obtain ⟨h_arg_4986, h_arg_6928⟩ := SignedMeasurePairings.one_le_scale_product (A := (MonotoneOrbitBounds : ℝ)) (κ := (κ : ℝ)) (j := k) (C := C) hΘ h_loc_16874 h_le_6256
    integral_finset h_loc_16224 h_le_1469 h_loc_6687 val_151 h_loc_9783
  have h_le_2888 : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hΘ (by linarith)
  have h_loc_22041 : Θ * (Θ + 1) = Θ ^ 2 + Θ := by ring
  have h_le_3811 : (κ : ℝ) * (m + 1) ≤ 2 * Θ ^ 2 := by
    have := mul_le_mul h_loc_6687 (by linarith : (m : ℝ) + 1 ≤ Θ + 1) (by positivity) (by linarith)
    linarith
  have h_loc_22636 : (κ : ℝ) * (k + 1) ≤ 2 * Θ ^ 2 := by
    have := mul_le_mul h_loc_6687 (by linarith : (k : ℝ) + 1 ≤ Θ + 1) (by positivity) (by linarith)
    linarith
  have h_loc_8932 : ∀ v : marked_geometric_fiber, ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) ≤ 4 := fun v => by cases v <;> norm_num [bounded_weighted_family_estimate]
  have h_le_6185 : Real.log (prime_power_residue_family_condition.neg_mul_error_bound sc 6)⁻¹ ≤ Θ ^ 2 := hlo.trans (by linarith)
  have h_le_1177 : ∀ v, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N))) (R / ϖ) (prime_power_residue_family_condition.neg_mul_error_bound sc 6) := by
    intro v X hX
    obtain ⟨u, hu, hd⟩ := SignedMeasurePairings.domain_weight_vector_estimate (w := w) hinj h_arg_5642 noe_100 hΘ hm1 h_loc_10017 h_le_3811 h_arg_4889
      (δ := prime_power_residue_family_condition.neg_mul_error_bound sc 6 / 4) (by positivity) (by linarith)
      (SignedMeasurePairings.log_inv_ratio_le_sq h_le_1001 (by norm_num) hlo (by linarith) hΘ) v X hX
    refine ⟨bounded_weighted_family_estimate v • u, (hu.smul (bounded_weighted_family_estimate v)).mono ?_, ?_⟩
    · calc ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * Θ ^ 10 ≤ 4 * Θ ^ 10 := mul_le_mul_of_nonneg_right (h_loc_8932 v) (by positivity)
        _ ≤ Θ * Θ ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = Θ ^ 11 := by ring
        _ ≤ Θ ^ C := h_le_5333
        _ ≤ R / ϖ := h_le_3351
    · change dist (bounded_weighted_family_estimate v • u) (bounded_weighted_family_estimate v • (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N)).Y X) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6
      rw [MetricCone.dist_smul_smul]
      calc ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * dist u ((invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N)).Y X) ≤ 4 * (prime_power_residue_family_condition.neg_mul_error_bound sc 6 / 4) :=
            mul_le_mul (h_loc_8932 v) hd dist_nonneg (by norm_num)
        _ = prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by ring
  have h_loc_23071 : ∀ v, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (invariant_family_of_fiber (w := w) k v (domain_weight_vector h_arg_8394 MonotoneOrbitBounds))) (R / ϖ) (prime_power_residue_family_condition.neg_mul_error_bound sc 6) := by
    intro v X hX
    obtain ⟨u, hu, hd⟩ := SignedMeasurePairings.domain_weight_vector_estimate (w := w) h_arg_6130 h_arg_4986 h_arg_9471 hΘ val_151 h_loc_9783 h_loc_22636 h_arg_6928
      (δ := prime_power_residue_family_condition.neg_mul_error_bound sc 6 / 4) (by positivity) (by linarith)
      (SignedMeasurePairings.log_inv_ratio_le_sq h_le_1001 (by norm_num) hlo (by linarith) hΘ) v X hX
    refine ⟨bounded_weighted_family_estimate v • u, (hu.smul (bounded_weighted_family_estimate v)).mono ?_, ?_⟩
    · calc ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * Θ ^ 10 ≤ 4 * Θ ^ 10 := mul_le_mul_of_nonneg_right (h_loc_8932 v) (by positivity)
        _ ≤ Θ * Θ ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = Θ ^ 11 := by ring
        _ ≤ Θ ^ C := h_le_5333
        _ ≤ R / ϖ := h_le_3351
    · change dist (bounded_weighted_family_estimate v • u) (bounded_weighted_family_estimate v • (invariant_family_of_fiber (w := w) k v (domain_weight_vector h_arg_8394 MonotoneOrbitBounds)).Y X) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6
      rw [MetricCone.dist_smul_smul]
      calc ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * dist u ((invariant_family_of_fiber (w := w) k v (domain_weight_vector h_arg_8394 MonotoneOrbitBounds)).Y X) ≤ 4 * (prime_power_residue_family_condition.neg_mul_error_bound sc 6 / 4) :=
            mul_le_mul (h_loc_8932 v) hd dist_nonneg (by norm_num)
        _ = prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by ring
  have hρ : ∀ v : marked_geometric_fiber, ((marked_fiber_weight_2 m k v : ℝ≥0) : ℝ) ≤ Θ := by
    intro v
    cases v with
    | none => simp only [marked_fiber_weight_2, NNReal.coe_zero]; linarith
    | some a =>
      simp only [marked_fiber_weight_2, NNReal.coe_natCast]
      exact (Nat.cast_le.mpr (Nat.sub_le m k)).trans h_loc_10017
  have h_le_1655 : 0 < prime_power_residue_family_condition.neg_mul_error_bound sc 6 / (8 * Θ) := by positivity
  have h_le_3342 : prime_power_residue_family_condition.neg_mul_error_bound sc 6 / (8 * Θ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have h_le_6824 : Real.log (prime_power_residue_family_condition.neg_mul_error_bound sc 6 / (8 * Θ))⁻¹ ≤ Θ ^ 2 :=
    SignedMeasurePairings.log_inv_ratio_le_sq h_le_1001 (by linarith) hlo (by linarith) hΘ
  have h_le_3810 : ∀ v, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (FiniteIndexData.square_corner_bounds_map (marked_fiber_weight_2 m k v) id (invariant_family_of_fiber (w := w) k v (domain_weight_vector h_arg_8394 MonotoneOrbitBounds))))
      (R / ϖ) (prime_power_residue_family_condition.neg_mul_error_bound sc 6) := by
    intro v X hX
    obtain ⟨u₁, hu₁, hd₁⟩ := SignedMeasurePairings.domain_weight_vector_estimate (w := w) h_arg_6130 h_arg_4986 h_arg_9471 hΘ val_151 h_loc_9783 h_loc_22636 h_arg_6928 h_le_1655 h_le_3342 h_le_6824 v X hX
    obtain ⟨finite_index_system_data, hu₂, hd₂⟩ := SignedMeasurePairings.rare_error_frame_bound (w := w) h_arg_6130 h_arg_4986 h_arg_9471 hΘ h_loc_22636 h_arg_6928 h_le_1655 h_le_3342 h_le_6824 X hX
    refine ⟨bounded_weighted_family_estimate v • (u₁ ⊞₂ marked_fiber_weight_2 m k v • finite_index_system_data), ((hu₁.box (hu₂.smul (marked_fiber_weight_2 m k v))).smul (bounded_weighted_family_estimate v)).mono ?_, ?_⟩
    · have hr0 : ((marked_fiber_weight_2 m k v : ℝ≥0) : ℝ) * Θ ^ 8 ≤ Θ * Θ ^ 8 :=
        mul_le_mul_of_nonneg_right (hρ v) (by positivity)
      have field_condition_of_matrix_valuation : Θ * Θ ^ 8 ≤ Θ ^ 10 := by
        have : Θ ^ 10 = Θ ^ 2 * Θ ^ 8 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * (Θ ^ 10 + ((marked_fiber_weight_2 m k v : ℝ≥0) : ℝ) * Θ ^ 8) ≤ 4 * (Θ ^ 10 + Θ ^ 10) :=
            mul_le_mul (h_loc_8932 v) (by linarith) (by positivity) (by norm_num)
        _ ≤ Θ * Θ ^ 10 := by
            have hlo_156 : (0 : ℝ) ≤ Θ ^ 10 := by positivity
            have := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ Θ by linarith) hlo_156
            linarith
        _ = Θ ^ 11 := by ring
        _ ≤ Θ ^ C := h_le_5333
        _ ≤ R / ϖ := h_le_3351
    · have h_loc_24436 : dist finite_index_system_data (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => id (X o)) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6 / (8 * Θ) := hd₂
      change dist (bounded_weighted_family_estimate v • (u₁ ⊞₂ marked_fiber_weight_2 m k v • finite_index_system_data))
        (bounded_weighted_family_estimate v • ((invariant_family_of_fiber (w := w) k v (domain_weight_vector h_arg_8394 MonotoneOrbitBounds)).Y X ⊞₂ marked_fiber_weight_2 m k v • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => id (X o)))
        ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6
      rw [MetricCone.dist_smul_smul]
      have hb := MetricCone.dist_translate_scaled_sum u₁ (marked_fiber_weight_2 m k v • finite_index_system_data) ((invariant_family_of_fiber (w := w) k v (domain_weight_vector h_arg_8394 MonotoneOrbitBounds)).Y X)
        (marked_fiber_weight_2 m k v • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => id (X o))
      rw [MetricCone.dist_smul_smul] at hb
      have h_loc_11599 : ((marked_fiber_weight_2 m k v : ℝ≥0) : ℝ) * dist finite_index_system_data (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => id (X o)) ≤
          Θ * (prime_power_residue_family_condition.neg_mul_error_bound sc 6 / (8 * Θ)) := mul_le_mul (hρ v) h_loc_24436 dist_nonneg (by linarith)
      have hsum : dist (u₁ ⊞₂ marked_fiber_weight_2 m k v • finite_index_system_data)
          ((invariant_family_of_fiber (w := w) k v (domain_weight_vector h_arg_8394 MonotoneOrbitBounds)).Y X ⊞₂ marked_fiber_weight_2 m k v • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => id (X o)) ≤
          prime_power_residue_family_condition.neg_mul_error_bound sc 6 / (8 * Θ) + Θ * (prime_power_residue_family_condition.neg_mul_error_bound sc 6 / (8 * Θ)) := by linarith
      have e1 : prime_power_residue_family_condition.neg_mul_error_bound sc 6 / (8 * Θ) + Θ * (prime_power_residue_family_condition.neg_mul_error_bound sc 6 / (8 * Θ)) = prime_power_residue_family_condition.neg_mul_error_bound sc 6 * ((1 + Θ) / (8 * Θ)) := by
        field_simp
      have e2 : (1 + Θ) / (8 * Θ) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      calc ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) * dist (u₁ ⊞₂ marked_fiber_weight_2 m k v • finite_index_system_data)
            ((invariant_family_of_fiber (w := w) k v (domain_weight_vector h_arg_8394 MonotoneOrbitBounds)).Y X ⊞₂ marked_fiber_weight_2 m k v • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => id (X o))
          ≤ 4 * (prime_power_residue_family_condition.neg_mul_error_bound sc 6 * (1 / 4)) := by
            rw [e1] at hsum
            exact mul_le_mul (h_loc_8932 v) (hsum.trans (mul_le_mul_of_nonneg_left e2 h_le_1001.le)) dist_nonneg (by norm_num)
        _ = prime_power_residue_family_condition.neg_mul_error_bound sc 6 := by ring
  have h_loc_2475 : FiniteIndexData.wit_102 (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := EquivariantDomainMap h_arg_8394 MonotoneOrbitBounds) 1) ((⌈(ϖ : ℝ) * Θ ^ 8⌉₊ : ℕ) / ϖ) (prime_power_residue_family_condition.neg_mul_error_bound sc 6) := by
    intro X hX
    obtain ⟨u, hu, hd⟩ := SignedMeasurePairings.rare_error_frame_bound (w := w) h_arg_6130 h_arg_4986 h_arg_9471 hΘ h_loc_22636 h_arg_6928 h_le_1001 h_le_1058 h_le_6185 X hX
    refine ⟨(1 : ℝ≥0) • u, (hu.smul 1).mono ?_, ?_⟩
    · rw [NNReal.coe_one, one_mul, le_div_iff₀ h_ne_zero_1094, mul_comm]
      exact Nat.le_ceil _
    · change dist ((1 : ℝ≥0) • u) ((1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 6
      rw [MetricCone.dist_smul_smul, NNReal.coe_one, one_mul]
      exact hd
  have h_ne_zero_180 : Real.log N ≤ sc.T ^ (1 / 1000 : ℝ) := h_le_5243.trans h_le_1600
  have h_le_4833 : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
      have e : Θ ^ 3 = Θ * Θ ^ 2 := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact h_le_3811.trans (this.trans (h_le_2966.trans h_loc_15499))
  have h_loc_11946 : ∀ v, Le (transform_equivariant_map 𝓔 N h_arg_8394 MonotoneOrbitBounds) (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N))
      (FiniteIndexData.square_corner_bounds_map (marked_fiber_weight_2 m k v) id (invariant_family_of_fiber (w := w) k v (domain_weight_vector h_arg_8394 MonotoneOrbitBounds))) (prime_power_residue_family_condition.neg_mul_error_bound sc 7) := fun v =>
    SignedPairingIdentities.modular_injection_bound (B := (MonotoneOrbitBounds : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C) h_loc_22471 global_bound_of_local_estimates_1 hinj h_arg_6130 h_arg_9471 h_loc_15795 h_ne_zero_180 h_le_4833 v
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ((κ * (k + 1) * q' : ℕ) : ℝ) / MonotoneOrbitBounds := ⟨_, rfl⟩
  have h_ne_zero_844 : (0 : ℝ) < MonotoneOrbitBounds := by linarith
  have h_le_4907 : 0 ≤ τ := by rw [hτ]; positivity
  have h_le_6668 : ((κ * (k + 1) * q' : ℕ) : ℝ) ≤ τ * MonotoneOrbitBounds := by rw [hτ, div_mul_cancel₀ _ h_ne_zero_844.ne']
  have h_le_2959 : τ ≤ (sc.T ^ 9)⁻¹ := by
    rw [hτ, div_le_iff₀ h_ne_zero_844, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    push_cast
    have tan_101 : (0 : ℝ) ≤ q' := by positivity
    have h_loc_20940 : (κ : ℝ) * (k + 1) ≤ sc.T ^ 2 := by
      have : 2 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) adj_101.le
      linarith
    have h_loc_22882 : sc.T ^ 2 * sc.T ^ 9 ≤ sc.T ^ c := by
      rw [← pow_add]; exact pow_le_pow_right₀ pol_110 (by omega)
    calc (κ : ℝ) * (k + 1) * q' * sc.T ^ 9 = q' * ((κ : ℝ) * (k + 1) * sc.T ^ 9) := by ring
      _ ≤ q' * (sc.T ^ 2 * sc.T ^ 9) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h_loc_20940 (by positivity)) tan_101
      _ ≤ q' * sc.T ^ c := mul_le_mul_of_nonneg_left h_loc_22882 tan_101
      _ ≤ MonotoneOrbitBounds := hq'
  have hτ1 : τ ≤ 1 := h_le_2959.trans (inv_le_one_of_one_le₀ (one_le_pow₀ pol_110))
  have h_loc_17148 : 0 < ϖ := NNReal.coe_pos.mp h_ne_zero_1094
  have key := bounded_field_representation_one (w := w) (sc := sc) (g := g) (κ := κ) (m := m) (k := k) (N := N) (MonotoneOrbitBounds := MonotoneOrbitBounds) (N₁ := q')
    (𝓔 := 𝓔) (h_arg_8394 := h_arg_8394) (ϖ := ϖ) (R := R) (R₀ := ⌈(ϖ : ℝ) * Θ ^ 8⌉₊) (i₀ := i₀) (kl := kl) (linear_approximation_filter := linear_approximation_filter)
    (δ := δ) (δ' := prime_power_residue_family_condition.neg_mul_error_bound sc 7) (o := prime_power_residue_family_condition.neg_mul_error_bound sc 6) (e := prime_power_residue_family_condition.neg_mul_error_bound sc 7) (S := Θ ^ C) (τ := τ)
    h_loc_22471 global_bound_of_local_estimates_1 h_loc_17148 h_loc_18083 h_loc_15499 hinj h_arg_6130 eva_108 h_le_1177 h_le_3810 h_loc_23071 h_le_7831 hδ h_le_7831 h_loc_11946 orbit_height h_le_4907 hτ1 h_le_6668 h_loc_2475 h_loc_19040 ζ hζ hle
  refine FiniteIndexData.family_le_mono key ?_
  have hS2 : Θ ^ C ≤ sc.T ^ 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
        _ = sc.T := Real.rpow_one _
    exact h_loc_15499.trans (h1.trans (le_self_pow₀ pol_110 (by norm_num)))
  have h_le_4696 : int_to_lex_product τ (Θ ^ C) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 :=
    (ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ModularCounting.lex_product_le_inverse_sq h_loc_22210 h_le_4907 h_le_2959 (by positivity) hS2).trans
      (SignedMeasurePairings.inv_sq_le_neg_mul_error sc h_loc_22210)
  have matrix_comparison_of_local_data : 0 ≤ int_to_lex_product τ (Θ ^ C) := by unfold int_to_lex_product; exact Real.sqrt_nonneg _
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h_loc_21030 : (0 : ℝ) ≤ Co := by positivity
  have a1 : ((m : ℝ) + 1) * prime_power_residue_family_condition.neg_mul_error_bound sc 6 ≤ ((m : ℝ) + 1) * prime_power_residue_family_condition.neg_mul_error_bound sc 7 :=
    mul_le_mul_of_nonneg_left h_le_6837 (by positivity)
  have a2 : (Co : ℝ) * (((m : ℝ) + 1) * prime_power_residue_family_condition.neg_mul_error_bound sc 6) ≤ Co * (((m : ℝ) + 1) * prime_power_residue_family_condition.neg_mul_error_bound sc 7) :=
    mul_le_mul_of_nonneg_left a1 h_loc_21030
  have a3 : 100 * (m : ℝ) * int_to_lex_product τ (Θ ^ C) ≤ 100 * ((m : ℝ) + 1) * prime_power_residue_family_condition.neg_mul_error_bound sc 7 := by
    have := mul_le_mul (show 100 * (m : ℝ) ≤ 100 * ((m : ℝ) + 1) by linarith) h_le_4696 matrix_comparison_of_local_data (by positivity)
    linarith
  push_cast
  linarith [mul_nonneg h_loc_21030 hδ, mul_nonneg h_loc_21030 h_le_7831, mul_nonneg hm0 h_le_7831, mul_nonneg (mul_nonneg h_loc_21030 hm0) h_le_7831]

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1
