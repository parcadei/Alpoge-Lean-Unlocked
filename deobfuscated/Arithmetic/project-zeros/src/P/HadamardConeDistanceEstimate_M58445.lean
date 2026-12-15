module

public import P.MulLogLeOfIndexLe_M05019
public import P.ExistsBoundedProjectiveScaling_M83858
public import P.ModulusApproximationTransfer_M48506
public import P.PowerSeriesLiftZeroEqSelf_M35504
public import P.CommonProfileLocalBound_M75820
public import P.NegMulErrorBoundLeSucc_M67868
public import P.ExistsIntegerFiltration_M85076
public import P.ScaledNegativeErrorLeOne_M88966
public import P.HeightBoundOfDegreewiseEstimate_M71475
public import P.SiegelUniformizationCoordinate_M48199

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.FiniteResidueMeasure_3

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem hadamard_cone_distance_estimate {Y X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] [MetricSpace Y] [MetricCone Y]
    [Had_100 Y] (ι : Y → X) (hι : ∀ u v, matrix_family_bilinear_form (ι u) (ι v) = matrix_family_bilinear_form u v) {a b : X} {x g : Y} {ϖ : ℝ≥0}
    (hϖ : 0 < (ϖ : ℝ)) {L δ M : ℝ} (hL : L * ϖ ≤ matrix_family_bilinear_form x g) (ha : dist a (ι (ϖ⁻¹ • x)) ≤ δ)
    (hb : dist b (ι g) ≤ δ) (hna : isi_100 a ≤ M) (hnb : isi_100 b ≤ M) :
    L - (δ * M + (M + δ) * δ) ≤ matrix_family_bilinear_form a b := by
  have ist_101 := pairing_sub_profile_bound a b (ι g)
  have ite_101 := pairing_sub_profile_bound (ι g) a (ι (ϖ⁻¹ • x))
  rw [matrix_family_pairing_comm (ι g) a, matrix_family_pairing_comm (ι g) (ι (ϖ⁻¹ • x)), hι, bilinear_form_smul_left] at ite_101
  have hng : isi_100 (ι g) ≤ M + δ := by
    have h1 : isi_100 (ι g) ≤ dist (ι g) b + isi_100 b := by
      show dist (ι g) 0 ≤ dist (ι g) b + dist b 0
      exact dist_triangle _ _ _
    rw [dist_comm] at h1
    linarith
  have h_ne_zero_771 : 0 ≤ isi_100 a := dist_nonneg
  have h_loc_21323 : 0 ≤ isi_100 (ι g) := dist_nonneg
  have exists_normalized_moment_derivative : 0 ≤ dist b (ι g) := dist_nonneg
  have has_deriv_at_linear_mul_difference : 0 ≤ dist a (ι (ϖ⁻¹ • x)) := dist_nonneg
  have h_le_1135 : L ≤ ((ϖ⁻¹ : ℝ≥0) : ℝ) * matrix_family_bilinear_form x g := by
    rw [NNReal.coe_inv, le_inv_mul_iff₀ hϖ]
    linarith [mul_comm L (ϖ : ℝ)]
  have e1 : isi_100 a * dist b (ι g) ≤ M * δ := mul_le_mul hna hb exists_normalized_moment_derivative (h_ne_zero_771.trans hna)
  have e2 : isi_100 (ι g) * dist a (ι (ϖ⁻¹ • x)) ≤ (M + δ) * δ := mul_le_mul hng ha has_deriv_at_linear_mul_difference (h_loc_21323.trans hng)
  have a1 := (abs_le.mp ist_101).1
  have a2 := (abs_le.mp ite_101).1
  linarith

theorem common_modulus_residue_radius_bound (hH : galois_field_measure_condition) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : RationalUltrascale, RationalMatrixAlgebraConditions c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], denominator_growth_condition ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.InvariantPairApproximation sc' (Q' i) (Cone.pri_103 sc'.n ((finite_ball_region g i₀ kl linear_approximation_filter).indicator fun _ => (1 : ℝ≥0))),
    ∀ J' : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q' α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α),
    ∀ B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q', siegel_uniformization_1 B →
      sc.ω.hol_101 (1 / 2) fun P =>
        5 * κ * (rational_matrix_point_condition m : ℝ) * (recursive_weight_bound - ε / 2) - 1 / 2 ≤ matrix_family_bilinear_form (w.A.map_105 P ((invariant_family_of_indicator (κ := κ) ϖ R' K).Y B)) (w.A.map_105 P ((Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100).Y B)) := by
  obtain ⟨hypersurface_complexity_bound_1, coeff_add_2, ha⟩ := modulus_approximation_transfer hH
  obtain ⟨exists_alg_equiv_of_fixed_values, hj⟩ := ResidueMeasure_12.exists_rational_sign_order_exponent
  obtain ⟨BoundedProjectionData, cs, hs⟩ := ResidueMeasure_12.common_modulus_radius_extension hH
  obtain ⟨ce, he⟩ := scaled_negative_error_le_one (hypersurface_complexity_bound_1 + 1) (hypersurface_complexity_bound_1 + 1)
  refine ⟨hypersurface_complexity_bound_1 + BoundedProjectionData, coeff_add_2 + exists_alg_equiv_of_fixed_values + cs + ce + 10, ?_⟩
  intro w sc g hE ε Θ r κ m N lie_103 ϖ i₀ kl linear_approximation_filter hS R' h_le_2760 h_loc_1580 sc' hle_121 hω hT hG hn Q' h_loc_24509 h_loc_19363 h_arg_9519 K J' B hB
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_7234 : (100 : ℝ) ≤ Θ := hS.hundred_le_theta
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_2746 : ∀ c', c' ≤ coeff_add_2 + exists_alg_equiv_of_fixed_values + cs + ce + 10 → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ h_le_5806 h).trans hS.theta_pow_le_scale
  have h_mem_2083 : sc.T ^ (coeff_add_2 + exists_alg_equiv_of_fixed_values + cs + ce + 10) ≤ g.β := hE.log_terms_le_fractional_powers.2.2.2.1
  have h_le_1196 : (100 : ℝ) ≤ g.β := le_trans h_loc_22210 (le_trans (le_self_pow₀ pol_110 (by omega)) h_mem_2083)
  have h_loc_8098 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hlo : (g.β * sc.T) ^ (coeff_add_2 + exists_alg_equiv_of_fixed_values + cs + ce + 10) ≤ sc.lo := hE.log_terms_le_fractional_powers.2.2.2.2.1
  have period_pairing_add_left_1 : denominator_growth_condition ((g.β * sc.T) ^ coeff_add_2) Q' := h_loc_19363.mono (pow_le_pow_right₀ h_loc_8098 (by omega))
  have pairing_sub_left : denominator_growth_condition ((g.β * sc.T) ^ cs) Q' := h_loc_19363.mono (pow_le_pow_right₀ h_loc_8098 (by omega))
  obtain ⟨-, -, hnx, hny⟩ := ha w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter (hS.mono (by omega) (by omega))
    R' h_le_2760 h_loc_1580 sc' (hle_121.mono (by omega)) hω hT hG hn Q' period_pairing_add_left_1 h_arg_9519 K J' B hB
  have hmn : m ≤ sc.n := hS.index_le_radius.trans hS.r_le_n
  have h_loc_10017 : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.index_le_radius).trans hS.r_le
  have hj' := hj w sc g (hE.mono (by omega)) Θ h_loc_7234 (h_le_2746 exists_alg_equiv_of_fixed_values (by omega)) κ m h_loc_10017 hS.kappa_le_theta Q'
    (ResidueMeasure_12.interval_sign_order g m i₀ kl linear_approximation_filter) J' B hB
  have hs' := hs w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter (hS.mono (by omega) (by omega))
    R' h_le_2760 h_loc_1580 sc' (hle_121.mono (by omega)) hω hT hG hn Q' pairing_sub_left h_arg_9519 K B hB
  have h_loc_2014 := he sc Θ h_loc_7234 (h_le_2746 ce (by omega))
  have h_le_47 : prime_power_residue_family_condition.neg_mul_error_bound sc 4 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := neg_mul_error_bound_mono_1 sc 4
  have h_le_4434 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have h_le_2023 : prime_power_residue_family_condition.neg_mul_error_bound sc 4 ≤ 1 := neg_mul_error_bound_le_one sc 4
  have hlo_102 : prime_power_residue_family_condition.neg_mul_error_bound sc 4 * Θ ^ hypersurface_complexity_bound_1 + (Θ ^ hypersurface_complexity_bound_1 + prime_power_residue_family_condition.neg_mul_error_bound sc 4) * prime_power_residue_family_condition.neg_mul_error_bound sc 4 ≤ 1 / 2 := by
    have ten_101 : Θ ^ (hypersurface_complexity_bound_1 + 1) = Θ ^ hypersurface_complexity_bound_1 * Θ := pow_succ Θ hypersurface_complexity_bound_1
    have analytic_geometry : 0 ≤ Θ ^ hypersurface_complexity_bound_1 := by positivity
    have integral_finset : 1 ≤ Θ ^ hypersurface_complexity_bound_1 := one_le_pow₀ h_le_5806
    have h5 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := h_le_4434.trans h_le_47
    have abv_100 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 * (Θ ^ hypersurface_complexity_bound_1 * Θ) ≤ 1 / 3 := by
      have h := h_loc_2014
      rw [ten_101] at h
      have e : prime_power_residue_family_condition.neg_mul_error_bound sc 5 * (1 + Θ ^ hypersurface_complexity_bound_1 * Θ + 2 * (Θ ^ hypersurface_complexity_bound_1 * Θ)) =
          prime_power_residue_family_condition.neg_mul_error_bound sc 5 + 3 * (prime_power_residue_family_condition.neg_mul_error_bound sc 5 * (Θ ^ hypersurface_complexity_bound_1 * Θ)) := by ring
      rw [e] at h
      linarith
    have h7 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 * Θ ^ hypersurface_complexity_bound_1 ≤ 1 / 300 := by
      have h1 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 * Θ ^ hypersurface_complexity_bound_1 * 100 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 * Θ ^ hypersurface_complexity_bound_1 * Θ :=
        mul_le_mul_of_nonneg_left h_loc_7234 (by positivity)
      have e2 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 * (Θ ^ hypersurface_complexity_bound_1 * Θ) = prime_power_residue_family_condition.neg_mul_error_bound sc 5 * Θ ^ hypersurface_complexity_bound_1 * Θ := by ring
      linarith
    have h_loc_9582 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ 1 / 300 := by
      have := le_mul_of_one_le_right h5 integral_finset
      linarith
    have h_loc_102 : prime_power_residue_family_condition.neg_mul_error_bound sc 4 * Θ ^ hypersurface_complexity_bound_1 ≤ 1 / 300 := le_trans (mul_le_mul_of_nonneg_right h_le_47 analytic_geometry) h7
    have hlo_156 : prime_power_residue_family_condition.neg_mul_error_bound sc 4 ≤ 1 / 300 := h_le_47.trans h_loc_9582
    have h_loc_5274 : prime_power_residue_family_condition.neg_mul_error_bound sc 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 4 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 * 1 := mul_le_mul_of_nonneg_left h_le_2023 h_le_4434
    have spe_100 : prime_power_residue_family_condition.neg_mul_error_bound sc 4 * Θ ^ hypersurface_complexity_bound_1 + (Θ ^ hypersurface_complexity_bound_1 + prime_power_residue_family_condition.neg_mul_error_bound sc 4) * prime_power_residue_family_condition.neg_mul_error_bound sc 4 =
        2 * (prime_power_residue_family_condition.neg_mul_error_bound sc 4 * Θ ^ hypersurface_complexity_bound_1) + prime_power_residue_family_condition.neg_mul_error_bound sc 4 * prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by ring
    linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have hτ1 : sc.τ ≤ 1 := by
    have he : sc.e / sc.T ≤ 1 := by
      rw [div_le_one adj_101]
      linarith [sc.linear_count_le_log_cube, (div_le_one adj_101).mpr pol_110, show 1 / sc.T ≤ 1 from (div_le_one adj_101).mpr pol_110]
    exact sc.tau_eq_1.trans (pow_le_one₀ (div_nonneg sc.ramification_index_pos.le adj_101.le) he)
  have theta_pow_le_scale_1 : Θ ≤ sc.T := by simpa using h_le_2746 1 (by omega)
  have h_le_3840 : 100 * sc.T ≤ g.β * sc.T := mul_le_mul_of_nonneg_right h_le_1196 adj_101.le
  have h_le_7951 : 100 ≤ g.β * sc.T := by linarith
  have h_le_2001 : sc.T ≤ g.β * sc.T := by linarith
  have h_le_5813 : g.β * sc.T < sc.lo := by
    have h1 : g.β * sc.T < (g.β * sc.T) ^ 2 := by
      have h_loc_21736 : 1 < g.β * sc.T := by linarith
      calc g.β * sc.T = g.β * sc.T * 1 := (mul_one _).symm
        _ < g.β * sc.T * (g.β * sc.T) := mul_lt_mul_of_pos_left h_loc_21736 (by linarith)
        _ = (g.β * sc.T) ^ 2 := (sq _).symm
    have h2 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (coeff_add_2 + exists_alg_equiv_of_fixed_values + cs + ce + 10) := pow_le_pow_right₀ h_loc_8098 (by omega)
    linarith
  have hlt_103 := g.inv_sq_pos
  have hε0 := hS.ε_pos
  have analytic_polynomial_condition_of_special_linear := g.beta_condition
  have h_loc_13922 : 0 < Real.exp (i₀ * g.η) := Real.exp_pos _
  have h_le_5400 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have h_ne_zero_1094 : (0 : ℝ) < ϖ := by rw [hS.radius_eq_scaled_exp]; positivity
  have h_loc_22755 : ((5 * ϖ : ℝ≥0) : ℝ) = 2 * (g.β * Real.exp (i₀ * g.η)) := by push_cast; rw [hS.radius_eq_scaled_exp]; ring
  have h_loc_9611 : (1 : ℝ≥0) ≤ 5 * ϖ := by
    have : (1 : ℝ) ≤ ((5 * ϖ : ℝ≥0) : ℝ) := by
      rw [h_loc_22755]
      have := le_mul_of_one_le_right analytic_polynomial_condition_of_special_linear.le h_le_5400
      linarith
    exact_mod_cast this
  have h_loc_10353 : 2 ≤ Real.exp (linear_approximation_filter * g.η) := by
    have h1 : Real.log 2 / g.η ≤ linear_approximation_filter := by rw [hS.steps_eq_ceil_log_two]; exact Nat.le_ceil _
    have h2 : Real.log 2 ≤ linear_approximation_filter * g.η := by rwa [div_le_iff₀ hlt_103] at h1
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr h2
  have exists_compatible_local_transform : Real.exp (-(kl * g.η)) ≤ ε := by
    have h1 : Real.log ε⁻¹ / g.η ≤ kl := by rw [hS.reindex_apply_2]; exact Nat.le_ceil _
    have h2 : Real.log ε⁻¹ ≤ kl * g.η := by rwa [div_le_iff₀ hlt_103] at h1
    rw [Real.log_inv] at h2
    calc Real.exp (-(kl * g.η)) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (by linarith)
      _ = ε := Real.exp_log hε0
  have h_loc_2906 : Real.exp (((i₀ + linear_approximation_filter : ℕ) : ℝ) * g.η) = Real.exp (i₀ * g.η) * Real.exp (linear_approximation_filter * g.η) := by
    rw [← Real.exp_add]; push_cast; ring_nf
  have h_loc_10059 : Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η) = Real.exp (i₀ * g.η) * Real.exp (-(kl * g.η)) := by
    rw [← Real.exp_add, Nat.cast_sub hS.span_mul_vec_le]; ring_nf
  have height_linear_forms_le : ((5 * ϖ : ℝ≥0) : ℝ) ≤ g.β * Real.exp (((i₀ + linear_approximation_filter : ℕ) : ℝ) * g.η) := by
    rw [h_loc_22755, h_loc_2906]
    have h := mul_le_mul_of_nonneg_left h_loc_10353 (by positivity : (0 : ℝ) ≤ g.β * Real.exp (i₀ * g.η))
    calc 2 * (g.β * Real.exp (i₀ * g.η)) = g.β * Real.exp (i₀ * g.η) * 2 := by ring
      _ ≤ g.β * Real.exp (i₀ * g.η) * Real.exp (linear_approximation_filter * g.η) := h
      _ = g.β * (Real.exp (i₀ * g.η) * Real.exp (linear_approximation_filter * g.η)) := by ring
  have h_loc_3218 : g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η) ≤ ε / 2 * ((5 * ϖ : ℝ≥0) : ℝ) := by
    rw [h_loc_22755, h_loc_10059]
    have h := mul_le_mul_of_nonneg_left exists_compatible_local_transform (by positivity : (0 : ℝ) ≤ g.β * Real.exp (i₀ * g.η))
    calc g.β * (Real.exp (i₀ * g.η) * Real.exp (-(kl * g.η)))
        = g.β * Real.exp (i₀ * g.η) * Real.exp (-(kl * g.η)) := by ring
      _ ≤ g.β * Real.exp (i₀ * g.η) * ε := h
      _ = ε / 2 * (2 * (g.β * Real.exp (i₀ * g.η))) := by ring
  have hsub : Set.Ioc (ε / 2 * ((5 * ϖ : ℝ≥0) : ℝ)) ((5 * ϖ : ℝ≥0) : ℝ) ⊆ finite_ball_region g i₀ kl linear_approximation_filter := by
    rintro μ ⟨h1, h2⟩
    exact ⟨lt_of_le_of_lt h_loc_3218 h1, h2.trans height_linear_forms_le⟩
  have h_loc_19966 : g.β * Real.exp (((i₀ + linear_approximation_filter : ℕ) : ℝ) * g.η) ≤ g.β * sc.T := by
    have hK : ((i₀ + linear_approximation_filter : ℕ) : ℝ) * g.η ≤ g.K * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hS.index_add_offset_le) hlt_103.le
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hK).trans hE.log_terms_le_fractional_powers.2.2.1) analytic_polynomial_condition_of_special_linear.le
  have h_lt_1219 : 1 < g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η) := by
    have h := Real.one_le_exp (by positivity : (0 : ℝ) ≤ ((i₀ - kl : ℕ) : ℝ) * g.η)
    have := le_mul_of_one_le_right analytic_polynomial_condition_of_special_linear.le h
    linarith
  have hmeas : MeasurableSet (finite_ball_region g i₀ kl linear_approximation_filter) := by unfold finite_ball_region; exact measurableSet_Ioc
  have hhi : ∀ (i : Fin (m + 1)) (j : ℕ) (μ : ℝ), μ ∈ Set.Ioc (((5 * ϖ : ℝ≥0) : ℝ) / 2) ((5 * ϖ : ℝ≥0) : ℝ) →
      (i : ℕ) + j < m → 1 ≤ ResidueMeasure_12.interval_sign_order g m i₀ kl linear_approximation_filter i j μ := by
    rintro i j μ ⟨h1, h2⟩ hij
    refine ResidueMeasure_12.one_le_ball_weight_of_index_lt g ⟨?_, h2.trans height_linear_forms_le⟩ hij
    rw [h_loc_22755] at h1
    linarith
  have h_loc_22453 : ∀ (i : Fin (m + 1)) (j : ℕ) (μ : ℝ),
      μ ∈ Set.Ioc (ε / 2 * ((5 * ϖ : ℝ≥0) : ℝ)) (((5 * ϖ : ℝ≥0) : ℝ) / 2) →
      j < m → 1 ≤ ResidueMeasure_12.interval_sign_order g m i₀ kl linear_approximation_filter i j μ := by
    rintro i j μ ⟨h1, h2⟩ hj
    refine ResidueMeasure_12.one_le_ball_weight g ⟨lt_of_le_of_lt h_loc_3218 h1, ?_⟩ hj
    rw [h_loc_22755] at h2
    linarith
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω hs' hj') (by norm_num) ?_
  rintro P hP ⟨hPs, h_loc_21592⟩
  have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
  obtain ⟨h_lt_244, h_loc_19448⟩ := sc.exists_computable_growth_exponent P hP
  have h_le_62 : sc.lo ≤ ((P : ℕ) : ℝ) := by exact_mod_cast h_lt_244
  have h_loc_19757 : m < (P : ℕ) := by
    have : (m : ℝ) < ((P : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have h_lt_1030 : 20 / (ε / 2) < ((P : ℕ) : ℝ) := by
    have e : 20 / (ε / 2) = 40 * ε⁻¹ := by field_simp; ring
    rw [e]
    have := hS.inv_epsilon_le_theta
    linarith
  have h_loc_18809 : finite_ball_region g i₀ kl linear_approximation_filter ⊆ Ari_102.Pri_101.ima_100 (P : ℕ) := by
    rw [w.exists_int_of_linear_tests.1 (P : ℕ)]
    rintro μ ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have h_lt_421 : ∀ α : NormalizedWeightCoordinates κ m, (0 : ℝ) < Q' α.2 := fun α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hQP : ∀ α : NormalizedWeightCoordinates κ m, (((P : ℕ) : ℝ) ^ sc.n) ≤ sc.τ / 10 * Q' α.2 := by
    intro α
    have hh := (J' α).hat
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_loc_19448 _
    linarith
  obtain ⟨E, h_loc_22855, h_loc_18923⟩ := uniform_coordinates_at_good_prime (q := fun α : NormalizedWeightCoordinates κ m => Q' α.2)
    (X := fun α o => B o α) hB (m := (P : ℕ) ^ sc.n) (fun α => by
      have h1 := hQP α
      have h2 : ((P : ℕ) : ℝ) ^ sc.n ≤ Q' α.2 :=
        calc ((P : ℕ) : ℝ) ^ sc.n ≤ sc.τ / 10 * Q' α.2 := h1
          _ ≤ 1 * Q' α.2 := mul_le_mul_of_nonneg_right (by linarith [hτ1, sc.tau_pos]) (h_lt_421 α).le
          _ = Q' α.2 := one_mul _
      exact_mod_cast h2)
  have h_loc_13119 : prime_power_residue_condition_1 sc.τ E (fun α o => ((B o α).val : ℤ)) := by
    refine ⟨h_loc_22855, fun α => (h_loc_18923 α).trans ?_⟩
    rw [div_le_iff₀ (h_lt_421 α)]
    push_cast
    have h1 := hQP α
    have h2 := mul_nonneg sc.tau_pos.le (h_lt_421 α).le
    linarith
  have h_loc_8499 : siegel_uniformization_1 (fun o (k : Fin κ) (i : Fin (m + 1)) => E (k, i) o) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_13119.1 (Equiv.curry (Fin κ) (Fin (m + 1)) (ZMod ((P : ℕ) ^ sc.n)))
  have hxs := hPs h7 (fun o k i => E (k, i) o) h_loc_13119
  have hxj := h_loc_21592 h7 (fun o k i => E (k, i) o) h_loc_13119
  obtain ⟨hfix, hx'⟩ := ResidueMeasure_12.common_profile_local_bound (w.sys P h7) w.exists_int_of_linear_tests h7 h_loc_19757 sc.one_le_parameter hmn h_loc_8499 h_loc_9611 hmeas h_loc_18809
  have h_loc_8086 := prime_measure_estimate_of_large_prime (w.sys P h7) w.exists_int_of_linear_tests h7 h_loc_19757 sc.one_le_parameter hmn h_loc_8499 (ε := ε / 2) (by linarith)
    (by linarith [hS.epsilon_le_one_div_hundred]) h_lt_1030 h_loc_9611 hmeas hsub h_loc_18809 (ResidueMeasure_12.ball_weight_level_condition g hmn i₀ kl linear_approximation_filter)
    (ResidueMeasure_12.ball_indicator_zero_or_one g m i₀ kl linear_approximation_filter) hhi h_loc_22453 hfix hx'
  have hna : isi_100 (w.A.map_105 P ((invariant_family_of_indicator (κ := κ) ϖ R' K).Y B)) ≤ Θ ^ hypersurface_complexity_bound_1 := by rw [DenseRationalPlaceSystem.integrality_test_map_residue]; exact hnx
  have hnb : isi_100 (w.A.map_105 P ((Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100).Y B)) ≤ Θ ^ hypersurface_complexity_bound_1 := by
    rw [DenseRationalPlaceSystem.integrality_test_map_residue]; exact hny
  have hfin := hadamard_cone_distance_estimate (w.core P).exi_102 (fun u v => ((w.core P).preserves_pairing_and_invariant u v).1) h_ne_zero_1094
    (L := 5 * κ * (rational_matrix_point_condition m : ℝ) * (recursive_weight_bound - ε / 2)) (by
      refine le_of_eq_of_le ?_ h_loc_8086
      push_cast
      ring) hxs hxj hna hnb
  calc 5 * κ * (rational_matrix_point_condition m : ℝ) * (recursive_weight_bound - ε / 2) - 1 / 2
      ≤ 5 * κ * (rational_matrix_point_condition m : ℝ) * (recursive_weight_bound - ε / 2) -
          (prime_power_residue_family_condition.neg_mul_error_bound sc 4 * Θ ^ hypersurface_complexity_bound_1 + (Θ ^ hypersurface_complexity_bound_1 + prime_power_residue_family_condition.neg_mul_error_bound sc 4) * prime_power_residue_family_condition.neg_mul_error_bound sc 4) := by linarith [hlo_102]
    _ ≤ _ := hfin

end ExtendedRiemannHypothesis_1.Filter.FiniteResidueMeasure_3
