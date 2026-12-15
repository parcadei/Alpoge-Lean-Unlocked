module

public import P.MulLogLeOfIndexLe_M05019
public import P.PrimeMeasureEstimateOfLargePrime_M69444
public import P.UniformScaleEstimate_M87392
public import P.HeightBoundOfDegreewiseEstimate_M71475
public import P.LogCardBoxLeSq_M99868
public import P.BoundedFamilyComparison_M07996
public import P.OptionalResidueWeightSmul_M35787
public import P.SiegelUniformizationCoordinate_M48199
import P.BoundedMultiplierOfCellBounds_M26407
import P.ExistsRelationWithNonzeroConstant_M07851
import P.DisjointAverageNormDistBounds_M28661
import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ResidueMeasure_12

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Filter.ModularDistribution

theorem neg_mul_error_bound_le_succ {sc : RationalUltrascale} (hT : (100 : ℝ) ^ 100 ≤ sc.T) : 8 * prime_power_residue_family_condition.neg_mul_error_bound sc 3 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h3 : prime_power_residue_family_condition.neg_mul_error_bound sc 3 = prime_power_residue_family_condition.neg_mul_error_bound sc 4 ^ 3 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [← Real.rpow_mul_natCast adj_101.le]
    norm_num
  have h4 : prime_power_residue_family_condition.neg_mul_error_bound sc 4 ≤ 1 / 3 := by
    have h1 : ((100 : ℝ) ^ 100) ^ ((1 : ℝ) / 81) ≤ sc.T ^ ((1 : ℝ) / 81) :=
      Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have h2 : (3 : ℝ) ≤ ((100 : ℝ) ^ 100) ^ ((1 : ℝ) / 81) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      calc (3 : ℝ) ≤ 100 := by norm_num
        _ = (100 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have e : -((1 / 3 : ℝ) ^ 4) = -((1 : ℝ) / 81) := by norm_num
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [e, Real.rpow_neg adj_101.le]
    calc (sc.T ^ ((1 : ℝ) / 81))⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (h2.trans h1)
      _ = 1 / 3 := by norm_num
  have h0 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := error_bound_nonneg sc 4
  rw [h3]
  nlinarith [mul_nonneg h0 h0]

theorem weierstrass_bound_of_root_heights (s : RationalUltrascale) (ht : prime_power_residue_family_condition.modular_divisibility_data_condition_1 s) : s.τ ≤ s.T⁻¹ ^ 80 := by
  have h_le_2031 : 0 < s.T := by linarith [s.hundred_le_thirtieth_power]
  have h_le_7105 : 1 ≤ s.T := by linarith [s.hundred_le_thirtieth_power]
  have h_le_6587 : s.T ^ (-20 : ℝ) = (s.T ^ 20)⁻¹ := by rw [Real.rpow_neg h_le_2031.le]; norm_cast
  have he : s.e ≤ (s.T ^ 20)⁻¹ := h_le_6587 ▸ ht.2.2
  have hq : s.e / s.T ≤ s.T⁻¹ ^ 21 := by
    calc s.e / s.T = s.e * s.T⁻¹ := div_eq_mul_inv _ _
      _ ≤ (s.T ^ 20)⁻¹ * s.T⁻¹ := mul_le_mul_of_nonneg_right he (inv_nonneg.2 h_le_2031.le)
      _ = s.T⁻¹ ^ 21 := by rw [← inv_pow]; ring
  have h_loc_2861 : 0 ≤ s.T⁻¹ := inv_nonneg.2 h_le_2031.le
  have h_loc_456 : s.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h_le_7105
  calc s.τ ≤ (s.e / s.T) ^ 4 := s.tau_eq_1
    _ ≤ (s.T⁻¹ ^ 21) ^ 4 := pow_le_pow_left₀ (div_nonneg s.ramification_index_pos.le h_le_2031.le) hq 4
    _ = s.T⁻¹ ^ 84 := by rw [← pow_mul]
    _ ≤ s.T⁻¹ ^ 80 := pow_le_pow_of_le_one h_loc_2861 h_loc_456 (by norm_num)

theorem common_modulus_radius_extension (hH : galois_field_measure_condition) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : RationalUltrascale, RationalMatrixAlgebraConditions c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], denominator_growth_condition ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.InvariantPairApproximation sc' (Q' i) (Cone.pri_103 sc'.n ((finite_ball_region g i₀ kl linear_approximation_filter).indicator fun _ => (1 : ℝ≥0))),
    ∀ B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q', siegel_uniformization_1 B →
      sc.ω.hol_101 (1 / 4) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (Z : characteristic_locus → Fin κ → Fin (m + 1) → ZMod ((P : ℕ) ^ sc.n)),
        prime_power_residue_condition_1 sc.τ (fun α o => Z o α.1 α.2) (fun α o => ((B o α).val : ℤ)) →
        dist (w.A.map_105 P ((invariant_family_of_indicator (κ := κ) ϖ R' K).Y B))
          ((w.core P).exi_102 (ϖ⁻¹ • Ari_102.PrimeLocalAnalysis.mat_100 (w.core P).W' (5 * ϖ * m)
            (residue_array_element (w.sys P h7) (5 * ϖ) (finite_ball_region g i₀ kl linear_approximation_filter) Z))) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by
  obtain ⟨ScaledLaurentMonomialData, ch, h_loc_20222⟩ := ExtendedRiemannHypothesis_1.Filter.uniform_scale_estimate
  obtain ⟨ValuationPullbackBounds, cr, hrc⟩ := common_modulus_approximation_extension hH
  obtain ⟨cs, hlo_119⟩ := exists_prime_log_threshold
  refine ⟨ValuationPullbackBounds, ch + cr + cs + 100, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS R' hR1 h_le_389 sc' hle_121 hω hT hG hn Q' _ h_loc_19363 exh_100 K B hB
  subst hn
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_7234 : (100 : ℝ) ≤ Θ := hS.hundred_le_theta
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_2746 : ∀ c', c' ≤ ch + cr + cs + 100 → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ h_le_5806 h).trans hS.theta_pow_le_scale
  have h_mem_2083 : sc.T ^ (ch + cr + cs + 100) ≤ g.β := hE.log_terms_le_fractional_powers.2.2.2.1
  have h_loc_8098 : (1 : ℝ) ≤ g.β * sc.T := hE.one_le_beta_mul_scale
  have h_loc_10017 : ((sc'.n : ℕ) : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.index_le_radius).trans hS.r_le
  have hmn : sc'.n ≤ sc.n := hS.index_le_radius.trans hS.r_le_n
  have hlt_103 := g.inv_sq_pos
  have analytic_polynomial_condition_of_special_linear := g.beta_condition
  have h_le_5400 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have h_le_7712 : Real.exp (i₀ * g.η) ≤ sc.T := by
    have hK : (i₀ : ℝ) * g.η ≤ g.K * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_add_right i₀ linear_approximation_filter).trans hS.index_add_offset_le) hlt_103.le
    exact (Real.exp_le_exp.mpr hK).trans hE.log_terms_le_fractional_powers.2.2.1
  have h_le_632 : sc.T ≤ ϖ := by
    rw [hS.radius_eq_scaled_exp]
    have h2 : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ pol_110 (by omega)).trans h_mem_2083
    have h3 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right analytic_polynomial_condition_of_special_linear.le h_le_5400
    nlinarith
  have h_loc_6679 : (ϖ : ℝ) ≤ g.β * sc.T := by
    rw [hS.radius_eq_scaled_exp]
    have := mul_le_mul_of_nonneg_left h_le_7712 analytic_polynomial_condition_of_special_linear.le
    nlinarith
  have h_ne_zero_1094 : (0 : ℝ) < ϖ := by linarith
  have h_ne_zero_229 : ϖ ≠ 0 := fun h => by rw [h] at h_ne_zero_1094; simp at h_ne_zero_1094
  have h_loc_20991 := h_loc_20222 w sc' g (hle_121.mono (by omega)) Θ h_loc_7234 (by rw [hT]; exact h_le_2746 ch (by omega)) κ sc'.n
    hS.one_le_m h_loc_10017 hS.kappa_le_theta ϖ R' (by rw [hT]; exact h_le_632) (by rw [hT]; exact h_loc_6679) (by rw [hG]; exact hR1)
    (by rw [hG]; exact h_le_389) Q' (by rw [hT]; exact h_loc_19363.mono (pow_le_pow_right₀ h_loc_8098 (by omega)))
    (by rw [hT]; exact exh_100) _ K B hB
  have h_loc_3479 := hrc w sc g (hE.mono (by omega)) ε Θ r κ sc'.n N ϖ i₀ kl linear_approximation_filter (hS.mono le_rfl (by omega))
    R' hR1 h_le_389 sc' (hle_121.mono (by omega)) hω hT hG rfl Q' (h_loc_19363.mono (pow_le_pow_right₀ h_loc_8098 (by omega))) exh_100 K B hB
  rw [hω] at h_loc_20991
  have hlo_101 : prime_power_residue_family_condition.neg_mul_error_bound sc' 3 = prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; rw [hT]
  have h_loc_9582 := neg_mul_error_bound_le_succ (le_trans (pow_le_pow_left₀ (by norm_num) h_loc_7234 100) (h_le_2746 100 (by omega)))
  have hτ : sc.τ ≤ sc.T⁻¹ ^ 80 := weierstrass_bound_of_root_heights sc hE.exists_small_power_specialization
  have hτ' : sc'.τ ≤ sc.T⁻¹ ^ 80 := by rw [← hT]; exact weierstrass_bound_of_root_heights sc' hle_121.exists_small_power_specialization
  have hmeas : MeasurableSet (finite_ball_region g i₀ kl linear_approximation_filter) := by unfold finite_ball_region; exact measurableSet_Ioc
  have h_loc_7225 : sc'.τ ≤ 1 := hτ'.trans (pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ pol_110))
  refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω h_loc_20991 h_loc_3479) (by norm_num) ?_
  rintro P hP ⟨hPs, h_le_7967⟩ h7 Z int_109
  obtain ⟨-, h_loc_19448⟩ := sc.exists_computable_growth_exponent P hP
  have h_loc_13118 : ((P : ℕ) : ℝ) ≤ sc'.Y := by
    have hw := sc'.exists_computable_growth_exponent
    rw [hω] at hw
    exact (hw P hP).2
  have h_lt_421 : ∀ α : NormalizedWeightCoordinates κ sc'.n, (0 : ℝ) < Q' α.2 := fun α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hQP : ∀ α : NormalizedWeightCoordinates κ sc'.n, ((P : ℕ) : ℝ) ^ sc'.n ≤ sc'.τ / 10 * Q' α.2 := by
    intro α
    have hh := (K α.2).hat
    have : ((P : ℕ) : ℝ) ^ sc'.n ≤ sc'.Y ^ sc'.n := pow_le_pow_left₀ (by positivity) h_loc_13118 _
    linarith
  obtain ⟨E, h_loc_22855, h_loc_18923⟩ := uniform_coordinates_at_good_prime (q := fun α : NormalizedWeightCoordinates κ sc'.n => Q' α.2)
    (X := fun α o => B o α) hB (m := (P : ℕ) ^ sc'.n) (fun α => by
      have h1 := hQP α
      have h2 : ((P : ℕ) : ℝ) ^ sc'.n ≤ Q' α.2 := by nlinarith [h_lt_421 α, sc'.tau_pos]
      exact_mod_cast h2)
  have h_loc_13119 : prime_power_residue_condition_1 sc'.τ E (fun α o => ((B o α).val : ℤ)) := by
    refine ⟨h_loc_22855, fun α => (h_loc_18923 α).trans ?_⟩
    rw [div_le_iff₀ (h_lt_421 α)]
    push_cast
    have h1 := hQP α
    have h2 := mul_nonneg sc'.tau_pos.le (h_lt_421 α).le
    linarith
  have h_loc_12803 : siegel_uniformization_1 (fun o (k : Fin κ) (i : Fin (sc'.n + 1)) => E (k, i) o) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_13119.1 (Equiv.curry (Fin κ) (Fin (sc'.n + 1)) (ZMod ((P : ℕ) ^ sc'.n)))
  have h_loc_8499 : siegel_uniformization_1 Z :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv int_109.1 (Equiv.curry (Fin κ) (Fin (sc'.n + 1)) (ZMod ((P : ℕ) ^ sc.n)))
  have h_le_3717 : ((sc'.n : ℕ) : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (P : ℕ))
    have hlo_200 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
    have h_loc_2689 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) h_loc_19448
    have hmn' : ((sc'.n : ℕ) : ℝ) ≤ (sc.n : ℝ) := by exact_mod_cast hmn
    have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := by positivity
    calc ((sc'.n : ℕ) : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.n * Real.log ((P : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hmn' hlo_200
      _ ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h_loc_2689 form_nonneg_of_mem
      _ ≤ _ := hE.exists_small_power_specialization.2.1
  set h_loc_1579 := residue_array_element (w.sys P h7) (5 * ϖ) (finite_ball_region g i₀ kl linear_approximation_filter)
    (fun o (k : Fin κ) (i : Fin (sc'.n + 1)) => E (k, i) o) with hXE
  set h_loc_18786 := residue_array_element (w.sys P h7) (5 * ϖ) (finite_ball_region g i₀ kl linear_approximation_filter) Z with hXZ
  have h_loc_10909 : h_loc_18786 = residue_array_element (w.sys P h7) (5 * ϖ) (finite_ball_region g i₀ kl linear_approximation_filter)
      (fun ω k i => dist_le_of_rare_residue_error (P : ℕ) sc'.n (Z ω k i)) :=
    residue_array_reduction (w.sys P h7) hmn (5 * ϖ) hmeas h_loc_8499
  have h_loc_2215 : prime_power_residue_condition_1 sc.τ (fun α ω => dist_le_of_rare_residue_error (P : ℕ) sc'.n (Z ω α.1 α.2)) (fun α o => ((B o α).val : ℤ)) :=
    modular_condition_of_reduction hmn int_109
  have h_loc_14835 := hlo_119 w sc Θ h_loc_7234 (h_le_2746 cs (by omega)) hE.exists_small_power_specialization κ sc'.n hS.one_le_m h_loc_10017 hS.kappa_le_theta P h7 h_le_3717 ϖ
    (by exact_mod_cast h_ne_zero_1094) _ hmeas sc.τ sc'.τ hτ hτ' _ _ _ h_loc_2215 h_loc_13119
  have h_loc_14287 : bou_100 (fun o (k : Fin κ) (i : Fin (sc'.n + 1)) => E (k, i) o) h_loc_1579 :=
    residue_array_bounded (w.sys P h7) (5 * ϖ) hmeas h_loc_12803 le_rfl
  have h_loc_1136 : bou_100 Z h_loc_18786 := residue_array_bounded (w.sys P h7) (5 * ϖ) hmeas h_loc_8499 hmn
  have h_loc_8568 : admissible_parameter (ϖ⁻¹ • h_loc_1579) := ((box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ h_loc_14287).parameter_condition_of_local h_loc_12803.1
  have h_loc_21210 : admissible_parameter (ϖ⁻¹ • h_loc_18786) := ((box_cone_and_is_closed_of_bounded_parameters _).1.smul _ _ h_loc_1136).parameter_condition_of_local h_loc_8499.1
  have eval_weighted_homogeneous_smul_1 : ϖ⁻¹ • mat_100 (w.core P).W' (5 * ϖ * (sc'.n : ℝ≥0)) h_loc_18786 =
      mat_100 (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • h_loc_18786) := by
    rw [← local_mean_square_scale_1 h_loc_8499 h_loc_1136]
    congr 1
    rw [mul_comm 5 ϖ, mul_assoc, ← mul_assoc ϖ⁻¹, inv_mul_cancel₀ h_ne_zero_229, one_mul]
  have local_valuation_transfer_of_variable_family := projective_residue_character_sum (w.sys P h7) ϖ hmeas h_loc_12803
  have exists_normalized_moment_derivative : dist (w.A.map_105 P ((siegel_family_average ϖ R' fun v => siegel_family_of_pair_approximations (κ := κ) K v).Y B)) ((w.core P).exi_102 (ϖ⁻¹ • h_loc_1579)) ≤
      prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
    rw [← hlo_101, hXE, ← local_valuation_transfer_of_variable_family]
    exact hPs h7 E h_loc_13119
  have hc1 := h_le_7967 (ϖ⁻¹ • h_loc_1579) h_loc_8568
  have nor_101 : dist ((w.core P).exi_102 (mat_100 (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • h_loc_1579)))
      ((w.core P).exi_102 (mat_100 (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • h_loc_18786))) ≤ dist (ϖ⁻¹ • h_loc_1579) (ϖ⁻¹ • h_loc_18786) := by
    rw [(w.core P).coordinate_map_isometry.dist_eq]
    exact dist_local_mean_le h_loc_8568 h_loc_21210 _
  have hc3 : dist (ϖ⁻¹ • h_loc_1579) (ϖ⁻¹ • h_loc_18786) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 / 2 := by
    rw [dist_comm, h_loc_10909]
    exact h_loc_14835
  rw [eval_weighted_homogeneous_smul_1]
  have h_loc_16003 := dist_triangle (w.A.map_105 P ((invariant_family_of_indicator (κ := κ) ϖ R' K).Y B))
    ((w.core P).exi_102 (mat_100 (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • h_loc_1579)))
    ((w.core P).exi_102 (mat_100 (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • h_loc_18786)))
  have h0 := error_bound_nonneg sc 3
  linarith

end ExtendedRiemannHypothesis_1.Filter.ResidueMeasure_12
