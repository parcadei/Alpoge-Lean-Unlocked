module
public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.ExistsUniformPairApproximationBound_M60352
public import P.ProfileComparisonTransfer_M01917
public import P.ExistsUniformWeightPowerBound_M38826
public import P.SevenLeScale_M02033

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ResidueIntegration

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale}

private theorem integrable_on_div_of_support {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ μ, 0 ≤ f μ)
    (h1 : ∀ μ, f μ ≤ 1) {Y : ℝ} (hs : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < Y) :
    IntegrableOn (fun μ => f μ / μ) (Set.Ioi 0) := by
  have hg : Integrable ((Set.Ioo (1 : ℝ) Y).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).restrict
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (1 : ℝ) Y) =>
      (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine Integrable.mono' hg (hf.div measurable_id).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
  have hμ0 : (0 : ℝ) < μ := hμ
  by_cases h : f μ = 0
  · simp only [h, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (zero_lt_one.trans hx.1))) μ
  · rw [Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) Y from hs μ h), Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (h0 μ) hμ0.le), div_eq_mul_inv]
    calc f μ * μ⁻¹ ≤ 1 * μ⁻¹ := by gcongr; exact h1 μ
      _ = μ⁻¹ := one_mul _

private theorem integrable_tail_estimate (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (θ : ℝ≥0)
    (hi1 : ∀ m, IntegrableOn (fun μ => ((a m μ - θ : ℝ≥0) : ℝ) * (a m μ - θ : ℝ≥0) / μ) (Set.Ioi 0))
    (norm_inv_two_mul_i_le_one : ∀ m, IntegrableOn (fun μ => ((a m μ - θ : ℝ≥0) : ℝ) / μ) (Set.Ioi 0)) :
    profile_comparison n a (fun m μ => a m μ - θ) =
      profile_comparison n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) + θ * weight_family_integral n (fun m μ => a m μ - θ) := by
  unfold profile_comparison weight_family_integral
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul, ← integral_add (hi1 m) ((norm_inv_two_mul_i_le_one m).const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
  rcases le_total θ (a m μ) with h | h
  · simp only [NNReal.coe_sub h]
    ring
  · simp only [tsub_eq_zero_of_le h, NNReal.coe_zero]
    ring

private theorem threshold_error_decay {T N θ : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hN : N ≤ T ^ (1 / 2000 : ℝ))
    (h_ne_zero_1249 : 0 ≤ θ) (hθ : θ ≤ 1) :
    T ^ (-((1 / 3 : ℝ) ^ 1)) + 10 * T ^ (-((1 / 3 : ℝ) ^ 1)) * N + θ * (1 / T) ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have pol_110 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have adj_101 : (0 : ℝ) < T := lt_of_lt_of_le one_pos pol_110
  set s := T ^ (-(1 / 3 : ℝ) + 1 / 2000) with hs
  have hs0 : 0 ≤ s := by positivity
  have he1 : T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ s := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have he0 : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by positivity
  have heN : T ^ (-((1 / 3 : ℝ) ^ 1)) * N ≤ s := by
    have hN' : N ≤ T ^ (1 / 2000 : ℝ) := hN
    calc T ^ (-((1 / 3 : ℝ) ^ 1)) * N ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) * T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hN' he0
      _ = s := by rw [hs, ← Real.rpow_add adj_101]; norm_num
  have hinv : 1 / T ≤ s := by
    rw [hs, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_mem_1135 : θ * (1 / T) ≤ s := by
    have : 0 ≤ 1 / T := by positivity
    nlinarith
  have h12 : (12 : ℝ) ≤ T ^ (1 / 100 : ℝ) := by
    have h : (12 : ℝ) ^ (100 : ℝ) ≤ T := by
      rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      refine le_trans ?_ hT
      calc (12 : ℝ) ^ (100 : ℕ) ≤ (10 : ℝ) ^ (200 : ℕ) := by norm_num
        _ ≤ (10 : ℝ) ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    calc (12 : ℝ) = ((12 : ℝ) ^ (100 : ℝ)) ^ (1 / 100 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num), show (100 : ℝ) * (1 / 100) = 1 by norm_num, Real.rpow_one]
      _ ≤ T ^ (1 / 100 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
  have hfin : T ^ (1 / 100 : ℝ) * s ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
    rw [hs, ← Real.rpow_add adj_101]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  nlinarith

theorem log_modulus_integral_bound (hT : modular_divisibility_data_condition_1 sc) {θ : ℝ≥0} (hθ : θ ≤ 1) {q Q Q₂ : ℕ} [NeZero q] [NeZero Q] [NeZero Q₂]
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_le_3885 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) {a : ℕ → ℝ → ℝ≥0}
    (h_arg_127 : w.InvariantPairApproximation sc Q a) (h_arg_1653 : w.InvariantPairApproximation sc Q fun m μ => a m μ - θ) (h_arg_13036 : w.InvariantPairApproximation sc Q₂ a)
    {ζ : ResidueCellEstimate w sc q a} {h_arg_11793 : ResidueCellEstimate w sc q fun m μ => a m μ - θ} (hζ : ResidueMomentBounds ζ) (h_loc_11328 : ResidueMomentBounds h_arg_11793)
    {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) :
    profile_comparison sc.n (fun m μ => a m μ - θ) (fun m μ => a m μ - θ) - neg_mul_error_bound sc 2 ≤
      matrix_family_bilinear_form ((global_bound_of_projective_image θ ζ.toInv_100).Y X) (h_arg_11793.Y X) := by
  classical
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_6454 : 1 ≤ sc.Y := by linarith [sc.seven_le_scale]
  set ScaleDominates : ℝ := sc.T ^ (1 / 2000 : ℝ) with h_arg_11782
  have h_le_2509 : 1 ≤ ScaleDominates := Real.one_le_rpow pol_110 (by norm_num)
  have h_le_6100 : ScaleDominates ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_5749 : ScaleDominates ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_arg_11782, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
  have h_loc_3952 : ∀ {c : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc Q c), profile_comparison sc.n c c ≤ ScaleDominates ^ 2 := by
    intro c J
    have hs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
      ⟨(J.supp m μ h).1, lt_of_lt_of_le (J.supp m μ h).2 sc.lower_scale_le_height⟩
    rw [h_loc_5749]
    exact (profile_comparison_self_le_log J.concatenate_intervals.1 J.le_one h_le_6454 hs).trans hT.2.1
  have hga := h_loc_3952 h_arg_127
  have hgr := h_loc_3952 h_arg_1653
  have hle : Le (residue_shift_2 Q q) h_arg_127.toEquivariantApproximation.toInv_100 ζ.toInv_100 (neg_mul_error_bound sc 1) :=
    invariant_pair_scale_comparison (fun m μ => le_refl (a m μ)) h_arg_127 h_arg_127 hQ₂ h_le_3885 h_arg_13036 hζ hQ h_loc_21966 hT
  have hy : ∀ X : characteristic_locus → ZMod q, siegel_uniformization_1 X → isi_100 (ζ.toInv_100.Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X' hX'
    have h1 := (abs_le.mp (hζ.norm_sq_eq_step_sum X' hX')).2
    have hsq : (sc.T ^ (1 / 2 : ℝ)) ^ 2 = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
    have h_le_1927 : ScaleDominates ^ 2 ≤ sc.T - 1 := by
      rw [h_loc_5749]
      have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
        have h : (2 : ℝ) ^ (2 : ℝ) ≤ sc.T := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact le_trans (le_trans (by norm_num : ((2 : ℕ) : ℝ) ^ (2 : ℕ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
        calc (2 : ℝ) = ((2 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
          _ ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
      nlinarith
    have hinv : 1 / sc.T ≤ 1 := by rw [div_le_one adj_101]; exact pol_110
    have hn2 : isi_100 (ζ.toInv_100.Y X') ^ 2 ≤ (sc.T ^ (1 / 2 : ℝ)) ^ 2 := by
      show isi_100 (ζ.Y X') ^ 2 ≤ _
      rw [hsq]; linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hn2
  have hip := profile_comparison_transfer_1 hT h_le_2509 h_le_6100 hga hgr (id : ZMod q → ZMod q)
    (by simpa using FiniteIndexData.uniform_fibers_of_equiv (Equiv.refl (ZMod q))) h_arg_127 ζ.toInv_100 hy hle hQ h_loc_21966 h_arg_1653 h_loc_11328 hX
  obtain ⟨E, -, h_loc_16937⟩ := exists_independent_subset_rank_bound Unit hX.1
  obtain ⟨B, hB, -⟩ := siegel_uniformization_1.periodic_relation_of_coefficients hX h_loc_16937.symm
  have hfix : bou_100 X (ζ.Y X) := ζ.fix X hX
  have hfr : bou_100 X (h_arg_11793.Y X) := h_arg_11793.fix X hX
  have h_loc_11894 : (global_bound_of_projective_image θ ζ.toInv_100).Y X = filtration_level_condition_bounded_filtration_map X (ζ.Y X ⊞₂ θ • B.exi_106 w.A.toNormalizedMeasureAction) := signed_indicator_eq_and_abs hB hfix θ
  have h_loc_10773 := (closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters X).1 (box_cone_and_is_closed_of_bounded_parameters X).2 (ζ.Y X ⊞₂ θ • B.exi_106 w.A.toNormalizedMeasureAction)).2.2.1
    (h_arg_11793.Y X) hfr
  have height_bound_scaled_monomial := pairing_box_add_of_opposite (h_arg_11793.Y X) (ζ.Y X) (θ • B.exi_106 w.A.toNormalizedMeasureAction)
  have eval2_smul_of_is_homogeneous : matrix_family_bilinear_form (h_arg_11793.Y X) (θ • B.exi_106 w.A.toNormalizedMeasureAction) = θ * matrix_family_bilinear_form (h_arg_11793.Y X) (B.exi_106 w.A.toNormalizedMeasureAction) := by
    have h := bilinear_form_smul_invariant 1 θ (h_arg_11793.Y X) (B.exi_106 w.A.toNormalizedMeasureAction)
    rw [one_smul, NNReal.coe_one, one_mul] at h
    exact h
  have h_mem_1067 : B.power_series_evaluation_condition (h_arg_11793.Y X) := hfr.on hB.ge
  have h_le_267 := ((FilteredNilpotentGenerators.adj_100 (W := w.A.toNormalizedMeasureAction) B).filtration_split_iff _).1 (FilteredNilpotentGenerators.weighted_condition_of_power_series h_mem_1067)
  rw [hB.top] at h_le_267
  have h_loc_4946 := (abs_le.mp (h_loc_11328.of_siegel_uniformization X hX)).2
  have hs : ∀ m μ, ((a m μ - θ : ℝ≥0) : ℝ) ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(h_arg_1653.supp m μ (by exact_mod_cast h)).1, lt_of_lt_of_le (h_arg_1653.supp m μ (by exact_mod_cast h)).2 sc.lower_scale_le_height⟩
  have hmeas : ∀ m, Measurable fun μ => ((a m μ - θ : ℝ≥0) : ℝ) := fun m =>
    measurable_coe_nnreal_real.comp (h_arg_1653.concatenate_intervals.1 m)
  have h_le_3549 : ∀ m μ, ((a m μ - θ : ℝ≥0) : ℝ) ≤ 1 := fun m μ => by exact_mod_cast h_arg_1653.le_one m μ
  have local_valuation_transfer_of_variable_family := integrable_tail_estimate sc.n a θ
    (fun m => integrable_on_div_of_support ((hmeas m).mul (hmeas m)) (fun μ => by positivity)
      (fun μ => by nlinarith [h_le_3549 m μ, NNReal.coe_nonneg (a m μ - θ)])
      (fun μ h => hs m μ (by rintro h'; exact h (by rw [h', zero_mul]))))
    (fun m => integrable_on_div_of_support (hmeas m) (fun μ => by positivity) (h_le_3549 m) (hs m))
  have h_le_5931 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have h_ne_zero_1249 : (0 : ℝ) ≤ θ := θ.2
  have h_loc_18716 := threshold_error_decay hT.1 (le_refl ScaleDominates) h_ne_zero_1249 h_le_5931
  have h_le_2276 : (θ : ℝ) * matrix_family_bilinear_form (h_arg_11793.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) ≤
      θ * weight_family_integral sc.n (fun m μ => a m μ - θ) + θ * (1 / sc.T) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_1249
  have h_le_7363 : (θ : ℝ) * matrix_family_bilinear_form (h_arg_11793.Y X) (B.exi_106 w.A.toNormalizedMeasureAction) =
      -((θ : ℝ) * matrix_family_bilinear_form (h_arg_11793.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X)) := by
    linear_combination (θ : ℝ) * h_le_267
  have h_le_1689 : matrix_family_bilinear_form (ζ.Y X ⊞₂ θ • B.exi_106 w.A.toNormalizedMeasureAction) (h_arg_11793.Y X) ≤
      matrix_family_bilinear_form (filtration_level_condition_bounded_filtration_map X (ζ.Y X ⊞₂ θ • B.exi_106 w.A.toNormalizedMeasureAction)) (h_arg_11793.Y X) := h_loc_10773
  have h_loc_20412 : profile_comparison sc.n a (fun m μ => a m μ - θ) - neg_mul_error_bound sc 1 - 10 * neg_mul_error_bound sc 1 * ScaleDominates ≤
      matrix_family_bilinear_form (ζ.Y X) (h_arg_11793.Y X) := hip
  rw [h_loc_11894]
  have hc1 : matrix_family_bilinear_form (h_arg_11793.Y X) (ζ.Y X) = matrix_family_bilinear_form (ζ.Y X) (h_arg_11793.Y X) := matrix_family_pairing_comm _ _
  have nor_101 := matrix_family_pairing_comm (ζ.Y X ⊞₂ θ • B.exi_106 w.A.toNormalizedMeasureAction) (h_arg_11793.Y X)
  unfold neg_mul_error_bound at h_loc_20412 ⊢
  linarith

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ResidueIntegration
