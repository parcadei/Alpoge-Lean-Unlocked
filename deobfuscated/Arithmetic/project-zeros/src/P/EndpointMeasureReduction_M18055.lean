module

public import P.CubicSplittingHeightData_M17872
public import P.LocalExponentSumSubCorrection_M52190
public import P.SeparatedScaleBounds_M23067
public import P.RationalMatrixAlgebraConditions_M91135
public import P.PrimeEndpointReduction_M30025
public import P.EndpointShiftComparison_M61149
public import P.EventualGaloisScaleEstimate_M00865
public import P.ExistsLogScaleThreshold_M06367
public import P.InjectiveShiftEstimate_M41542
public import P.BoundedBasisOfLargeGap_M38190
public import P.ComparisonThresholdBound_M81644
public import P.AuxiliaryModulusEstimate_M50268
public import P.ExistsWeightApproximation_M67128
import P.PrimeWeightBoundOfUniformEstimate_M26905

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

set_option maxHeartbeats 800000 in
theorem endpoint_measure_reduction (hS : com_125.galois_field_measure_condition) : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : endpoint_order_condition Pl h_arg_11590 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {D R o ε S S₁ hle_112 : ℝ}
    (hH : CubicSplittingHeightData sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    RationalMatrixAlgebraConditions c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (e.skew_adjoint_of_hermitian_contraction a q α) ∧ Real.log (q α) ≤ z ∧ Real.log (e.skew_adjoint_of_hermitian_contraction a q α) ≤ z) →
    1 ≤ z → (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (m : ℝ) ≤ Θ → z ≤ Θ → R / Real.sqrt (Fintype.card σ : ℝ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    FiniteIndexData.SeparatedScaleBounds S S₁ hle_112 → hle_112 ≤ (sc.T)⁻¹ → R + 600 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → 0 ≤ D →
    D + endpoint_scale_bound sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 10 →
    Real.log S₁ ≤ Θ → 1 ≤ Fintype.card σ → (∀ v v', (a : ℤ) * (ν v - ν v') + 1 ≠ 0) →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.skew_adjoint_of_hermitian_contraction a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ s : RationalBoxApproximation w sc h η (root_certificate_family A f) q D R o ε,
      ∃ (wi : ℤ) (R' : ℕ), ParametricSpecializationBounds a ν Hn wi ∧
        (t : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) ≤ R' ∧
        (R' : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 6) ∧
        cartier_image_condition (e.inv_100 hH.inj wi t R' hH.val_111 s.y) (R + 600 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁)
          (D + endpoint_scale_bound sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S)
          (o + 50 * hle_112 + 10 / t) := by
  classical
  obtain ⟨tot_100, h_arg_10562⟩ := linear_form_valuation_bound.prime_endpoint_reduction hS
  obtain ⟨cN, h_arg_700⟩ := linear_form_valuation_bound.eventual_galois_scale_estimate hS
  obtain ⟨intermediate_field_matrix_condition_8, h_loc_19450⟩ := linear_form_valuation_bound.exists_uniform_node_constant
  obtain ⟨h_loc_11205, h_loc_20711⟩ := linear_form_valuation_bound.exists_log_scale_threshold intermediate_field_matrix_condition_8 tot_100 cN
  refine ⟨max (max tot_100 cN) (max h_loc_11205 1), ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_arg_11590 _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t D R o ε S S₁ hle_112
    hH h_le_4956 h_loc_10696 hSup h_le_2395 h_mem_2319 hfl coordinate_height_bound_one h_loc_5860 h_loc_10017 h_arg_13508 h_loc_5105 h_arg_11523 hr hδr hRS submodule_integrality hD0 h_mem_2232 h_arg_8680 hM1 ind_103 h_le_1001 h_le_1058 hε0 congruent_one_pow
    h_arg_12878 h_loc_16115 h_arg_11681 h_loc_2028 dedekind_valuation s
  set c := max (max tot_100 cN) (max h_loc_11205 1) with hc
  have h_loc_19548 : tot_100 ≤ c := le_trans (le_max_left _ _) (le_max_left _ _)
  have hle_103 : cN ≤ c := le_trans (le_max_right _ _) (le_max_left _ _)
  have hcU : h_loc_11205 ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc1 : 1 ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
  letI : Fintype h_arg_11590 := Fintype.ofInjective (fun i => e (Sum.inr i)) (e.injective.comp Sum.inr_injective)
  haveI : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hH.exists_small_power_specialization.1
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have pol_110 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h_loc_3903 : 100 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le adj_101]
    refine le_trans ?_ hT
    have h3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    calc Real.exp 100 = Real.exp 1 ^ 100 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ 100 := pow_le_pow_left₀ (Real.exp_pos 1).le h3 100
      _ ≤ 10 ^ 100 := pow_le_pow_left₀ (by norm_num) (by norm_num) 100
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h_le_5806 : 1 ≤ Θ := by linarith [h_le_4956.scaled_log_sq_le]
  have h_le_6305 : 1 ≤ sc.T ^ c := one_le_pow₀ pol_110
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ t := le_trans h_le_6305 h_loc_10696
  have exc_101 : (0 : ℝ) < t := by linarith
  have log_height_linear_family : 0 ≤ h := by linarith [h_le_4956.cubic_splitting_bound]
  have h_loc_8229 : lam = k * (t : ℝ) := hH.log_node_product_eq_sum
  have prime_measure_eq_4 : 3 ≤ k := hH.scale_pow_le_current_index_1
  have matrix_comparison_of_local_data : 0 < k := by omega
  have h_lt_382 : 16 * h ≤ k * (t : ℝ) := h_loc_8229 ▸ hH.scale_product_le_lambda
  have prime_bound_le : 0 ≤ hle_112 := le_trans (one_div_nonneg.2 (by linarith [hr.power_lower_bound])) hr.inv_scale_le
  have h_le_7570 : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le (by linarith [hr.power_lower_bound])]
    linarith [Real.exp_one_lt_d9, hr.power_lower_bound]
  have hS0 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.bound_refl])
  have height_cons_one_le_sum : (0 : ℕ) < k := matrix_comparison_of_local_data
  have h_loc_5617 : 1 ≤ Hn := by
    have h1 := hH.nodes ⟨0, height_cons_one_le_sum⟩
    have : (1 : ℝ) ≤ ν ⟨0, height_cons_one_le_sum⟩ := by exact_mod_cast h1.1
    linarith [h1.2]
  have h_le_7030 : 0 ≤ o₁ sc := by unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have h_le_1089 : o₁ sc ≤ 1 := by
    unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_le_one_of_one_le_of_nonpos pol_110 (neg_nonpos.2 (by positivity))
  have hA1 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.le_auxiliary_bound
  have hA2 : (A : ℝ) ≤ 1 := by exact_mod_cast hH.generated_subring_le
  have h_ne_zero_249 : 0 ≤ ∑ π, ((RootEnumerationCertificate.exists_refined_invariant_approximation (f (e.up π))).wt η m k₀ k₁ - (RootEnumerationCertificate.exists_refined_invariant_approximation (f (e.lo π))).wt η m k₀ k₁) := by
    refine Finset.sum_nonneg fun π _ => sub_nonneg.2 ?_
    unfold RootEnumerationCertificate.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun transfer_of_algebraic_independent_images _ => ?_
    have hd : 0 ≤ Real.exp ((transfer_of_algebraic_independent_images + 1) * η) - Real.exp (transfer_of_algebraic_independent_images * η) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith [hH.inv_sq_pos]))
    refine mul_le_mul_of_nonneg_right ?_ hd
    have mat_106 := (hH.energy_gap_le_perturbed_norm_sq π transfer_of_algebraic_independent_images).1
    by_cases h1 : j < f (e.lo π) transfer_of_algebraic_independent_images
    · have h2 : j < f (e.up π) transfer_of_algebraic_independent_images := lt_of_lt_of_le h1 mat_106
      simp [RootEnumerationCertificate.exists_refined_invariant_approximation, h1, h2]
    · simp [RootEnumerationCertificate.exists_refined_invariant_approximation, h1]
  have harnack_imaginary_part : 1 ≤ a := hH.val_111.1
  have h_le_6987 : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast harnack_imaginary_part)
  have h_le_4414 : 0 ≤ Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ := by positivity
  have h_loc_6968 : 0 ≤ endpoint_scale_bound sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t := by
    unfold endpoint_scale_bound
    refine add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) log_height_linear_family) h_ne_zero_249) h_le_6987) ?_
    have h_le_6593 : 0 ≤ lam := by rw [h_loc_8229]; positivity
    have : 0 ≤ Real.sqrt (k * lam * h * ϖ) := Real.sqrt_nonneg _
    have abv_100 : 0 ≤ sc.T ^ (-(1 / 300 : ℝ)) := by positivity
    have h_loc_18456 : 0 ≤ Θ ^ c := by positivity
    have h_loc_23530 : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hH.inv_sq_pos.le _
    have : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) :=
      mul_nonneg h_le_6593 (by positivity)
    positivity
  have h_le_3081 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) hS0
  have h_le_5246 : R ≤ S₁ / 2 := by linarith
  have h_le_1595 : D ≤ S / 10 ^ 10 := by linarith
  have hlo_118 : 0 ≤ R := by
    obtain ⟨X₁, -, -, hX₁, -⟩ := finsupp_dual_coordinate_relation (Box q) ∅
    obtain ⟨y', hy', -⟩ := s.rat X₁ hX₁
    exact Ari_102.PrimeLocalAnalysis.filtration_level_condition.nonneg_of_invariant_approximation hy'.range (Ari_102.PrimeLocalAnalysis.paired_integrals_unit _)
  have h_le_4393 : η ≤ 1 / 100 := by
    refine le_trans h_le_4956.scale_eq_4 ?_
    have : Θ ^ (-(c : ℝ)) ≤ Θ ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le h_le_5806 (by have h_loc_23523 : (1 : ℝ) ≤ c := (by exact_mod_cast hc1); linarith)
    rw [Real.rpow_neg_one] at this
    have : Θ⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith [h_le_4956.scaled_log_sq_le])
    linarith
  obtain ⟨X₀, -, -, h_le_5730, -⟩ := finsupp_dual_coordinate_relation (Box q) ∅
  obtain ⟨D', residue_pair_value_1, h_loc_5865, hcmp⟩ := h_arg_10562 c h_loc_19548 hH h_le_4956 h_loc_10696 hSup (fun α => (h_loc_16115 α).1) h_arg_11681 h_loc_2028 dedekind_valuation
    (fun α => (hfl α).2.1) h_arg_13508 h_loc_10017 h_arg_11523 s X₀ h_le_5730
  obtain ⟨b, R₀, hb1, h_mem_1178, h_loc_5993, h_loc_19021, h_arg_2299, hfin⟩ := h_loc_20711 c hcU (D := D) h_loc_3903 h_le_4956.scaled_log_sq_le h_le_4956.power_le_tensor_height h_le_4956.cubic_splitting_bound h_loc_10696
    hH.le_of_maximal_lie_bound h_lt_382 prime_measure_eq_4 hH.jet_submodule_le h_le_4956.log_bound_6 h_le_4956.scale_eq_4 hH.scale_power_mul_succ_le hH.abs_mul_symplectic_le hH.varpi_nonneg hH.varpi_sq_eq h_arg_12878 h_le_1001 h_le_1058 prime_bound_le hδr hε0 congruent_one_pow
    hM1 h_loc_5860 coordinate_height_bound_one h_arg_13508 h_loc_10017 hlo_118 h_loc_5105 h_le_7570 h_arg_8680 h_loc_5617 h_arg_11523 h_le_7030 h_le_1089 hA1 hA2 h_ne_zero_249 harnack_imaginary_part hH.truncated_coefficient_le
  have hR' : (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + o + 3 * hle_112) + 4 ≤ R₀ := by
    have ho' : o ≤ 1 := le_trans h_le_1058 (Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num))
    have prime_measure_eq_3 : hle_112 ≤ 1 / 10 := le_trans hδr (by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT))
    have hto : (t : ℝ) * (o + 3 * hle_112) ≤ (t : ℝ) * (13 / 10) := mul_le_mul_of_nonneg_left (by linarith) exc_101.le
    have key : (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + o + 3 * hle_112) + 4 =
        (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 5) + ((t : ℝ) * (o + 3 * hle_112) + 4 - 5 * t) := by
      ring
    have hlo_156 : (10 : ℝ) ≤ sc.T :=
      le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)) hT
    have h_loc_3078 : (10 : ℝ) ≤ t := le_trans (le_trans hlo_156 (le_self_pow₀ pol_110 (by omega))) h_loc_10696
    rw [key]
    linarith
  obtain ⟨dou_100, hz, h_loc_11918, hDz, h_lt_573, h_loc_11649⟩ := linear_form_valuation_bound.injective_shift_estimate e matrix_comparison_of_local_data hH.inj mem_base_of_mem_dvr_localizations hr (fun α => (hfl α).2.1) coordinate_height_bound_one submodule_integrality h_le_5246
    h_le_1595 s.rat hR' X₀ h_le_5730
  obtain ⟨h_loc_1054, complex_coordinates⟩ := h_arg_700 c hle_103 hH h_le_4956 h_loc_10696 hSup h_le_2395 h_mem_2319 hfl coordinate_height_bound_one h_loc_5860 h_loc_10017 h_arg_13508 h_loc_5105 h_arg_11523 hr hδr h_le_5246 submodule_integrality h_le_1595 h_arg_8680 hM1
    ind_103 h_le_1001 h_le_1058 hε0 congruent_one_pow h_loc_16115 h_arg_11681 h_loc_2028 dedekind_valuation s R₀ h_loc_5993 h_loc_19021 X₀ h_le_5730 dou_100 hz h_lt_573
  obtain ⟨continuous_matrix_eq, differential_eq, lift_compatibility_1, integral_extension_eq⟩ := linear_form_valuation_bound.endpoint_shift_comparison hH h_le_4393
  have valuation_condition_of_analytic_hypotheses : 2 ≤ k := by omega
  have h_loc_18408 : (5 : ℝ) ≤ R₀ := by
    have hX : 0 ≤ R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5 := by linarith [h_le_4414]
    have h1 : (1 : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) ≤
        (t : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) :=
      mul_le_mul_of_nonneg_right mem_base_of_mem_dvr_localizations hX
    linarith
  have h_loc_12370 : 1 ≤ R₀ := by
    have : (1 : ℝ) ≤ R₀ := by linarith
    exact_mod_cast this
  let F : AdicLiftingConditions.IntegralNodeData w.A k :=
    { E := bounded_ratio_data (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hH.inj) dou_100 R₀ hz h_loc_11918
        (Finset.univ.sup fun v => valued_linear_size (projective_point_matrix (ν v)))
        (fun v => Finset.le_sup (f := fun v => valued_linear_size (projective_point_matrix (ν v))) (Finset.mem_univ v))
      node := ν
      inj := hH.inj
      node_value_eq := fun _ => rfl
      local_pair_relation := R₀
      one_le_pair_relation := h_loc_12370
      r_eq_of_denominator_ne_zero := fun _ => rfl
      two_le := valuation_condition_of_analytic_hypotheses }
  have h_lt_49 : ∀ v, weighted_atlas_transform.matrix_coordinate_pair (F.E.g v) = ((ν v : ℚ), (1 : ℚ)) := by
    intro v
    show (-(cast_int_matrix ℚ (projective_point_matrix (ν v)) 0 1), cast_int_matrix ℚ (projective_point_matrix (ν v)) 0 0) = _
    rw [cast_int_matrix_apply, cast_int_matrix_apply]
    simp [projective_point_matrix]
  have h_loc_17627 : 2 ≤ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := by
    apply Nat.le_floor
    have h2 : ((2 : ℝ) ^ (100 : ℝ)) ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      have h4 : (2 : ℝ) ^ (100 : ℝ) = 2 ^ (100 : ℕ) := by norm_cast
      rw [h4]
      exact le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 100)
        (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 100 ≤ 5000)) hT)
    have h3 : ((2 : ℝ) ^ (100 : ℝ)) ^ (1 / 100 : ℝ) = 2 := by
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h3] at h2
    exact_mod_cast h2
  have h_loc_20242 : 0 ≤ linear_form_valuation_bound.prime_measure_error tot_100 Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T := by
    unfold linear_form_valuation_bound.prime_measure_error
    have h_ne_zero_1094 := hH.varpi_nonneg
    have a1 : 0 ≤ (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) * h * t * ϖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) log_height_linear_family) (NNReal.coe_nonneg t)) h_ne_zero_1094
    have a2 : 0 ≤ (Fintype.card σ : ℝ) * (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) := by positivity
    have a3 : 0 ≤ (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) ^ 2 * (t : ℝ) ^ 2 / sc.T := div_nonneg (by positivity) adj_101.le
    exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)) (by linarith [sq_nonneg h])
  have h_ne_zero_917 : 0 ≤ ((t : ℝ) * (o + 3 * hle_112) + 4 + t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
        Real.sqrt (linear_form_valuation_bound.prime_measure_error tot_100 Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) := by
    have h_ne_zero_1094 := hH.varpi_nonneg
    have evr_100 : 0 ≤ (t : ℝ) * (o + 3 * hle_112) := mul_nonneg exc_101.le (by linarith)
    have blm_100 : 0 ≤ (t : ℝ) * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) := by
      have := div_nonneg (by norm_num : (0 : ℝ) ≤ 20) adj_101.le
      exact mul_nonneg (mul_nonneg exc_101.le (by linarith)) (Real.sqrt_nonneg _)
    have def_100 : 0 ≤ Real.sqrt (linear_form_valuation_bound.prime_measure_error tot_100 Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hdist : ∀ v, dist (F.E.z v) (((⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ≥0))⁻¹ • D'.exi_107.exi_113 (weighted_atlas_transform.matrix_coordinate_pair (F.E.g v))) ≤ ((t : ℝ) * (o + 3 * hle_112) + 4 + t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
        Real.sqrt (linear_form_valuation_bound.prime_measure_error tot_100 Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) := by
    intro v
    rw [h_lt_49 v]
    have h0 := dist_triangle (dou_100 v) (t • (e.int_100 (ν v) s.y).Y X₀)
      (((⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ≥0))⁻¹ • D'.exi_107.exi_113 ((ν v : ℚ), (1 : ℚ)))
    have h1 := h_lt_573 v
    have h2 := hcmp v
    show dist (dou_100 v) _ ≤ _
    linarith
  have h_loc_1738 : 1 ≤ ⌈Hn⌉₊ := by
    have : (1 : ℝ) ≤ (⌈Hn⌉₊ : ℝ) := le_trans h_loc_5617 (Nat.le_ceil Hn)
    exact_mod_cast this
  have h_le_6435 : ∀ v, |F.node v| ≤ ((⌈Hn⌉₊ : ℕ) : ℤ) := by
    intro v
    have h1 := hH.nodes v
    have h2 : ((ν v : ℤ) : ℝ) ≤ ((⌈Hn⌉₊ : ℕ) : ℝ) := le_trans h1.2 (Nat.le_ceil Hn)
    show |ν v| ≤ _
    rw [abs_of_nonneg (by linarith [h1.1] : (0 : ℤ) ≤ ν v)]
    exact_mod_cast h2
  obtain ⟨stable_under_fiber_extension, hw⟩ := h_loc_19450 w.A w.d k F a ⌈Hn⌉₊ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ D' b (linear_form_valuation_bound.prime_measure_error tot_100 Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) ((t : ℝ) * (o + 3 * hle_112) + 4 + t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
        Real.sqrt (linear_form_valuation_bound.prime_measure_error tot_100 Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) / ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) harnack_imaginary_part h_loc_1738 h_le_6435
    (fun w' v => ind_103 w' v) h_loc_17627 hb1 (dvd_mul_of_dvd_right h_mem_1178 2) (fun v => by rw [h_lt_49 v]; exact residue_pair_value_1 v)
    h_ne_zero_917 h_loc_20242 hdist h_loc_5865
  have h_subset_119 := linear_form_valuation_bound.comparison_threshold_bound F (ϱ := (t : ℝ) * (Real.sqrt (BlockNormalForm.stage_measure_bound sc.n (root_window_weight h η (root_certificate_family A f))) + (ε + 2 * ϖ + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ))) h_loc_1054
  have h_loc_15195 : ∑ v, w.d.D (dou_100 v) ≤ k * t * (D + S₁ ^ 6 * Real.log S) := by
    calc ∑ v, w.d.D (dou_100 v) ≤ ∑ _v : Fin k, (t : ℝ) * (D + S₁ ^ 6 * Real.log S) :=
          Finset.sum_le_sum fun v _ => hDz v
      _ = k * t * (D + S₁ ^ 6 * Real.log S) := by simp [Finset.sum_const, Finset.card_univ]; ring
  have h_loc_13710 := hfin (∑ v, w.d.D (dou_100 v)) F.monodromy_comparison_condition (isi_100 (F.E.exi_107.exi_113 ((1 : ℚ), 0))) (BlockNormalForm.stage_measure_bound sc.n (root_window_weight h η (root_certificate_family A f))) (BlockNormalForm.stage_measure_bound sc.n (root_window_weight h η (endpoint_root_certificate e h η lam A f)))
    (S₁ ^ 6 * Real.log S) h_loc_15195 h_subset_119 (matrix_norm_nonneg _) (by rw [← h_loc_8229]; exact complex_coordinates) continuous_matrix_eq differential_eq lift_compatibility_1 (by rw [← h_loc_8229]; exact integral_extension_eq)
  have prime_condition_of_integral_matrix : (0 : ℝ) < k * t := mul_pos (by exact_mod_cast matrix_comparison_of_local_data) exc_101
  have h_loc_18223 : w.d.D (F.E.exi_113 (((F.field_range_le_of_ratios_generate a stable_under_fiber_extension).1 : ℚ), ((F.field_range_le_of_ratios_generate a stable_under_fiber_extension).2 : ℚ))) / (k * t) ≤
      D + S₁ ^ 6 * Real.log S + endpoint_scale_bound sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t := by
    refine le_trans ((div_le_div_iff_of_pos_right prime_condition_of_integral_matrix).2 hw) (le_trans h_loc_13710 (le_of_eq ?_))
    unfold endpoint_scale_bound
    rw [h_loc_8229]
    ring
  have hcop : IsCoprime ((a : ℤ) * ν stable_under_fiber_extension + 1) (a : ℤ) := ⟨1, -ν stable_under_fiber_extension, by ring⟩
  have h_loc_18022 : ∀ v, projective_point_matrix (ν v) 0 0 * ((a : ℤ) * ν stable_under_fiber_extension + 1) + projective_point_matrix (ν v) 0 1 * (a : ℤ) ≠ 0 := by
    intro v hc
    apply ind_103 stable_under_fiber_extension v
    simp [projective_point_matrix] at hc
    linear_combination hc
  have h_loc_15704 : (tra_117 hH.inj dou_100 R₀ hz).exi_107.exi_113 ((((a : ℤ) * ν stable_under_fiber_extension + 1 : ℤ) : ℚ), ((a : ℤ) : ℚ)) =
      F.E.exi_113 (((F.field_range_le_of_ratios_generate a stable_under_fiber_extension).1 : ℚ), ((F.field_range_le_of_ratios_generate a stable_under_fiber_extension).2 : ℚ)) :=
    weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion _ (coprime_pair_unimodular_family (exists_factorial_unit_threshold_of_std := fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v))
      (pairwise_projective_cross_products_ne_1 hH.inj) (p := ((a : ℤ) * ν stable_under_fiber_extension + 1, (a : ℤ))) hcop h_loc_18022 dou_100 R₀ hz)
  have h_le_822 : lattice_point_condition ν ((a : ℤ) * ν stable_under_fiber_extension + 1, (a : ℤ)) := by
    refine ⟨Int.isCoprime_iff_gcd_eq_one.mp hcop, fun v hc => ind_103 stable_under_fiber_extension v ?_⟩
    dsimp only at hc
    linear_combination hc
  have h_mem_873 := h_loc_11649 ((a : ℤ) * ν stable_under_fiber_extension + 1, (a : ℤ)) h_le_822
  have h_le_7125 : cartier_image_condition (has_100 hH.inj ((a : ℤ) * ν stable_under_fiber_extension + 1, (a : ℤ)) t R₀ fun v => e.int_100 (ν v) s.y)
      (R + 300 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁)
      (D + S₁ ^ 6 * Real.log S + endpoint_scale_bound sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t) (o + 3 * hle_112 + 10 / t) :=
    cartier_image_condition_mono h_mem_873 (by linarith [h_arg_2299])
      ((congrArg (fun x => w.d.D x / ((k : ℝ) * t)) h_loc_15704).trans_le h_loc_18223) le_rfl
  have filtered_interpolant := linear_form_valuation_bound.auxiliary_modulus_estimate e hH.val_111 hH.truncated_coefficient_le hH.inj (ν stable_under_fiber_extension) hr (fun α => (hfl α).2.2) coordinate_height_bound_one submodule_integrality hM1
    (by linarith [hRS, hr.power_lower_bound]) (by linarith [h_mem_2232, h_le_3081, hr.bound_refl]) h_le_7125
  refine ⟨ν stable_under_fiber_extension, R₀, ⟨by linarith [(hH.nodes stable_under_fiber_extension).1], (hH.nodes stable_under_fiber_extension).2, fun v => ind_103 stable_under_fiber_extension v⟩, h_loc_5993, h_loc_19021, ?_⟩
  exact cartier_image_condition_mono filtered_interpolant (by linarith) (by linarith [h_le_3081]) (by linarith [prime_bound_le])

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
