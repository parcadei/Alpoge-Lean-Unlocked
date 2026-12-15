module

public import P.UltrascaleModularBounds_M00699
public import P.EventuallyScaleStepBound_M67811
public import P.CombineResidueCoordinatesBijective_M07971
public import P.ExistsUniformFamilyConstants_M97561
public import P.ResidueConditionMono_M52460

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

set_option maxHeartbeats 800000 in
theorem exists_galois_family_constants (hH : galois_field_measure_condition) : ∃ h_arg_3977 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ, ∀ {B x h_arg_11094 Θ : ℝ} {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → RootEnumerationCertificate} {m : ℕ} {f : σ → ℕ} {D R o ε : ℝ} (N : ℕ),
    1 ≤ x → ScaleStepHypotheses ce c C₀ B x h_arg_11094 Θ sc h η (Fintype.card σ) →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n →
    (∀ α, (f α : ℝ) * Real.log 2 ≤ h_arg_11094) → 0 ≤ ε → ε ≤ 1 → (∀ α, (P α).AffineRelationSystem m 0 (matrix_sequence_bound_1.integer_scale η)) →
    (∀ α, 5 * sc.n ≤ f α) → Θ ^ 2 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (100 * Real.log sc.T) ^ 2 ≤ sc.n →
    RationalBoxApproximation w sc h η P (fun α => 2 ^ f α) D R o ε →
    Nonempty (RationalBoxApproximation w sc h η (fun p : Fin N × σ => P p.2) (fun p : Fin N × σ => 2 ^ f p.2) (N * D + h)
      (sc.n * Real.sqrt (N * Fintype.card σ)) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (ε + η)) := by
  obtain ⟨cm, SurjectiveParabolicLieEndomorphism⟩ := ScaledFiltrationCompatibility.exists_uniform_modular_bound
  obtain ⟨h_arg_12463, C₁, PeriodGrowthBounds, -, Hn⟩ := exists_uniform_family_constants hH
  obtain ⟨h_arg_14243, C₂, finite_place_sum⟩ := eventually_scale_step_bound hH
  obtain ⟨h_arg_10857, transform_lift_condition_1⟩ := ultrascale_modular_bounds (cm + 200)
  refine ⟨max h_arg_12463 (max h_arg_14243 h_arg_10857), max C₁ (max C₂ (cm + 200)), 1, le_rfl, fun ce hce => ?_⟩
  obtain ⟨c₁, h_loc_12894⟩ := Hn ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, h_arg_206⟩ := finite_place_sum ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, h_arg_9264⟩ := transform_lift_condition_1 ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max (max c₁ c₂) (max c₃ (cm + 201)), ?_⟩
  intro B x h_arg_11094 Θ w sc h η σ _ _ _ P m f D R o ε N hx hS hlo_118 h_loc_5105 hD0 h_loc_17854 h_le_1001 h_le_8337 hmn hf hε0 congruent_one_pow hP pairing_neg_left h_le_7624 h_loc_17465
    h_le_4045 s
  have hc1 : c₁ ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_left c₁ c₂).trans (le_max_left _ _)
  have nor_101 : c₂ ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_right c₁ c₂).trans (le_max_left _ _)
  have hc3 : c₃ ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_left c₃ _).trans (le_max_right _ _)
  have hlo_110 : cm + 201 ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_right c₃ _).trans (le_max_right _ _)
  have integral_finset : C₁ ≤ max C₁ (max C₂ (cm + 200)) := le_max_left _ _
  have finite_group_eq : C₂ ≤ max C₁ (max C₂ (cm + 200)) := (le_max_left _ _).trans (le_max_right _ _)
  have matrix_geometry_identity : cm + 200 ≤ max C₁ (max C₂ (cm + 200)) := (le_max_right _ _).trans (le_max_right _ _)
  have hSn := ScaleStepHypotheses.mono hx hc1 integral_finset le_rfl hS
  have h_mem_2445 := ScaleStepHypotheses.mono hx nor_101 finite_group_eq le_rfl hS
  have h_finite_53 := ScaleStepHypotheses.mono hx hc3 matrix_geometry_identity le_rfl hS
  obtain ⟨exists_small_power_specialization, he, -, -, -, env, rat, hlo_101, theta_pow_le_scale_1, h_loc_2794⟩ := h_arg_9264 hx h_finite_53
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_lt_325 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_le_2457 : Real.log sc.T ≤ h_arg_11094 := env.scaled_log_sq_le
  have h_loc_7234 : (100 : ℝ) ≤ Θ := hS.step.ge
  have h_loc_7677 : (100 : ℝ) ≤ h_arg_11094 := hS.hundred_le
  have h_le_881 : h_arg_11094 ≤ Θ := hS.theta_lower_bound
  have h_loc_20499 : (Fintype.card σ : ℝ) ≤ Θ := hS.step.names
  have hn2 : 2 ≤ sc.n := hS.step.measure_eq_of_bound
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_loc_22993 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le pol_110 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
  have h_le_1310 : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le pol_110 (show (1 / 2000 : ℝ) ≤ 1 by norm_num)
  have hV : Θ ^ (cm + 200) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    theta_pow_le_scale_1.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))
  have h_mem_1980 : Θ ^ (cm + 200) ≤ sc.T := hV.trans h_loc_22993
  have h_le_7845 : Θ ^ 6 ≤ Θ ^ (cm + 200) := pow_le_pow_right₀ h_le_5806 (by omega)
  have h_le_1350 : Θ ^ 2 ≤ Θ ^ (cm + 200) := pow_le_pow_right₀ h_le_5806 (by omega)
  have h_le_5903 : 2 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ Θ) (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have hlo_156 : (10 : ℝ) ^ 10 * Θ ≤ Θ ^ 6 := by
    have h5 : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) h_loc_7234 5
    have abv_100 := mul_le_mul_of_nonneg_right h5 (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have h_loc_15676 : ((cm : ℝ) + 130) * Θ ≤ Θ ^ (cm + 200) := by
    have h1 : ((cm + 130 : ℕ) : ℝ) < (2 : ℝ) ^ (cm + 130) := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ (cm + 130) ≤ Θ ^ (cm + 130) := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h3 : Θ ^ (cm + 130) * Θ ≤ Θ ^ (cm + 200) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ h_le_5806 (by omega)
    push_cast at h1
    have h4 := mul_le_mul_of_nonneg_right (h1.le.trans h2) (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have hV4 : 4 * Θ ^ (cm + 200) ≤ sc.T := by
    have h1 : Θ ^ (cm + 200 + 1) ≤ Θ ^ (max (max c₁ c₂) (max c₃ (cm + 201))) := pow_le_pow_right₀ h_le_5806 hlo_110
    have h2 := hS.step.pow_le
    rw [pow_succ] at h1
    have h3 := mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ Θ) (by positivity : (0 : ℝ) ≤ Θ ^ (cm + 200))
    linarith
  have dedekind_valuation : ((cm : ℝ) + 100) * h_arg_11094 + 30 * Real.log sc.T ≤ Θ ^ (cm + 200) := by
    have := mul_le_mul_of_nonneg_left h_le_881 (by positivity : (0 : ℝ) ≤ (cm : ℝ) + 130)
    linarith
  obtain ⟨sup, bounded_integral_weighted_coeff⟩ := h_arg_206 (w := w) (U := ((cm : ℝ) + 100) * h_arg_11094 + 30 * Real.log sc.T) hx h_mem_2445 hmn (by linarith)
  have hlq : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) = f α * Real.log 2 := fun α => by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have h_loc_22856 : ∀ α, 5 * (sc.n : ℝ) * Real.log 2 ≤ Real.log ((2 ^ f α : ℕ) : ℝ) := fun α => by
    rw [hlq]
    have : (5 * sc.n : ℝ) ≤ f α := by exact_mod_cast pairing_neg_left α
    exact mul_le_mul_of_nonneg_right this (Real.log_nonneg (by norm_num))
  have hqz : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) ≤ h_arg_11094 := fun α => by rw [hlq]; exact hf α
  have h_le_6669 : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) ≤ Θ := fun α => (hqz α).trans h_le_881
  have h_loc_18126 : (Fintype.card σ : ℝ) * h_arg_11094 ≤ Θ ^ 2 := by
    have := mul_le_mul h_loc_20499 h_le_881 (by linarith) (by linarith)
    linarith
  have h_loc_10208 : (Fintype.card σ : ℝ) * h_arg_11094 ≤ sc.T ^ (1 / 1000 : ℝ) := h_loc_18126.trans (h_le_1350.trans hV)
  have h_loc_10516 : sc.T ≤ sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left pol_110 adj_101.le
    linarith
  have matrix_comparison_of_local_data : (10 : ℝ) ^ 10 * Θ ≤ sc.T := hlo_156.trans (h_le_7845.trans h_mem_1980)
  have log_height_linear_family : 0 < h := lt_of_lt_of_le (pow_pos adj_101 _) h_loc_2794
  have h_mem_2232 : D ≤ h * sc.T ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (matrix_comparison_of_local_data.trans h_loc_10516) log_height_linear_family.le
    have := mul_le_mul_of_nonneg_right h_loc_17854 (by norm_num : (0 : ℝ) ≤ 10 ^ 10)
    linarith
  have log_size_le : (N : ℝ) ≤ sc.T := h_loc_17465.trans h_le_1310
  have h_le_7165 : N * D ≤ h * sc.T ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul log_size_le h_loc_17854 hD0 adj_101.le
    have h2 := mul_le_mul_of_nonneg_left matrix_comparison_of_local_data (mul_nonneg adj_101.le log_height_linear_family.le)
    have h3 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 10 ^ 10)
    linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have commute_adjoin_of_commute_pow : 0 ≤ (cm : ℝ) * h_arg_11094 := by positivity
  have h_loc_3687 := mul_le_mul_of_nonneg_left h_le_2457 (Nat.cast_nonneg cm : (0 : ℝ) ≤ cm)
  have h_loc_24771 : (sc.n : ℝ) * Real.log sc.Y ≤ h_arg_11094 := hS.log_growth_bound_1
  have h_le_5811 : R ^ 2 ≤ N := (pow_le_pow_left₀ hlo_118 h_loc_5105 2).trans h_le_7624
  have hσ1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hb1 : 1 ≤ Real.sqrt (Fintype.card σ) := Real.one_le_sqrt.mpr hσ1
  have h_loc_14326 : 1 ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) + o := by
    have := one_le_mul_of_one_le_of_one_le (by linarith [Real.sqrt_nonneg (sc.n : ℝ)] :
      (1 : ℝ) ≤ Real.sqrt sc.n + ε + 1) hb1
    linarith
  have h_loc_6445 := h_loc_12894 (q := fun α => 2 ^ f α) hx hSn hmn hP h_le_6669 h_le_1001 h_le_8337 hε0 s
  have lie_bracket_eq_zero_of_ne : sc.e ≤ (sc.T ^ cm)⁻¹ := he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega)))
  obtain ⟨s', -, -⟩ := SurjectiveParabolicLieEndomorphism (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := 0) (k₁ := matrix_sequence_bound_1.integer_scale η)
    (lo := 3 * sc.n * Real.log sc.Y) (U := ((cm : ℝ) + 100) * h_arg_11094) (zc := 5 * sc.n * Real.log 2) (z := h_arg_11094)
    (σ := σ) (P := P) (q := fun α => 2 ^ f α) (D := D) (R := R) (o := o) (ε := ε) (S := h * sc.T ^ 2)
    (S₁ := sc.T) (hle_112 := sc.T⁻¹) N (ν := (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ)) exists_small_power_specialization lie_bracket_eq_zero_of_ne sup hP h_loc_22856
    hqz (by linarith) h_loc_10208 rat (by linarith) (h_loc_10208.trans h_loc_22993) h_mem_2232
    (fun α => by have := hqz α; linarith) (by linarith) bounded_integral_weighted_coeff (by linarith) (by exact_mod_cast hN1) log_size_le
    h_le_7165 h_le_5811 h_loc_14326 (by exact_mod_cast hσ1) s h_loc_6445
  have h_le_6265 : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    rw [show h * sc.T ^ 2 = (h * sc.T) * sc.T by ring, Real.log_mul (by positivity) adj_101.ne']
    linarith [hS.hT]
  have hD' : N * D + sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ N * D + h := by
    have abv_100 : sc.T ^ 6 ≤ sc.T ^ (cm + 200) := pow_le_pow_right₀ pol_110 (by omega)
    have h7 : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 5 * sc.T :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h_loc_9582 : sc.T ^ 5 * sc.T = sc.T ^ 6 := by ring
    linarith
  have h_le_6554 : o ≤ 1 := h_le_8337.trans (Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num))
  have hR' : 10 * Real.sqrt N * ((Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) + o + 1) *
      Real.log sc.T ≤ sc.n * Real.sqrt (N * Fintype.card σ) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg N)]
    have h_loc_7974 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hn2
    have polynomial_differentiation : Real.sqrt sc.n ^ 2 = sc.n := Real.sq_sqrt (by positivity)
    have ha0 : 0 ≤ Real.sqrt sc.n := Real.sqrt_nonneg _
    have harnack_imaginary_part : 1 ≤ Real.sqrt sc.n := Real.one_le_sqrt.mpr (by linarith)
    have h_ne_zero_72 : 100 * Real.log sc.T ≤ Real.sqrt sc.n := (le_abs_self _).trans (Real.abs_le_sqrt h_le_4045)
    have analytic_polynomial_condition_of_special_linear : 0 ≤ Real.sqrt (Fintype.card σ) := Real.sqrt_nonneg _
    have lie_103 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
    have h_le_5051 := mul_le_mul_of_nonneg_right congruent_one_pow analytic_polynomial_condition_of_special_linear
    have h_loc_16993 : (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) + o + 1 ≤
        (Real.sqrt sc.n + 4) * Real.sqrt (Fintype.card σ) := by linarith
    have val_151 := mul_le_mul_of_nonneg_left h_ne_zero_72 ha0
    have valuation_condition_of_analytic_hypotheses := mul_le_mul_of_nonneg_left harnack_imaginary_part ha0
    have hlo_102 : 10 * (Real.sqrt sc.n + 4) * Real.log sc.T ≤ sc.n := by linarith
    have h1 := mul_le_mul_of_nonneg_right h_loc_16993 h_lt_325
    have h2 := mul_le_mul_of_nonneg_left hlo_102 analytic_polynomial_condition_of_special_linear
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 10)) lie_103
    have h4 := mul_le_mul_of_nonneg_left h2 lie_103
    linarith
  have ho' : Real.sqrt N * o + 1 / sc.T ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) := by
    have : 1 / sc.T ≤ sc.T ^ (-(9 / 10 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    linarith
  have hε' : ε + ScaledFiltrationCompatibility.o₁ sc ≤ ε + η := by
    have h_loc_15699 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by
      unfold prime_power_residue_family_condition.neg_mul_error_bound
      exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    have h0 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
    have h1 : (1 : ℝ) ≤ Θ ^ (cm + 200) := one_le_pow₀ h_le_5806
    have h2 := mul_le_mul_of_nonneg_right h1 h0
    unfold ScaledFiltrationCompatibility.o₁
    linarith
  obtain ⟨s'', -⟩ := RationalBoxApproximation.mono hD' hR' ho' hε' s'
  exact ⟨s''⟩

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1
