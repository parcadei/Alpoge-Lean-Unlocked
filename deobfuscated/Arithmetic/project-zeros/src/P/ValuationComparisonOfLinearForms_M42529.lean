module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.NumberFieldApproximationData_M04769
public import P.AdjointInvariantProjector_M93831
public import P.FiniteBallEstimate_M71805
public import P.NegMulErrorBound_M48366

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteScaleEstimates

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition

open Classical

structure UltrascaleStepBounds (ce c : ℕ) (Θ B x : ℝ) (sc : RationalUltrascale) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] (M N e : ℕ)
    (P : τ → RootEnumerationCertificate) (E : τ → ℕ) (U : ℝ) : Prop where
  exists_normal_closure_valuations : FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h
  n_eq : sc.n = n
  step : UltrascaleParameterBounds c Θ sc h η M
  nonempty : Nonempty τ
  card_le : (Fintype.card τ : ℝ) ≤ 2 * Θ
  eight_le_level : Θ ^ 25 ≤ N
  period_index_le_exp : (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ)
  nat_abs_le_level_bound : (m : ℝ) ≤ n
  affine_relations : ∀ α, (P α).AffineRelationSystem m 0 (integer_scale η)
  error_le_of_box_approximation : ∀ α, E α ≤ e
  growth_le_two_pow : ∀ α, sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ E α
  mul_log_two_le : e * Real.log 2 ≤ Θ
  eta_le_inv_log_cube : η ≤ (e * Real.log 2) ^ (-3 : ℝ)
  log_growth_le : c * Real.log (h * sc.T) ≤ n
  hundred_le_u_of_scale_separation : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U

namespace FiniteCardinality_4

theorem ultrascale_lower_bounds_2 (sc : RationalUltrascale) : (7 : ℝ) ≤ sc.Y ∧ 1 ≤ Real.log sc.Y := by
  have hY : (7 : ℝ) ≤ sc.Y := by
    obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty := by
      by_contra eva_108
      rw [Finset.not_nonempty_iff_eq_empty] at eva_108
      have h1 := sc.ω.sum_fiber_eq_sum_sigma
      rw [eva_108, Finset.sum_empty] at h1
      norm_num at h1
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast sc.ω.seven_le_mem P₀ hP₀
    exact h7.trans (sc.exists_computable_growth_exponent P₀ hP₀).2
  refine ⟨hY, ?_⟩
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem exists_dyadic_between {X : ℝ} (hX : 1 ≤ X) : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 2 * X := by
  have hex : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt X (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases hk : Nat.find hex with _ | j
  · rw [pow_zero]
    linarith
  · have hlt : (2 : ℝ) ^ j < X := not_le.mp (Nat.find_min hex (by omega))
    rw [pow_succ]
    linarith

theorem finite_ball_admissible_scale_and_beta_bounds {h η Θ : ℝ} (hh : 0 < h) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 50) (hΘ : 100 ≤ Θ) (h_le_8739 : η⁻¹ ≤ Θ) :
    (FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (integer_scale η)).β = h ∧
      ((FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (integer_scale η)).K : ℝ) ≤ Θ ∧
      Real.exp ((FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (integer_scale η)).K * (FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (integer_scale η)).η)
        ≤ 2 := by
  set g := FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (integer_scale η) with hg
  have hβ : g.β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have h_le_3975 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have h_le_306 : Real.log 1.8 ≤ 0.8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.8)
    linarith
  have h_ne_zero_38 : (0 : ℤ) ≤ integer_scale η - 0 := by
    rw [sub_zero]
    exact Int.ceil_nonneg (div_nonneg h_le_3975.le hη.le)
  have hne_109 : ((g.K : ℕ) : ℤ) = integer_scale η := by
    show (((integer_scale η - 0).toNat : ℕ) : ℤ) = _
    rw [Int.toNat_of_nonneg h_ne_zero_38, sub_zero]
  have h_loc_5254 : (g.K : ℝ) = ((integer_scale η : ℤ) : ℝ) := by
    have h2 : ((g.K : ℕ) : ℝ) = (((g.K : ℕ) : ℤ) : ℝ) := by norm_cast
    rw [h2, hne_109]
  have hK1 : (g.K : ℝ) ≤ Real.log 1.8 / η + 1 := by
    rw [h_loc_5254]
    exact (Int.ceil_lt_add_one _).le
  have h_loc_12435 : (g.K : ℝ) * η ≤ Real.log 1.8 + η := by
    have := mul_le_mul_of_nonneg_right hK1 hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    exact this
  have h_loc_14572 : (g.K : ℝ) ≤ Θ := by
    have h1 : Real.log 1.8 / η = Real.log 1.8 * η⁻¹ := div_eq_mul_inv _ _
    have h2 := mul_le_mul h_le_306 h_le_8739 (inv_nonneg.2 hη.le) (by norm_num)
    linarith
  have h_le_3112 : Real.exp (1 / 50) ≤ 10 / 9 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := 1 / 50) (by rw [abs_of_pos (by norm_num)]; norm_num)
    linarith [(abs_le.1 h1).2]
  refine ⟨hβ, h_loc_14572, ?_⟩
  show Real.exp ((g.K : ℝ) * η) ≤ 2
  have h1 : Real.exp ((g.K : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.2 h_loc_12435
  rw [Real.exp_add, Real.exp_log (by norm_num)] at h1
  have h2 : Real.exp η ≤ Real.exp (1 / 50) := Real.exp_le_exp.2 complex_coordinates
  linarith

theorem exists_small_power_specialization {ce c : ℕ} {Θ B x : ℝ} {sc : RationalUltrascale} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → RootEnumerationCertificate} {E : τ → ℕ} {U : ℝ} (hce : 20 ≤ ce) (hc : 2500 ≤ c)
    (H : UltrascaleStepBounds ce c Θ B x sc h η n m τ M N e P E U) : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have ten_101 : Θ ^ c ≤ sc.T := H.step.pow_le
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
    rw [h1]
    have h2 : ((10 : ℝ) ^ 2) ^ 2500 ≤ Θ ^ 2500 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 2500
    exact h2.trans ((pow_le_pow_right₀ h_le_5806 hc).trans ten_101)
  · have h1 : Θ ^ (1000 : ℕ) ≤ sc.T := (pow_le_pow_right₀ h_le_5806 (by omega)).trans ten_101
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact H.step.log_growth_bound_1.trans h2
  · rw [H.exists_normal_closure_valuations.eval_fderiv_eq_sum, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 hce)

theorem mid {c₀ ce c : ℕ} {Θ B x : ℝ} {sc : RationalUltrascale} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → RootEnumerationCertificate} {E : τ → ℕ} {U : ℝ} (hh : 0 < h) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 50) (hce : c₀ ≤ ce)
    (hc : 2 * c₀ + 3000 ≤ c) (H : UltrascaleStepBounds ce c Θ B x sc h η n m τ M N e P E U) :
    ExtendedRiemannHypothesis_1.AdjointInvariantProjector c₀ sc (FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (integer_scale η)) (2 * Θ) (e * Real.log 2) := by
  have hcc : c₀ ≤ c := by omega
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have theta_pow_le_scale_1 : Θ ≤ sc.T := le_trans (le_self_pow₀ h_le_5806 (by omega)) H.step.pow_le
  have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110).trans H.exists_normal_closure_valuations.scale_pow_le_2
  have h_loc_16353 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  obtain ⟨hβ, h_loc_14572, h_le_5467⟩ := finite_ball_admissible_scale_and_beta_bounds hh hη complex_coordinates hΘ H.step.eta
  set g := FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (integer_scale η) with hg
  have h_cont_120 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c₀)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 hcc)
  have h_loc_2028 : FiniteMeasureScaleBounds c₀ sc g := by
    show (_ ∧ _) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨⟨?_, ?_⟩, h_loc_14572.trans theta_pow_le_scale_1, h_le_5467.trans (by linarith [sc.hundred_le_thirtieth_power]), ?_, ?_, ?_, H.exists_normal_closure_valuations.valuation_identity,
      fun Q hQ => ⟨(H.exists_normal_closure_valuations.thin Q hQ).1, (H.exists_normal_closure_valuations.thin Q hQ).2.trans ?_⟩, H.exists_normal_closure_valuations.scale_bounds_1⟩
    · rw [H.exists_normal_closure_valuations.eval_fderiv_eq_sum]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 hce)
    · rw [hβ]
      exact H.exists_normal_closure_valuations.prime_estimate_identity
    · rw [hβ]
      exact (pow_le_pow_right₀ pol_110 hcc).trans H.exists_normal_closure_valuations.scale_pow_le_2
    · rw [hβ]
      exact (pow_le_pow_right₀ h_loc_16353 hcc).trans H.exists_normal_closure_valuations.lower_scale_ge
    · rw [hβ]
      exact (pow_le_pow_right₀ h_loc_16353 hcc).trans H.exists_normal_closure_valuations.bound_trans_eq
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  obtain ⟨h_lt_228, h_loc_3706⟩ := ultrascale_lower_bounds_2 sc
  have h_mem_1528 : 0 < sc.Y := by linarith
  have h_loc_3903 : 1 ≤ Real.log (h * sc.T) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    have : (100 : ℝ) ≤ h * sc.T := by nlinarith [sc.hundred_le_thirtieth_power]
    linarith
  obtain ⟨α₀⟩ := H.nonempty
  have hz : 3 * sc.n * Real.log sc.Y + c * Real.log (h * sc.T) ≤ e * Real.log 2 := by
    have h1 := H.growth_le_two_pow α₀
    have h2 : (2 : ℝ) ^ E α₀ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) (H.error_le_of_box_approximation α₀)
    have h3 := Real.log_le_log (mul_pos (pow_pos h_mem_1528 _) (pow_pos (by linarith) _)) (h1.trans h2)
    rw [Real.log_mul (pow_pos h_mem_1528 _).ne' (pow_pos (by linarith) _).ne', Real.log_pow, Real.log_pow,
      Real.log_pow] at h3
    push_cast at h3
    linarith
  have h_le_7788 : (100 : ℝ) ≤ c * Real.log (h * sc.T) := by
    have : (3000 : ℝ) ≤ c := by exact_mod_cast (show 3000 ≤ c by omega)
    nlinarith
  have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have h_loc_24771 : (sc.n : ℝ) ≤ sc.n * Real.log sc.Y := by nlinarith
  have h_le_5903 : 2 * Θ ≤ Θ ^ 2 := by nlinarith
  refine ⟨h_loc_2028, by nlinarith, H.mul_log_two_le.trans (by linarith), ?_, by nlinarith, by nlinarith, by linarith, h_le_5467,
    ?_, ?_⟩
  · calc (2 * Θ) ^ c₀ ≤ (Θ ^ 2) ^ c₀ := pow_le_pow_left₀ (by linarith) h_le_5903 c₀
      _ = Θ ^ (2 * c₀) := by rw [← pow_mul]
      _ ≤ Θ ^ c := pow_le_pow_right₀ h_le_5806 (by omega)
      _ ≤ sc.T := H.step.pow_le
  · show η ≤ ((e * Real.log 2) ^ 3)⁻¹
    have h1 := H.eta_le_inv_log_cube
    have h_loc_8439 : (0 : ℝ) ≤ e * Real.log 2 := by nlinarith
    rwa [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg h_loc_8439, Real.rpow_natCast] at h1
  · rw [hβ]
    exact (pow_le_pow_right₀ h_loc_16353 hcc).trans H.exists_normal_closure_valuations.bound_eq_trans

theorem valuation_comparison_of_linear_forms {c₀ ce c : ℕ} {Θ B x : ℝ} {sc : RationalUltrascale} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → RootEnumerationCertificate} {E : τ → ℕ} {U : ℝ} (hh : 0 < h) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 50)
    (hc : 2 * c₀ + 3000 ≤ c) (H : UltrascaleStepBounds ce c Θ B x sc h η n m τ M N e P E U) :
    ∃ Ω : τ → ℕ, ExtendedRiemannHypothesis_1.Frame c₀ sc (FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (integer_scale η)) (2 * Θ) (e * Real.log 2) N
      (fun α => (P α).concatenate_intervals h η) (fun α => 2 ^ E α) Ω := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110).trans H.exists_normal_closure_valuations.scale_pow_le_2
  have h_loc_16353 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have h_le_3076 : sc.T ≤ h * sc.T := by nlinarith
  obtain ⟨h_lt_228, -⟩ := ultrascale_lower_bounds_2 sc
  have h_le_6454 : (1 : ℝ) ≤ sc.Y := by linarith
  have hβ : (FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (integer_scale η)).β = h := (finite_ball_admissible_scale_and_beta_bounds hh hη complex_coordinates hΘ H.step.eta).1
  have hq : ∀ α, sc.Y ^ sc.n * (h * sc.T) ^ c₀ ≤ (2 : ℝ) ^ E α := by
    intro α
    have h1 : sc.Y ^ sc.n ≤ sc.Y ^ (3 * sc.n) := pow_le_pow_right₀ h_le_6454 (by omega)
    have h2 : (h * sc.T) ^ c₀ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_loc_16353 (by omega)
    exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans (H.growth_le_two_pow α)
  have h_loc_15537 : ∀ α, (h * sc.T) ^ c ≤ (2 : ℝ) ^ E α := fun α =>
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h_le_6454)).trans (H.growth_le_two_pow α)
  have htwo : 2 * sc.T ^ c₀ ≤ (h * sc.T) ^ c := by
    have h0 : (0 : ℝ) ≤ sc.T ^ c₀ := by positivity
    calc 2 * sc.T ^ c₀ ≤ sc.T * sc.T ^ c₀ := by nlinarith [sc.hundred_le_thirtieth_power]
      _ = sc.T ^ (c₀ + 1) := by ring
      _ ≤ (h * sc.T) ^ (c₀ + 1) := pow_le_pow_left₀ (by linarith) h_le_3076 _
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_loc_16353 (by omega)
  obtain ⟨k, val_151, valuation_condition_of_analytic_hypotheses⟩ := exists_dyadic_between (one_le_pow₀ pol_110 : (1 : ℝ) ≤ sc.T ^ c₀)
  have h_loc_15038 : ∀ α, k ≤ E α := fun α =>
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp ((valuation_condition_of_analytic_hypotheses.trans htwo).trans (h_loc_15537 α))
  have hsplit : ∀ α, ((2 ^ E α : ℕ) : ℝ) = (2 : ℝ) ^ k * ((2 ^ (E α - k) : ℕ) : ℝ) := by
    intro α
    push_cast
    rw [← pow_add, Nat.add_sub_cancel' (h_loc_15038 α)]
  refine ⟨fun α => 2 ^ (E α - k), H.card_le, ?_, ?_,
    fun α => (FinitePartition_3.finite_ball_estimate (P α) (H.affine_relations α) hh hη complex_coordinates).2.2.1,
    fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · have h_lt_382 : (2 : ℝ) ^ 20 ≤ Θ ^ 5 :=
      calc (2 : ℝ) ^ 20 = 16 ^ 5 := by norm_num
        _ ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
    calc (2 * Θ) ^ 20 = 2 ^ 20 * Θ ^ 20 := mul_pow _ _ _
      _ ≤ Θ ^ 5 * Θ ^ 20 := mul_le_mul_of_nonneg_right h_lt_382 (by positivity)
      _ = Θ ^ 25 := by ring
      _ ≤ N := H.eight_le_level
  · exact H.period_index_le_exp.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))
  · rw [hβ]
    push_cast
    exact hq α
  · push_cast
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast H.error_le_of_box_approximation α) (Real.log_nonneg (by norm_num))
  · exact pow_dvd_pow 2 (Nat.sub_le _ _)
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right val_151 (by positivity)
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right valuation_condition_of_analytic_hypotheses (by positivity)

theorem ultrascale_step_estimate {ce c : ℕ} {Θ B x : ℝ} {sc : RationalUltrascale} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → RootEnumerationCertificate} {E : τ → ℕ} {U : ℝ} (hce : 20 ≤ ce) (hc : 2500 ≤ c)
    (H : UltrascaleStepBounds ce c Θ B x sc h η n m τ M N e P E U) : SeparatedScaleBounds ((h * sc.T) ^ 2) sc.T (1 / sc.T) := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110).trans H.exists_normal_closure_valuations.scale_pow_le_2
  have h_loc_16353 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have h_le_3076 : sc.T ≤ h * sc.T := by nlinarith
  have h_loc_2794 : sc.T ^ 4 ≤ h := (pow_le_pow_right₀ pol_110 (by omega)).trans H.exists_normal_closure_valuations.scale_pow_le_2
  have h_le_889 : (10 : ℝ) ^ 9 ≤ sc.T :=
    (pow_le_pow_right₀ (by norm_num) (by norm_num : 9 ≤ 5000)).trans (exists_small_power_specialization hce hc H).1
  refine ⟨?_, h_le_889, ?_, ?_, le_rfl, (div_le_one (by linarith)).2 pol_110, ⟨sc.ω, ?_⟩⟩
  · have : (100 : ℝ) ≤ h * sc.T := by linarith [sc.hundred_le_thirtieth_power]
    nlinarith
  · nlinarith
  · calc sc.T ^ 8 ≤ sc.T ^ 10 := pow_le_pow_right₀ pol_110 (by norm_num)
      _ = (sc.T ^ 4 * sc.T) ^ 2 := by ring
      _ ≤ (h * sc.T) ^ 2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h_loc_2794 (by linarith)) 2
  · rw [← pow_mul]
    exact (pow_le_pow_right₀ h_loc_16353 (by omega)).trans H.exists_normal_closure_valuations.bound_trans_eq

end FiniteCardinality_4

theorem root_enumeration_bound : ∀ c₀ : ℕ, ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] (M N e : ℕ) (P : τ → RootEnumerationCertificate)
      (E : τ → ℕ) (U : ℝ) (hh : 0 < h) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 50),
    UltrascaleStepBounds ce c Θ B x sc h η n m τ M N e P E U →
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc ∧ ExtendedRiemannHypothesis_1.AdjointInvariantProjector c₀ sc (FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (integer_scale η)) (2 * Θ) (e * Real.log 2) ∧
      (∃ Ω : τ → ℕ, ExtendedRiemannHypothesis_1.Frame c₀ sc (FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (integer_scale η)) (2 * Θ) (e * Real.log 2) N
        (fun α => (P α).concatenate_intervals h η) (fun α => 2 ^ E α) Ω) ∧
      SeparatedScaleBounds ((h * sc.T) ^ 2) sc.T (1 / sc.T) := by
  intro c₀
  refine ⟨c₀ + 20, fun ce hce => ⟨2 * c₀ + 3000, fun c hc => ?_⟩⟩
  intro Θ B x _ sc h η n m τ _ M N e P E U hh hη complex_coordinates H
  exact ⟨FiniteCardinality_4.exists_small_power_specialization (by omega) (by omega) H, FiniteCardinality_4.mid hh hη complex_coordinates (by omega) hc H,
    FiniteCardinality_4.valuation_comparison_of_linear_forms hh hη complex_coordinates hc H, FiniteCardinality_4.ultrascale_step_estimate (by omega) (by omega) H⟩

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteScaleEstimates
