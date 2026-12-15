module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.ModularScaleEstimate_M37812
public import P.FiniteBallConditionOfLe_M17259
public import P.ExistsColumnChoiceForDetProduct_M70893

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

def finite_ball_region (g : FiniteSetWithZeroAndFinset) (i₀ kl linear_approximation_filter : ℕ) : Set ℝ :=
  Set.Ioc (g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η)) (g.β * Real.exp (((i₀ + linear_approximation_filter : ℕ) : ℝ) * g.η))

variable {w : com_125.FlatUltrafilterModel} in
def invariant_family_of_indicator {sc' : RationalUltrascale} {κ m : ℕ} {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)] {a : ℕ → ℝ → ℝ≥0}
    (ϖ : ℝ≥0) (R' : ℕ) (K : ∀ i, w.InvariantPairApproximation sc' (Q' i) a) : Inv_100 w (has_bounded_valuation_representation (κ := κ) Q') :=
  FiniteIndexData.global_bound_of_projective_image (5 * m) (siegel_family_average ϖ R' fun v => siegel_family_of_pair_approximations (κ := κ) K v)

private theorem complex_realization_mono {ω : indexed_polynomial_family_parameter_condition} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.complex_realization_condition Y ζ) (hζ : ζ ≤ ζ') : ω.complex_realization_condition Y ζ' :=
  fun P hP => ⟨(h P hP).1, (h P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

private theorem admissible_scale_pow_1 {c k j : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {T : ℝ} (hW : AdmissibleScale c sc g T) (pol_110 : 1 ≤ T) (hk : 1 ≤ k)
    (hkj : k * j ≤ c) : AdmissibleScale j sc g (T ^ k) := by
  obtain ⟨hK, h_loc_12435, h_loc_22088, hlo, hΛ, h_arg_2627, h_loc_5707, h_le_5311⟩ := hW
  have h_le_1699 : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans h_loc_22088
  have h_loc_8098 : 1 ≤ g.β * T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have h_loc_10516 : T ≤ T ^ k := le_self_pow₀ pol_110 (by omega)
  have ten_101 : (T ^ k) ^ j ≤ T ^ c := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ pol_110 hkj
  have hb : (g.β * T ^ k) ^ j ≤ (g.β * T) ^ c := by
    have h1 : g.β * T ^ k ≤ (g.β * T) ^ k := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_1699 (by omega)) (by positivity)
    calc (g.β * T ^ k) ^ j ≤ ((g.β * T) ^ k) ^ j := pow_le_pow_left₀ (by positivity) h1 j
      _ = (g.β * T) ^ (k * j) := by rw [← pow_mul]
      _ ≤ (g.β * T) ^ c := pow_le_pow_right₀ h_loc_8098 hkj
  refine ⟨hK.trans h_loc_10516, h_loc_12435.trans h_loc_10516, ten_101.trans h_loc_22088, hb.trans hlo, hb.trans hΛ, h_arg_2627,
    complex_realization_mono h_loc_5707 (inv_anti₀ (by positivity) ten_101), h_le_5311⟩

private theorem mul_log_le_of_index_le {n m : ℕ} {Y X : ℝ} (hm : m ≤ n) (hX : 0 ≤ X) (h : n * Real.log Y ≤ X) :
    m * Real.log Y ≤ X := by
  rcases le_or_gt 0 (Real.log Y) with hY | hY
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hY).trans h
  · have h0 : (m : ℝ) * Real.log Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hY.le
    linarith

private def rescale_ultrascale (sc : RationalUltrascale) (m k : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) (hk : 1 ≤ k)
    (hτ : sc.τ ≤ ((sc.T ^ k)⁻¹ / sc.T) ^ 4) (hΛ : (sc.G / (sc.T ^ k)⁻¹) ^ 20 ≤ sc.ω.Λ) : RationalUltrascale :=
  { sc with
    n := m
    one_le_parameter := h1
    log_bound_eq := mul_log_le_of_index_le hm (by linarith [sc.hundred_le_thirtieth_power]) sc.log_bound_eq
    e := (sc.T ^ k)⁻¹
    ramification_index_pos := inv_pos.2 (pow_pos (by linarith [sc.hundred_le_thirtieth_power]) k)
    linear_count_le_log_cube := by
      rw [one_div]
      exact inv_anti₀ (by linarith [sc.hundred_le_thirtieth_power]) (le_self_pow₀ (by linarith [sc.hundred_le_thirtieth_power]) (by omega))
    tau_eq_1 := hτ
    bound_trans_eq := hΛ }

private theorem rational_matrix_scale_bound_1 {c j k m : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} (h : RationalMatrixAlgebraConditions c sc g) (hj : j ≤ c) (hjk : j ≤ k)
    (h_le_2554 : 20 ≤ k) (h1 : 1 ≤ m) (hm : m ≤ sc.n) (hk : 1 ≤ k) (hτ : sc.τ ≤ ((sc.T ^ k)⁻¹ / sc.T) ^ 4)
    (hΛ : (sc.G / (sc.T ^ k)⁻¹) ^ 20 ≤ sc.ω.Λ) : RationalMatrixAlgebraConditions j (rescale_ultrascale sc m k h1 hm hk hτ hΛ) g := by
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨h_ne_zero_1243, h_loc_24771, -⟩ := h.exists_small_power_specialization
  obtain ⟨⟨⟨-, h_mem_1684⟩, hW⟩, h_loc_15676, h_arg_13836, -⟩ := h
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ pol_110).trans hW.2.2.1
  have h_mem_2083 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := pol_110.trans sc.cubic_splitting_bound
  have he : (sc.T ^ k)⁻¹ ≤ (sc.T ^ j)⁻¹ := inv_anti₀ (pow_pos adj_101 _) (pow_le_pow_right₀ pol_110 hjk)
  have h_loc_11504 : (m : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) := mul_log_le_of_index_le hm (Real.rpow_nonneg adj_101.le _) h_loc_24771
  have h_le_8048 : (sc.T ^ k)⁻¹ ≤ sc.T ^ (-20 : ℝ) := by
    rw [Real.rpow_neg adj_101.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos adj_101 _) (pow_le_pow_right₀ pol_110 h_le_2554)
  exact ⟨⟨⟨he, h_mem_1684⟩, AdmissibleScale.finite_ball_condition_of_le hW pol_110 hj⟩, (pow_le_pow_right₀ h_mem_2083 hj).trans h_loc_15676,
    (pow_le_pow_right₀ continuous_matrix_eq hj).trans h_arg_13836, ⟨h_ne_zero_1243, h_loc_11504, h_le_8048⟩⟩

private theorem finite_ball_region_eq (g : FiniteSetWithZeroAndFinset) (i₀ kl linear_approximation_filter : ℕ) : ExceptionalIntervals.finite_ball_region g i₀ kl linear_approximation_filter = finite_ball_region g i₀ kl linear_approximation_filter := by
  have hf : Monotone fun i : ℕ => g.β * Real.exp ((i : ℝ) * g.η) := fun a b hab =>
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) g.inv_sq_pos.le)) g.beta_condition.le
  have h := hf.biUnion_Ico_Ioc_map_succ (i₀ - kl) (i₀ + linear_approximation_filter)
  unfold ExceptionalIntervals.finite_ball_region finite_ball_region
  rw [← h]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_Ico, FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Order.succ_eq_add_one, Nat.cast_add,
    Nat.cast_one, exists_prop]

theorem exists_common_modulus_approximation_1 (hH : galois_field_measure_condition) (c' : ℕ) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset),
    RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    (∀ (α : NormalizedWeightCoordinates κ m) (Q₀ : ℕ) [NeZero Q₀], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₀ →
      Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.InvariantPairApproximation sc Q₀ (normalized_ball_weight g i₀ kl linear_approximation_filter α))) →
    ∀ valuation_range : ℝ, Real.log valuation_range ≤ Θ ^ 2 →
    ∃ (R' : ℕ) (sc' : RationalUltrascale) (Q' : Fin (m + 1) → ℕ) (_ : ∀ i, NeZero (Q' i)),
      (ϖ : ℝ) * sc.G ^ 2 ≤ R' ∧ (R' : ℝ) ≤ sc.G ^ 4 ∧
      RationalMatrixAlgebraConditions c' sc' g ∧ sc'.ω = sc.ω ∧ sc'.T = sc.T ∧ sc'.G = sc.G ∧ sc'.n = m ∧
      denominator_growth_condition ((g.β * sc.T) ^ c') Q' ∧ (∀ i, valuation_range * (g.β * sc.T) ^ c' ≤ Q' i) ∧
      (∀ i, sc.T ^ (1 / 2000 : ℝ) ≤ Real.log (Q' i)) ∧ (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) ∧
      Nonempty (∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q' α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α)) ∧
      Nonempty (∀ i, w.InvariantPairApproximation sc' (Q' i)
        (Cone.pri_103 sc'.n ((finite_ball_region g i₀ kl linear_approximation_filter).indicator fun _ => (1 : ℝ≥0)))) ∧
      ∃ B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q', siegel_uniformization_1 B := by
  obtain ⟨paired_representation_even_theta_condition, relation_idempotent_presentation, blo_104⟩ := ExceptionalIntervals.modular_scale_estimate_1 hH c'
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 3000 * (relation_idempotent_presentation + c' + 21) * (relation_idempotent_presentation + 1) := ⟨_, rfl⟩
  have hD : 3000 * (relation_idempotent_presentation + c' + 21) ≤ c := by
    rw [hc]
    exact le_mul_of_one_le_right (Nat.zero_le _) (by omega)
  have h_cont_126 : (relation_idempotent_presentation + c' + 20) * relation_idempotent_presentation ≤ c := by
    have hA : (relation_idempotent_presentation + c' + 21) * (relation_idempotent_presentation + 1) ≤ c := by
      rw [hc, mul_assoc]
      exact le_mul_of_one_le_left (Nat.zero_le _) (by norm_num)
    exact (Nat.mul_le_mul (by omega) (by omega)).trans hA
  clear hc
  have h_ne_zero_639 : (relation_idempotent_presentation + c' + 20 + 1) * 20 ≤ c := by linarith
  refine ⟨paired_representation_even_theta_condition + 1, c, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS h_le_1139 valuation_range h_loc_7091
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have hW := hE.log_terms_le_fractional_powers.2
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ pol_110).trans hW.2.2.1
  have h_loc_8098 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := pol_110.trans sc.cubic_splitting_bound
  have hne_106 : (0 : ℝ) < sc.G := by linarith
  have hm1 : 1 ≤ m := hS.one_le_m
  have hmn : m ≤ sc.n := hS.index_le_radius.trans hS.r_le_n
  have val_151 : 1 ≤ relation_idempotent_presentation + c' + 20 := by omega
  have h_mem_1604 : sc.T ^ (relation_idempotent_presentation + c' + 20) ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 (by omega)
  have normalized_weight_parameter_eq : sc.e ≤ (sc.T ^ (relation_idempotent_presentation + c' + 20))⁻¹ := hE.log_terms_le_fractional_powers.1.1.trans (inv_anti₀ (pow_pos adj_101 _) h_mem_1604)
  have hτ' : sc.τ ≤ ((sc.T ^ (relation_idempotent_presentation + c' + 20))⁻¹ / sc.T) ^ 4 :=
    sc.tau_eq_1.trans (pow_le_pow_left₀ (div_nonneg sc.ramification_index_pos.le adj_101.le)
      (div_le_div_of_nonneg_right normalized_weight_parameter_eq adj_101.le) 4)
  have h_loc_20888 : (sc.G / (sc.T ^ (relation_idempotent_presentation + c' + 20))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    have h1 : sc.G * sc.T ^ (relation_idempotent_presentation + c' + 20) ≤ sc.G ^ (relation_idempotent_presentation + c' + 20 + 1) := by
      rw [show sc.G ^ (relation_idempotent_presentation + c' + 20 + 1) = sc.G * sc.G ^ (relation_idempotent_presentation + c' + 20) from pow_succ' _ _]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ adj_101.le sc.cubic_splitting_bound _) hne_106.le
    calc (sc.G / (sc.T ^ (relation_idempotent_presentation + c' + 20))⁻¹) ^ 20 = (sc.G * sc.T ^ (relation_idempotent_presentation + c' + 20)) ^ 20 := by rw [div_inv_eq_mul]
      _ ≤ (sc.G ^ (relation_idempotent_presentation + c' + 20 + 1)) ^ 20 := pow_le_pow_left₀ (by positivity) h1 20
      _ = sc.G ^ ((relation_idempotent_presentation + c' + 20 + 1) * 20) := (pow_mul _ _ _).symm
      _ ≤ sc.G ^ c := pow_le_pow_right₀ continuous_matrix_eq h_ne_zero_639
      _ ≤ sc.ω.Λ := hE.bound_trans_eq
  have h_le_6873 : RationalMatrixAlgebraConditions relation_idempotent_presentation (rescale_ultrascale sc m (relation_idempotent_presentation + c' + 20) hm1 hmn val_151 hτ' h_loc_20888) g :=
    rational_matrix_scale_bound_1 hE (by omega) (by omega) (by omega) hm1 hmn val_151 hτ' h_loc_20888
  have hlo_107 : RationalMatrixAlgebraConditions c' (rescale_ultrascale sc m (relation_idempotent_presentation + c' + 20) hm1 hmn val_151 hτ' h_loc_20888) g :=
    rational_matrix_scale_bound_1 hE (by omega) (by omega) (by omega) hm1 hmn val_151 hτ' h_loc_20888
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith [hS.hundred_le_theta]
  have hε0 := hS.ε_pos
  have h_lt_236 : (1 : ℝ) ≤ ((paired_representation_even_theta_condition + 1 : ℕ) : ℝ) / ε := by
    rw [le_div_iff₀ hε0]
    push_cast
    linarith [(Nat.cast_nonneg paired_representation_even_theta_condition : (0 : ℝ) ≤ paired_representation_even_theta_condition), hS.epsilon_le_one_div_hundred]
  have hS' : CommonModulusApproximation_1 paired_representation_even_theta_condition relation_idempotent_presentation (rescale_ultrascale sc m (relation_idempotent_presentation + c' + 20) hm1 hmn val_151 hτ' h_loc_20888) g ε Θ m κ m N ϖ i₀ kl linear_approximation_filter := by
    refine ⟨hS.ε_pos, hS.epsilon_le_one_div_hundred, hS.scale_eq_4, hS.kappa_eq_ceil_inv_sq, le_rfl, hm1, le_rfl, ?_, hS.kappa_le_theta, hS.inv_epsilon_le_theta, hS.log_scale_bound_1,
      hS.hundred_le_theta, ?_, ?_, hS.span_mul_vec_le, hS.index_add_offset_le, hS.radius_eq_scaled_exp, hS.steps_eq_ceil_log_two, hS.reindex_apply_2, ?_, hS.log_le_theta⟩
    · exact (Nat.cast_le.mpr hS.index_le_radius).trans hS.r_le
    · have h := hS.size_const_le_iterate
      push_cast at h
      linarith
    · exact (pow_le_pow_right₀ h_le_5806 (by omega)).trans hS.theta_pow_le_scale
    · refine le_trans ?_ hS.eight_le_level
      have analytic_geometry : 0 ≤ (paired_representation_even_theta_condition : ℝ) / ε := div_nonneg (Nat.cast_nonneg _) hε0.le
      have h_loc_12429 : (paired_representation_even_theta_condition : ℝ) / ε ≤ ((paired_representation_even_theta_condition + 1 : ℕ) : ℝ) / ε :=
        div_le_div_of_nonneg_right (by push_cast; linarith) hε0.le
      have h1 : ((paired_representation_even_theta_condition : ℝ) / ε) ^ m ≤ (((paired_representation_even_theta_condition + 1 : ℕ) : ℝ) / ε) ^ r :=
        (pow_le_pow_left₀ analytic_geometry h_loc_12429 m).trans (pow_le_pow_right₀ h_lt_236 hS.index_le_radius)
      exact mul_le_mul h1 (pow_le_pow_right₀ pol_110 (by omega)) (by positivity) (by positivity)
  have h_loc_3391 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_le_3767 : (0 : ℝ) < Θ := by linarith
    have hl : (c : ℝ) * Real.log Θ ≤ Real.log sc.T := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos h_le_3767 _) hS.theta_pow_le_scale
    have h_le_6185 : 0 ≤ Real.log Θ := Real.log_nonneg h_le_5806
    have hc3 : (3000 : ℝ) ≤ c := by exact_mod_cast (show 3000 ≤ c by linarith)
    have thr_100 := mul_le_mul_of_nonneg_right hc3 h_le_6185
    rw [Real.rpow_def_of_pos adj_101, ← Real.exp_log (pow_pos h_le_3767 3), Real.log_pow]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have h_loc_2277 : (m : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) / 4 := by
    have h4 : 4 * Θ ^ 2 ≤ Θ ^ 3 := by nlinarith [sq_nonneg Θ, hS.hundred_le_theta]
    rcases le_or_gt 0 (Real.log sc.Y) with hY | hY
    · have h_loc_10017 : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.index_le_radius).trans hS.r_le
      have h2 : (m : ℝ) * Real.log sc.Y ≤ Θ ^ 2 := by
        rw [sq]
        exact mul_le_mul h_loc_10017 hS.log_scale_bound_1 hY (by linarith)
      linarith
    · have h0 : (m : ℝ) * Real.log sc.Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hY.le
      have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg adj_101.le _
      linarith
  have h_le_2487 : AdmissibleScale relation_idempotent_presentation sc g (sc.T ^ (relation_idempotent_presentation + c' + 20)) := admissible_scale_pow_1 hW pol_110 val_151 h_cont_126
  have hb : (g.β * sc.T ^ (relation_idempotent_presentation + c' + 20)) ^ relation_idempotent_presentation ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ (relation_idempotent_presentation + c' + 20) ≤ (g.β * sc.T) ^ (relation_idempotent_presentation + c' + 20) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_1699 (by omega)) (by positivity)
    calc (g.β * sc.T ^ (relation_idempotent_presentation + c' + 20)) ^ relation_idempotent_presentation ≤ ((g.β * sc.T) ^ (relation_idempotent_presentation + c' + 20)) ^ relation_idempotent_presentation :=
          pow_le_pow_left₀ (by positivity) h1 relation_idempotent_presentation
      _ = (g.β * sc.T) ^ ((relation_idempotent_presentation + c' + 20) * relation_idempotent_presentation) := by rw [← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ h_loc_8098 h_cont_126
  have h_loc_6168 : sc.τ ≤ ((sc.T ^ (relation_idempotent_presentation + c' + 20)) ^ relation_idempotent_presentation)⁻¹ := by
    have he1 : sc.e ≤ 1 := sc.linear_count_le_log_cube.trans (by rw [one_div]; exact inv_le_one_of_one_le₀ pol_110)
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self sc.ramification_index_pos.le pol_110
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.ramification_index_pos.le adj_101.le) (h1.trans he1) (by norm_num)
    have h3 : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ (relation_idempotent_presentation + c' + 20)) ^ relation_idempotent_presentation)⁻¹ := by
      rw [← pow_mul]
      exact inv_anti₀ (pow_pos adj_101 _) (pow_le_pow_right₀ pol_110 h_cont_126)
    exact sc.tau_eq_1.trans (h2.trans (h1.trans (hE.log_terms_le_fractional_powers.1.1.trans h3)))
  obtain ⟨Q', h_ne_zero_368, hQR, h_loc_8283, h_le_947, h_loc_10926, ⟨SiegelAnalyticHypotheses⟩, R', hR1, h_le_389⟩ :=
    blo_104 w (rescale_ultrascale sc m (relation_idempotent_presentation + c' + 20) hm1 hmn val_151 hτ' h_loc_20888) g h_le_6873 ε Θ m κ m N ϖ i₀ kl linear_approximation_filter hS' h_loc_2277
      (by show AdmissibleScale relation_idempotent_presentation sc g ((sc.T ^ (relation_idempotent_presentation + c' + 20))⁻¹)⁻¹; rw [inv_inv]; exact h_le_2487)
      (by show (g.β * ((sc.T ^ (relation_idempotent_presentation + c' + 20))⁻¹)⁻¹) ^ relation_idempotent_presentation ≤ sc.G; rw [inv_inv]; exact hb.trans hE.exi_138)
      (by show sc.τ ≤ ((((sc.T ^ (relation_idempotent_presentation + c' + 20))⁻¹)⁻¹) ^ relation_idempotent_presentation)⁻¹; rw [inv_inv]; exact h_loc_6168)
      valuation_range h_loc_7091
  have h_le_3589 : ∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) := fun i =>
    (h_le_947 i).trans (half_le_self (Real.rpow_nonneg adj_101.le _))
  obtain ⟨B, -, -, hB, -⟩ := finsupp_dual_coordinate_relation (has_bounded_valuation_representation (κ := κ) Q') ∅
  refine ⟨R', rescale_ultrascale sc m (relation_idempotent_presentation + c' + 20) hm1 hmn val_151 hτ' h_loc_20888, Q', h_ne_zero_368, hR1, h_le_389, hlo_107, rfl, rfl, rfl, rfl, h_loc_10926, ?_,
    h_loc_8283, h_le_947, ?_, ?_, B, hB⟩
  · intro i
    have h_loc_7584 : (0 : ℝ) ≤ (g.β * sc.T) ^ c' := pow_nonneg (by positivity) c'
    calc valuation_range * (g.β * sc.T) ^ c' ≤ max 1 valuation_range * (g.β * sc.T) ^ c' :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) h_loc_7584
      _ ≤ Q' i := hQR i
  · exact ⟨fun α => (h_le_1139 α (Q' α.2) (h_loc_8283 _) (h_le_3589 _)).some⟩
  · rw [← finite_ball_region_eq g i₀ kl linear_approximation_filter]
    exact ⟨SiegelAnalyticHypotheses⟩

end ExtendedRiemannHypothesis_1.Filter
