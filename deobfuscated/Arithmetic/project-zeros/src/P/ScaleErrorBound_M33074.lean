module

public import P.MulLogLeOfIndexLe_M05019
public import P.ExistsBoundedProjectiveScaling_M83858
public import P.ModulusApproximationTransfer_M48506
public import P.HadamardConeDistanceEstimate_M58445
public import P.ScaledNegativeErrorLeOne_M88966
public import P.HeightBoundOfDegreewiseEstimate_M71475
public import P.PolynomialRadiusEstimate_M41890

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.FilterScaleBounds

theorem bounded_product_error_estimate {P Θ u e₁ e₂ a b S : ℝ} (hΘ : 100 ≤ Θ) (hP : 1 ≤ P) (hu0 : 0 < u)
    (h_mem_1873 : u * (P * Θ ^ 2) ≤ 1) (he₁ : 0 ≤ e₁) (h_loc_17232 : e₁ ≤ u) (he₂ : 0 ≤ e₂) (h_loc_4910 : e₂ ≤ u)
    (ha : 0 ≤ a) (ha' : a ≤ P) (hb : 0 ≤ b) (hb' : b ≤ P) (hS : 0 < S) :
    (a + b) * (2 * (e₁ + e₂ + 4 * u) + √(8 * S * (u ^ 2 / (8 * S)))) +
      (2 * (e₁ + e₂ + 4 * u) + √(8 * S * (u ^ 2 / (8 * S)))) ^ 2 / 2 ≤ 1 / 2 := by
  have h_loc_9582 : 8 * S * (u ^ 2 / (8 * S)) = u ^ 2 := by field_simp
  rw [h_loc_9582, Real.sqrt_sq hu0.le]
  set E := 2 * (e₁ + e₂ + 4 * u) + u with hE
  have h_loc_1940 : 0 ≤ E := by rw [hE]; linarith
  have h_le_443 : E ≤ 13 * u := by rw [hE]; linarith
  have h_le_1350 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have h_le_7409 : u * P * 10000 ≤ 1 := by
    have h1 : u * P * 10000 ≤ u * P * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left h_le_1350 (mul_nonneg hu0.le (by linarith))
    nlinarith
  have hu : u * 10000 ≤ 1 := by nlinarith
  have h1 : (a + b) * E ≤ (2 * P) * (13 * u) :=
    mul_le_mul (by linarith) h_le_443 h_loc_1940 (by linarith)
  have h2 : E ^ 2 ≤ (13 * u) ^ 2 := pow_le_pow_left₀ h_loc_1940 h_le_443 2
  nlinarith

theorem scale_error_bound {G u Λ B₁ B₂ : ℝ} (hG : 100 ≤ G) (hu0 : 0 < u) (hu1 : u ≤ 1) (huG : 1 ≤ u * G)
    (hΛ : G ^ 13 ≤ Λ) (hB₁ : B₁ ≤ G ^ 2) (hB₂ : B₂ ≤ G ^ 2) :
    1 / 2 + (B₁ + B₂ + 2000 * (G ^ 2 + 2 * u) * (2 * (G ^ 2 + 2 * u) / u)) /
      (u ^ 2 / (8 * (G ^ 2 + 2 * u)) * Λ) < 1 := by
  set S := G ^ 2 + 2 * u with h_loc_17124
  have differential_eq : (10000 : ℝ) ≤ G ^ 2 := by nlinarith
  have hS1 : G ^ 2 ≤ S := by rw [h_loc_17124]; linarith
  have root_relations : S ≤ 3 * G ^ 2 := by rw [h_loc_17124]; linarith
  have hS0 : 0 < S := by linarith
  have hne_106 : 0 < G := by linarith
  have hinv : 1 / u ≤ G := by rw [div_le_iff₀ hu0]; linarith
  have hnum : B₁ + B₂ + 2000 * S * (2 * S / u) ≤ 2 * G ^ 2 + 4000 * S ^ 2 * G := by
    have e : 2000 * S * (2 * S / u) = 4000 * S ^ 2 * (1 / u) := by field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 4000 * S ^ 2)
    linarith
  have h_loc_16225 : S ^ 2 ≤ 9 * G ^ 4 := by nlinarith
  have h_ne_zero_1059 : 2 * G ^ 2 + 4000 * S ^ 2 * G ≤ 36002 * G ^ 5 := by
    have h1 : 4000 * S ^ 2 * G ≤ 36000 * G ^ 5 := by nlinarith
    have h2 : 2 * G ^ 2 ≤ 2 * G ^ 5 := by
      have : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    linarith
  have hu2 : 1 ≤ u ^ 2 * G ^ 2 := by nlinarith
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hden : 0 < u ^ 2 / (8 * S) * Λ := by positivity
  have integral_extension_eq : (100000000 : ℝ) ≤ G ^ 4 := by nlinarith
  have hlo_102 : 16 * S * (36002 * G ^ 5) * G ^ 2 < Λ := by
    have h1 : 16 * S * (36002 * G ^ 5) * G ^ 2 ≤ 16 * (3 * G ^ 2) * (36002 * G ^ 5) * G ^ 2 := by
      have : 0 ≤ (36002 * G ^ 5) * G ^ 2 := by positivity
      nlinarith
    have h2 : 16 * (3 * G ^ 2) * (36002 * G ^ 5) * G ^ 2 = 1728096 * G ^ 9 := by ring
    have h3 : 1728096 * G ^ 9 < G ^ 4 * G ^ 9 := by
      have : 0 < G ^ 9 := by positivity
      nlinarith
    have h4 : G ^ 4 * G ^ 9 = G ^ 13 := by ring
    linarith
  have h_loc_19293 : (B₁ + B₂ + 2000 * S * (2 * S / u)) / (u ^ 2 / (8 * S) * Λ) < 1 / 2 := by
    rw [div_lt_iff₀ hden]
    have hN : B₁ + B₂ + 2000 * S * (2 * S / u) ≤ 36002 * G ^ 5 := hnum.trans h_ne_zero_1059
    have lie_103 : 0 ≤ 36002 * G ^ 5 := by positivity
    have hei_109 : Λ ≤ u ^ 2 * G ^ 2 * Λ := by nlinarith
    have e : 1 / 2 * (u ^ 2 / (8 * S) * Λ) = u ^ 2 * Λ / (16 * S) := by field_simp; ring
    rw [e, lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * S)]
    have h5 : 16 * S * (36002 * G ^ 5) * G ^ 2 < u ^ 2 * G ^ 2 * Λ := lt_of_lt_of_le hlo_102 hei_109
    have abv_100 : (B₁ + B₂ + 2000 * S * (2 * S / u)) * (16 * S) ≤ 36002 * G ^ 5 * (16 * S) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    have h7 : 36002 * G ^ 5 * (16 * S) * G ^ 2 < u ^ 2 * Λ * G ^ 2 := by linarith
    have h_le_6996 : 0 < G ^ 2 := by positivity
    have h_loc_9582 := lt_of_mul_lt_mul_right h7 h_le_6996.le
    linarith
  linarith

end ExtendedRiemannHypothesis_1.Filter.FilterScaleBounds

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem common_modulus_radius_estimate (hH : galois_field_measure_condition) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : RationalUltrascale, RationalMatrixAlgebraConditions c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], denominator_growth_condition ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.InvariantPairApproximation sc' (Q' i) (Cone.pri_103 sc'.n ((finite_ball_region g i₀ kl linear_approximation_filter).indicator fun _ => (1 : ℝ≥0))),
    ∀ J' : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q' α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α),
    ∀ B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q', siegel_uniformization_1 B →
      5 * κ * (rational_matrix_point_condition m : ℝ) * (recursive_weight_bound - ε / 2) - 1 ≤
        matrix_family_bilinear_form ((invariant_family_of_indicator (κ := κ) ϖ R' K).Y B) ((Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100).Y B) := by
  obtain ⟨hypersurface_complexity_bound_1, coeff_add_2, ha⟩ := FiniteResidueMeasure_3.modulus_approximation_transfer hH
  obtain ⟨val_166, cp, hp⟩ := FiniteResidueMeasure_3.common_modulus_residue_radius_bound hH
  obtain ⟨cs, hs⟩ := scaled_negative_error_le_one (hypersurface_complexity_bound_1 + 2) 0
  refine ⟨hypersurface_complexity_bound_1 + val_166, coeff_add_2 + cp + cs + 416, ?_⟩
  intro w sc g hE ε Θ r κ m N lie_103 ϖ i₀ kl linear_approximation_filter hS R' h_le_2760 h_loc_1580 sc' hle_121 hω hT hG hn Q' h_loc_24509 h_loc_19363 h_arg_9519 K J' B hB
  have h_mem_2083 := hE.one_le_beta_mul_scale
  have period_pairing_add_left_1 : denominator_growth_condition ((g.β * sc.T) ^ coeff_add_2) Q' := h_loc_19363.mono (pow_le_pow_right₀ h_mem_2083 (by omega))
  have hfp : denominator_growth_condition ((g.β * sc.T) ^ cp) Q' := h_loc_19363.mono (pow_le_pow_right₀ h_mem_2083 (by omega))
  obtain ⟨⟨R₁, B₁, e₁, hx, hR₁, hB₁, he₁⟩, ⟨R₂, B₂, e₂, hy, hR₂, hB₂, he₂⟩, hnx, hny⟩ :=
    ha w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter (hS.mono (by omega) (by omega)) R' h_le_2760 h_loc_1580 sc'
      (hle_121.mono (by omega)) hω hT hG hn Q' period_pairing_add_left_1 h_arg_9519 K J' B hB
  have hM := hp w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter (hS.mono (by omega) (by omega)) R' h_le_2760 h_loc_1580
    sc' (hle_121.mono (by omega)) hω hT hG hn Q' hfp h_arg_9519 K J' B hB
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_le_50 : (100 : ℝ) ≤ sc.G := h_loc_22210.trans sc.cubic_splitting_bound
  have hu0 : 0 < prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_pos_of_pos (by linarith) _
  have hu1 := neg_mul_error_bound_le_one sc 5
  have h_lt_1240 : prime_power_residue_family_condition.neg_mul_error_bound sc 4 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := neg_mul_error_bound_mono_1 sc 4
  have h_loc_1774 : sc.T⁻¹ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    have h := Real.rpow_le_rpow_of_exponent_le (x := sc.T) (by linarith) (show (-1 : ℝ) ≤ -((1 / 3 : ℝ) ^ 5) by norm_num)
    rw [Real.rpow_neg_one] at h
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    exact h
  have huG : 1 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 * sc.G := by
    have h1 : 1 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 * sc.T := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)] at h_loc_1774
      linarith [mul_comm sc.T (prime_power_residue_family_condition.neg_mul_error_bound sc 5)]
    have h2 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 * sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 * sc.G := mul_le_mul_of_nonneg_left sc.cubic_splitting_bound hu0.le
    linarith
  have hΛ : (sc.G ^ 32) ^ 13 ≤ sc.ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by linarith) (by omega)).trans hE.bound_trans_eq
  have h_le_3649 : sc.G ≤ sc.G ^ 32 := le_self_pow₀ (by linarith) (by norm_num)
  have h_loc_22928 : (100 : ℝ) ≤ sc.G ^ 32 := h_le_50.trans h_le_3649
  have h_le_3573 : 1 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 * sc.G ^ 32 := huG.trans (mul_le_mul_of_nonneg_left h_le_3649 hu0.le)
  have hR₁' : R₁ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hR₁
  have hR₂' : R₂ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hR₂.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h_le_8074 : B₁ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hB₁
  have h_le_4133 : B₂ ≤ (sc.G ^ 32) ^ 2 := by rw [← pow_mul]; exact hB₂.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith [hS.hundred_le_theta]
  have eval2_smul_of_is_homogeneous := hs sc Θ hS.hundred_le_theta (le_trans (pow_le_pow_right₀ h_le_5806 (by omega)) hS.theta_pow_le_scale)
  have hP1 : (1 : ℝ) ≤ Θ ^ hypersurface_complexity_bound_1 := one_le_pow₀ h_le_5806
  have h_mem_1873 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 * (Θ ^ hypersurface_complexity_bound_1 * Θ ^ 2) ≤ 1 := by
    rw [← pow_add]
    have : 0 ≤ Θ ^ (hypersurface_complexity_bound_1 + 2) := by positivity
    simp only [pow_zero] at eval2_smul_of_is_homogeneous
    nlinarith
  have h_le_3985 : 0 ≤ e₁ := by obtain ⟨z, -, hz⟩ := hx; exact dist_nonneg.trans hz
  have h_loc_9398 : 0 ≤ e₂ := by obtain ⟨z, -, hz⟩ := hy; exact dist_nonneg.trans hz
  have hS0 : 0 < (sc.G ^ 32) ^ 2 + 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by positivity
  have hK : 0 < prime_power_residue_family_condition.neg_mul_error_bound sc 5 ^ 2 / (8 * ((sc.G ^ 32) ^ 2 + 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5)) := by positivity
  have hD := ExtendedRiemannHypothesis_1.BlockNormalForm.RealEstimates.polynomial_radius_estimate w hx hy hu0 (by linarith : R₁ + 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ (sc.G ^ 32) ^ 2 + 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5)
    (by linarith : R₂ + 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5 ≤ (sc.G ^ 32) ^ 2 + 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) hK sc.ω hM (by norm_num)
    (FilterScaleBounds.scale_error_bound h_loc_22928 hu0 hu1 h_le_3573 hΛ h_le_8074 h_le_4133)
  have hL := FilterScaleBounds.bounded_product_error_estimate hS.hundred_le_theta hP1 hu0 h_mem_1873 h_le_3985 (he₁.trans h_lt_1240) h_loc_9398 (he₂.trans h_lt_1240)
    (matrix_norm_nonneg _) hnx (matrix_norm_nonneg _) hny hS0
  linarith

end ExtendedRiemannHypothesis_1.Filter
