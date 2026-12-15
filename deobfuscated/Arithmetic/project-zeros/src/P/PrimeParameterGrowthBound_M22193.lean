module

public import P.MulLogLeOfIndexLe_M05019
public import P.NegMulErrorBound_M48366
public import P.QuadraticRootHeightBound_M80471
public import P.BoundedParameterSmulEstimate_M92064
public import P.HeightBoundOfDegreewiseEstimate_M71475

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ModularLogChoice

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

private theorem denominator_growth_of_bound {m : ℕ} {K K' : ℝ} (hK : K' ≤ K) {Q : Fin (m + 1) → ℕ} (h : denominator_growth_condition K Q) :
    denominator_growth_condition K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  have : (0 : ℝ) ≤ ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l := by positivity
  exact mul_le_mul_of_nonneg_left hK this

private theorem weighted_sum_le_of_margin {G m σ : ℝ} (hG : 10 ^ 4 ≤ G) (h_le_6811 : m ≤ G) (hσ : 1 ≤ σ)
    (h_le_1516 : σ ≤ 3 * G ^ 3) :
    G ^ 10 + 20 * (5 * m) * σ * (1 + Real.log (σ / (1 / (2 * G ^ 10)))) + 2 * (1 / (8 * (2 * G ^ 10)))
      ≤ 2 * G ^ 10 := by
  have hne_106 : 0 < G := by linarith
  have continuous_matrix_eq : (1 : ℝ) ≤ G := by linarith
  have h_le_7418 : 0 < G ^ 10 := by positivity
  have hx : σ / (1 / (2 * G ^ 10)) = σ * (2 * G ^ 10) := by field_simp
  have hx0 : 0 < σ * (2 * G ^ 10) := by positivity
  have h_le_8727 : σ * (2 * G ^ 10) ≤ G ^ 14 := by
    have h1 : σ * (2 * G ^ 10) ≤ 3 * G ^ 3 * (2 * G ^ 10) := mul_le_mul_of_nonneg_right h_le_1516 (by positivity)
    have h2 : 3 * G ^ 3 * (2 * G ^ 10) = 6 * G ^ 13 := by ring
    have h3 : 6 * G ^ 13 ≤ G * G ^ 13 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 : G * G ^ 13 = G ^ 14 := by ring
    linarith
  have exh_100 : Real.log (σ / (1 / (2 * G ^ 10))) ≤ 14 * G := by
    rw [hx]
    calc Real.log (σ * (2 * G ^ 10)) ≤ Real.log (G ^ 14) := Real.log_le_log hx0 h_le_8727
      _ = 14 * Real.log G := by rw [Real.log_pow]; norm_num
      _ ≤ 14 * G := by linarith [Real.log_le_sub_one_of_pos hne_106]
  have hle_124 : 0 ≤ Real.log (σ / (1 / (2 * G ^ 10))) := by
    rw [hx]; apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le hσ (by have := one_le_pow₀ (n := 10) continuous_matrix_eq; linarith)
  have hA : 20 * (5 * m) * σ ≤ 300 * G ^ 4 := by
    have : m * σ ≤ G * (3 * G ^ 3) := mul_le_mul h_le_6811 h_le_1516 (by linarith) hne_106.le
    nlinarith
  have hB : 20 * (5 * m) * σ * (1 + Real.log (σ / (1 / (2 * G ^ 10)))) ≤ 300 * G ^ 4 * (15 * G) := by
    apply mul_le_mul hA (by linarith) (by linarith) (by positivity)
  have real_log_identity : (10 : ℝ) ^ 20 ≤ G ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num) hG 5
    norm_num at this ⊢; linarith
  have hC : 300 * G ^ 4 * (15 * G) ≤ G ^ 10 / 2 := by
    have e1 : 300 * G ^ 4 * (15 * G) = 4500 * G ^ 5 := by ring
    have e2 : G ^ 10 = G ^ 5 * G ^ 5 := by ring
    rw [e1, e2]; nlinarith
  have hD : 2 * (1 / (8 * (2 * G ^ 10))) ≤ G ^ 10 / 2 := by
    have : 2 * (1 / (8 * (2 * G ^ 10))) ≤ 1 := by
      rw [div_eq_mul_inv]; have : (8 * (2 * G ^ 10))⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    nlinarith
  linarith

private theorem prime_parameter_growth_bound {G : ℝ} (hG : 10 ^ 4 ≤ G) :
    G ^ 10 + (2 * G ^ 10) ^ 6 * Real.log ((2 * G ^ 10) ^ 8) ≤ G ^ 64 := by
  have hne_106 : 0 < G := by linarith
  have continuous_matrix_eq : (1 : ℝ) ≤ G := by linarith
  have h2 : 2 * G ^ 10 ≤ G ^ 11 := by
    have : 2 * G ^ 10 ≤ G * G ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e : G * G ^ 10 = G ^ 11 := by ring
    linarith
  have exh_100 : Real.log ((2 * G ^ 10) ^ 8) ≤ 88 * G := by
    rw [Real.log_pow]
    have : Real.log (2 * G ^ 10) ≤ Real.log (G ^ 11) := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at this
    have hl := Real.log_le_sub_one_of_pos hne_106
    push_cast at this ⊢
    nlinarith
  have hp : (2 * G ^ 10) ^ 6 = 64 * G ^ 60 := by ring
  have hp0 : 0 ≤ (2 * G ^ 10) ^ 6 := by positivity
  have lift_compatibility_1 : (10 : ℝ) ^ 12 ≤ G ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hG 3
    norm_num at this ⊢; linarith
  calc G ^ 10 + (2 * G ^ 10) ^ 6 * Real.log ((2 * G ^ 10) ^ 8)
      ≤ G ^ 10 + 64 * G ^ 60 * (88 * G) := by rw [hp] at hp0 ⊢; nlinarith
    _ ≤ G ^ 64 := by
      have e1 : G ^ 64 = G ^ 61 * G ^ 3 := by ring
      have e2 : G ^ 10 ≤ G ^ 61 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
      have spe_100 : 0 ≤ G ^ 61 := by positivity
      have finite_prime_condition_of_max_valuation_diff : 64 * G ^ 60 * (88 * G) = 5632 * G ^ 61 := by ring
      rw [e1, finite_prime_condition_of_max_valuation_diff]; nlinarith

private theorem exists_discriminant_log_bound {T G m : ℝ} (hT : 10 ^ 8 ≤ T) (hle_120 : T ≤ G) (h_le_4108 : m ≤ T) :
    100 / T + 5 * m * (1 / (2 * G ^ 10)) + 3 * (1 / (8 * (2 * G ^ 10))) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) := by
  have adj_101 : 0 < T := by linarith
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have continuous_matrix_eq : (1 : ℝ) ≤ G := by linarith
  have h_le_7418 : T ^ 3 ≤ G ^ 10 := by
    have h1 : T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ adj_101.le hle_120 3
    have h2 : G ^ 3 ≤ G ^ 10 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
    linarith
  have combined_bound_eq : 5 * T ^ 2 ≤ T ^ 3 := by
    have e : T ^ 3 = T * T ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h_le_1621 : m * T ≤ T ^ 2 := by
    have e : T ^ 2 = T * T := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right h_le_4108 adj_101.le
  have a1 : 5 * m * (1 / (2 * G ^ 10)) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) adj_101]
    nlinarith
  have a2 : 3 * (1 / (8 * (2 * G ^ 10))) ≤ 1 / T := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) adj_101]
    nlinarith
  have h1 : T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) :=
    Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h2 : T ^ (-(1 / 2 : ℝ)) = (Real.sqrt T)⁻¹ := by
    rw [Real.rpow_neg adj_101.le, ← Real.sqrt_eq_rpow]
  set t := Real.sqrt T with h_arg_10601
  have h_loc_16547 : t * t = T := Real.mul_self_sqrt adj_101.le
  have exc_101 : 0 < t := Real.sqrt_pos.mpr adj_101
  have ht : 102 ≤ t := by nlinarith
  have h3 : 100 / T + 1 / T + 1 / T ≤ t⁻¹ := by
    have e : 100 / T + 1 / T + 1 / T = 102 / T := by ring
    rw [e, ← h_loc_16547, div_le_iff₀ (by positivity)]
    field_simp
    linarith
  linarith

theorem exists_finite_ball_scale_threshold : ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R' : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R' →
      (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], denominator_growth_condition ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (K : ∀ i, w.InvariantPairApproximation sc (Q i) a) (B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q), siegel_uniformization_1 B →
      w.WeightedFiberEstimate ((invariant_family_of_indicator (κ := κ) ϖ R' K).Y B) (sc.G ^ 64) (sc.G ^ 64) (prime_power_residue_family_condition.neg_mul_error_bound sc 4) := by
  obtain ⟨c₀, hc₀⟩ := ExtendedRiemannHypothesis_1.Filter.PrimeConfiguration.exists_uniform_radius_threshold
  refine ⟨c₀ + 13000, ?_⟩
  intro w sc g h_le_4956 Θ hΘ theta_pow_le_scale_1 κ m hm h_loc_10017 h_loc_6687 ϖ R' h_le_632 h_loc_6679 h_loc_5993 h_loc_19021 Q _ hQ h_le_6758 a K B hB
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have h_le_3079 : Θ ^ c₀ ≤ sc.T := (pow_le_pow_right₀ h_le_5806 (by omega)).trans theta_pow_le_scale_1
  have h_loc_20097 : (10 : ℝ) ^ 8 ≤ sc.T := by
    have h1 : Θ ^ 4 ≤ Θ ^ (c₀ + 13000) := pow_le_pow_right₀ h_le_5806 (by omega)
    have h2 : (100 : ℝ) ^ 4 ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) hΘ 4
    norm_num at h2 ⊢; linarith
  have integral_extension_eq : (10 : ℝ) ^ 4 ≤ sc.G := by linarith
  have hne_106 : 0 < sc.G := by linarith
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := by linarith
  have h_le_2901 : Θ ≤ sc.T := by
    have : Θ ≤ Θ ^ (c₀ + 13000) := le_self_pow₀ h_le_5806 (by omega)
    linarith
  have h_loc_8632 : RationalMatrixAlgebraConditions c₀ sc g := h_le_4956.mono (by omega)
  have h_loc_10926 : denominator_growth_condition ((g.β * sc.T) ^ c₀) Q :=
    denominator_growth_of_bound (pow_le_pow_right₀ h_le_4956.one_le_beta_mul_scale (by omega)) hQ
  obtain ⟨hA, -⟩ := hc₀ w sc g h_loc_8632 Θ hΘ h_le_3079 κ m hm h_loc_10017 h_loc_6687 ϖ R' h_le_632 h_loc_6679 h_loc_5993 h_loc_19021 Q h_loc_10926 h_le_6758 a K B hB
  set G := sc.G with h_loc_7129
  set S₁ : ℝ := 2 * G ^ 10 with hS₁
  set σ : ℝ := 1 + (κ : ℝ) * ((m : ℝ) + 1) * sc.T ^ (1 / 1000 : ℝ) with h_arg_14565
  have h_lt_325 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg adj_101.le _
  have h_ne_zero_522 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ sc.T) (by norm_num : (1 / 1000 : ℝ) ≤ 1)
    simpa using this
  have hσ1 : 1 ≤ σ := by have : (0 : ℝ) ≤ (κ : ℝ) * ((m : ℝ) + 1) * sc.T ^ (1 / 1000 : ℝ) := by positivity
                         linarith
  have h_le_1516 : σ ≤ 3 * G ^ 3 := by
    have hk : (κ : ℝ) ≤ sc.T := h_loc_6687.trans h_le_2901
    have hm1 : (m : ℝ) + 1 ≤ 2 * sc.T := by linarith
    have h1 : (κ : ℝ) * ((m : ℝ) + 1) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T * (2 * sc.T) * sc.T := by
      apply mul_le_mul (mul_le_mul hk hm1 (by positivity) adj_101.le) h_ne_zero_522 h_lt_325 (by positivity)
    have h2 : sc.T * (2 * sc.T) * sc.T ≤ 2 * G ^ 3 := by
      have : sc.T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ adj_101.le hle_120 3
      nlinarith
    have h3 : (1 : ℝ) ≤ G ^ 3 := one_le_pow₀ continuous_matrix_eq
    linarith
  have hcard : Real.log (Fintype.card (has_bounded_valuation_representation (κ := κ) Q)) ≤ σ ^ 2 := by
    have h1 : (Fintype.card (has_bounded_valuation_representation (κ := κ) Q) : ℝ) = ∏ α : NormalizedWeightCoordinates κ m, (Q α.2 : ℝ) := by
      simp [has_bounded_valuation_representation, Fintype.card_pi, ZMod.card]
    rw [h1, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α.2))]
    have h2 : ∑ α : NormalizedWeightCoordinates κ m, Real.log (Q α.2) ≤ ∑ _α : NormalizedWeightCoordinates κ m, sc.T ^ (1 / 1000 : ℝ) :=
      Finset.sum_le_sum fun α _ => (h_le_6758 α.2).trans (by linarith)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul] at h2
    push_cast at h2
    nlinarith
  have hS0 : 0 < S₁ := by positivity
  have h_le_5658 : G ≤ G ^ 3 := le_self_pow₀ continuous_matrix_eq (by norm_num)
  have lift_compatibility_1 : (10 : ℝ) ^ 12 ≤ G ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) integral_extension_eq 3
    norm_num at this ⊢; linarith
  have h_le_1547 : 4 * G ^ 3 ≤ G ^ 10 := by
    have e : G ^ 10 = G ^ 7 * G ^ 3 := by ring
    have h7 : G ≤ G ^ 7 := le_self_pow₀ continuous_matrix_eq (by norm_num)
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have valuation_extension_6 : 8 * G ^ 3 ≤ S₁ := by rw [hS₁]; linarith
  have hr : FiniteIndexData.FiniteResidueWeights_1.FiniteMeasureScaleBounds (S₁ ^ 8) S₁ (1 / S₁) := by
    refine ⟨?_, le_rfl, ?_, ?_, ⟨sc.ω, ?_⟩⟩
    · linarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    · rw [div_le_one (by positivity)]; linarith
    · have h1 : S₁ ^ 8 ≤ G ^ 81 := by
        have e : G ^ 81 = G * (G ^ 10) ^ 8 := by ring
        have e2 : S₁ ^ 8 = 2 ^ 8 * (G ^ 10) ^ 8 := by rw [hS₁]; ring
        rw [e, e2]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : (S₁ ^ 8) ^ 140 ≤ (G ^ 81) ^ 140 := pow_le_pow_left₀ (by positivity) h1 140
      have h3 : (G ^ 81) ^ 140 ≤ G ^ (c₀ + 13000) := by
        rw [← pow_mul]; exact pow_le_pow_right₀ continuous_matrix_eq (by omega)
      exact h2.trans (h3.trans h_le_4956.bound_trans_eq)
  have hθ : ((5 * (m : ℝ≥0) : ℝ≥0) : ℝ) ≤ S₁ := by
    push_cast
    have : (m : ℝ) ≤ G := h_loc_10017.trans (h_le_2901.trans hle_120)
    linarith
  have h_le_6811 : (m : ℝ) ≤ G := h_loc_10017.trans (h_le_2901.trans hle_120)
  have hR := weighted_sum_le_of_margin integral_extension_eq h_le_6811 hσ1 h_le_1516
  have key := FiniteIndexData.FiniteResidueWeights_1.bounded_parameter_smul_estimate hr (η := 1 / (8 * S₁)) le_rfl
    (by rw [div_le_one (by positivity)]; linarith) hB
    ((siegel_family_average ϖ R' fun v => siegel_family_of_pair_approximations (κ := κ) K v).fix B hB) (5 * (m : ℝ≥0)) hθ hσ1 (by linarith) hcard hA
    (by push_cast; linarith)
    (by have : G ^ 10 ≤ S₁ ^ 8 / 4 := by
          have e : S₁ ^ 8 / 4 = 64 * (G ^ 10) ^ 8 := by rw [hS₁]; ring
          rw [e]; nlinarith [one_le_pow₀ (n := 10) continuous_matrix_eq, one_le_pow₀ (n := 7) (one_le_pow₀ (n := 10) continuous_matrix_eq),
            (by ring : (G ^ 10) ^ 8 = G ^ 10 * (G ^ 10) ^ 7)]
        exact this)
  refine FlatUltrafilterModel.WeightedFiberEstimate.mono w key ?_ ?_ ?_
  · push_cast
    have : S₁ ≤ G ^ 64 := by
      have e : G ^ 64 = G ^ 54 * G ^ 10 := by ring
      have h_loc_16838 : G ≤ G ^ 54 := le_self_pow₀ continuous_matrix_eq (by norm_num)
      rw [hS₁, e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · exact prime_parameter_growth_bound integral_extension_eq
  · push_cast
    exact exists_discriminant_log_bound h_loc_20097 hle_120 (h_loc_10017.trans h_le_2901)

end ExtendedRiemannHypothesis_1.Filter.ModularLogChoice
