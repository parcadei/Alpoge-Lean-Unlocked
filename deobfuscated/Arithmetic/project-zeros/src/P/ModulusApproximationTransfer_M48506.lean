module

public import P.MulLogLeOfIndexLe_M05019
public import P.ExistsBoundedProjectiveScaling_M83858
public import P.PrimeParameterGrowthBound_M22193
public import P.ExponentLeSumExponentOfInjective_M98983
public import P.DegreeCostLeIterate_M60904
public import P.FilteredWeightApply_M38689
public import P.HeightBoundOfDegreewiseEstimate_M71475

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.FiniteResidueMeasure_3

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

set_option maxHeartbeats 800000 in
theorem logarithmic_error_estimate_1 {Θ T G N : ℝ} (hΘ : 100 ≤ Θ) (hT : Θ ^ 40 ≤ T) (hle_120 : T ≤ G) (hN1 : 1 ≤ N)
    (hN : N ≤ 3 * Θ ^ 2) :
    2 * (N * (1 * G + 2)) ≤ G ^ 2 ∧
      N * (1 * G) + 2000 * N * (N * (1 * G + 2)) * Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹)) ≤ G ^ 2 ∧
      20 * N * (1 * T⁻¹) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) := by
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have h_le_1350 : (0 : ℝ) < Θ ^ 2 := by positivity
  have h_le_6587 : Θ ^ 20 * Θ ^ 20 = Θ ^ 40 := by ring
  have h_loc_3391 : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 3
    norm_num at this ⊢; linarith
  have h7 : Θ ^ 7 ≤ Θ ^ 20 := pow_le_pow_right₀ h_le_5806 (by norm_num)
  have h_le_8626 : Θ ^ 2 * Θ ^ 3 ≤ Θ ^ 7 := by
    have : Θ ^ 2 * Θ ^ 3 = Θ ^ 5 := by ring
    rw [this]; exact pow_le_pow_right₀ h_le_5806 (by norm_num)
  have h_loc_7764 : Θ ^ 4 * Θ ^ 3 = Θ ^ 7 := by ring
  have h_le_1491 : Θ ^ 20 ≤ Θ ^ 40 := pow_le_pow_right₀ h_le_5806 (by norm_num)
  have adj_101 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hne_106 : 0 < G := lt_of_lt_of_le adj_101 hle_120
  have hsq : ∀ X : ℝ, Θ ^ 40 ≤ X → Θ ^ 20 ≤ Real.sqrt X := by
    intro X hX
    have h1 : Real.sqrt ((Θ ^ 20) ^ 2) = Θ ^ 20 := Real.sqrt_sq (by positivity)
    rw [← h1]
    exact Real.sqrt_le_sqrt (by nlinarith)
  set s := Real.sqrt G with h_arg_579
  have hss : s * s = G := Real.mul_self_sqrt hne_106.le
  have hs : Θ ^ 20 ≤ s := hsq G (hT.trans hle_120)
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have size_le_theta_pow : N ≤ Θ ^ 20 / 1000 := by nlinarith
  have h12 : 2 * (N * (1 * G + 2)) ≤ G ^ 2 := by
    have h_le_3485 : Θ ^ 20 ≤ G := by nlinarith
    have : 4 * N ≤ G := by nlinarith
    nlinarith
  refine ⟨h12, ?_, ?_⟩
  ·
    have h_loc_24386 : 0 < 2 * (N * (1 * G + 2)) / (1 * T⁻¹) := by positivity
    have hX : 2 * (N * (1 * G + 2)) / (1 * T⁻¹) ≤ G ^ 3 := by
      rw [one_mul (T⁻¹), div_inv_eq_mul]
      calc 2 * (N * (1 * G + 2)) * T ≤ G ^ 2 * G :=
            mul_le_mul h12 hle_120 adj_101.le (by positivity)
        _ = G ^ 3 := by ring
    have h_loc_23497 : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
    have h_le_7296 : Real.log G = 2 * Real.log s := by
      rw [← hss, Real.log_mul hs0.ne' hs0.ne']; ring
    have hL : Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹)) ≤ 6 * s := by
      calc _ ≤ Real.log (G ^ 3) := Real.log_le_log h_loc_24386 hX
        _ = 3 * Real.log G := by rw [Real.log_pow]; norm_num
        _ ≤ 6 * s := by rw [h_le_7296]; linarith
    have h_lt_325 : 0 ≤ Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹)) := by
      apply Real.log_nonneg
      rw [one_mul (T⁻¹), div_inv_eq_mul]
      have : (1 : ℝ) ≤ 2 * (N * (1 * G + 2)) := by nlinarith
      nlinarith
    have hN2 : N ^ 2 ≤ 9 * Θ ^ 4 := by nlinarith
    have h_le_4227 : (10 : ℝ) ^ 8 ≤ Θ ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4
      norm_num at this ⊢; linarith
    have h_loc_9582 : Θ ^ 4 * Θ ^ 4 ≤ Θ ^ 20 := by
      rw [← pow_add]; exact pow_le_pow_right₀ h_le_5806 (by norm_num)
    have h_mem_1729 : 432000 * N ^ 2 ≤ s := by
      have h1 : 432000 * N ^ 2 ≤ 3888000 * Θ ^ 4 := by linarith
      have h2 : 3888000 * Θ ^ 4 ≤ Θ ^ 4 * Θ ^ 4 := by
        have : (0 : ℝ) ≤ Θ ^ 4 := by positivity
        nlinarith
      linarith
    have differential_eq : 1 * G + 2 ≤ 2 * G := by nlinarith
    calc N * (1 * G) + 2000 * N * (N * (1 * G + 2)) * Real.log (2 * (N * (1 * G + 2)) / (1 * T⁻¹))
        ≤ N * G + 2000 * N * (N * (2 * G)) * (6 * s) := by
          have hB : 2000 * N * (N * (1 * G + 2)) ≤ 2000 * N * (N * (2 * G)) := by
            have h0 : 0 ≤ 2000 * N := by positivity
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left differential_eq (by positivity)) h0
          have e1 : N * (1 * G) = N * G := by ring
          exact add_le_add (le_of_eq e1) (mul_le_mul hB hL h_lt_325 (by positivity))
      _ = N * G + 24000 * (N ^ 2) * G * s := by ring
      _ ≤ G ^ 2 := by
          have h_le_7597 : Θ ^ 20 ≤ G := h_le_1491.trans (hT.trans hle_120)
          have polynomial_relations : N ≤ G / 2 := by linarith
          have h_loc_18399 : N * G ≤ G ^ 2 / 2 := by
            calc N * G ≤ (G / 2) * G := mul_le_mul_of_nonneg_right polynomial_relations hne_106.le
              _ = G ^ 2 / 2 := by ring
          have hm : 24000 * N ^ 2 * G * s ≤ G ^ 2 / 2 := by
            have h_loc_7837 : 24000 * N ^ 2 ≤ s / 2 := by linarith
            have : 24000 * N ^ 2 * s ≤ s * s / 2 := by
              calc 24000 * N ^ 2 * s ≤ (s / 2) * s := mul_le_mul_of_nonneg_right h_loc_7837 hs0.le
                _ = s * s / 2 := by ring
            calc 24000 * N ^ 2 * G * s = (24000 * N ^ 2 * s) * G := by ring
              _ ≤ (s * s / 2) * G := mul_le_mul_of_nonneg_right this hne_106.le
              _ = G ^ 2 / 2 := by rw [hss]; ring
          linarith
  ·
    have h1 : T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 4)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2 : T ^ (-(1 / 2 : ℝ)) = (Real.sqrt T)⁻¹ := by
      rw [Real.rpow_neg adj_101.le, ← Real.sqrt_eq_rpow]
    set t := Real.sqrt T with h_arg_10601
    have h_loc_16547 : t * t = T := Real.mul_self_sqrt adj_101.le
    have ht : Θ ^ 20 ≤ t := hsq T hT
    have exc_101 : 0 < t := lt_of_lt_of_le (by positivity) ht
    have h_le_6772 : (0 : ℝ) ≤ Θ ^ 20 := by positivity
    have h_le_5622 : 20 * N ≤ t := by linarith
    refine le_trans ?_ h1
    rw [h2]
    calc 20 * N * (1 * T⁻¹) = 20 * N / T := by ring
      _ ≤ t / T := div_le_div_of_nonneg_right h_le_5622 adj_101.le
      _ = t⁻¹ := by rw [← h_loc_16547, div_mul_eq_div_div, div_self exc_101.ne', one_div]


theorem large_scale_approximation_bound {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : NormalizedWeightCoordinates κ m → ℕ → ℝ → ℝ≥0} (J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q α.2) (a α)) {Θ : ℝ} (hΘ : 100 ≤ Θ)
    (hT : Θ ^ 40 ≤ sc.T) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q) (hB : siegel_uniformization_1 B) :
    w.WeightedFiberEstimate ((Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y B) (sc.G ^ 2) (sc.G ^ 2) (prime_power_residue_family_condition.neg_mul_error_bound sc 4) := by
  classical
  have hBc := (joint_iff_marginals_and_independence (E := fun α ω => B ω α)).1 hB
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := by linarith
  have hne_106 : 0 < sc.G := by linarith
  have hcard : Fintype.card (NormalizedWeightCoordinates κ m) = κ * (m + 1) := by simp [NormalizedWeightCoordinates]
  set N : ℝ := ((Fintype.card (NormalizedWeightCoordinates κ m) + 1 : ℕ) : ℝ) with h_loc_22791
  have hN1 : 1 ≤ N := by rw [h_loc_22791]; exact_mod_cast Nat.le_add_left 1 _
  have hN : N ≤ 3 * Θ ^ 2 := by
    rw [h_loc_22791, hcard]; push_cast
    have h_loc_8506 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
    nlinarith
  obtain ⟨h1, h2, h3⟩ := logarithmic_error_estimate_1 hΘ hT hle_120 hN1 hN
  have hA1 : (1 : ℝ) ≤ 2 * (N * (1 * sc.G + 2)) := by nlinarith
  have h_loc_9650 : 1 ≤ 2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹) := by
    rw [one_mul (sc.T⁻¹), div_inv_eq_mul]
    exact one_le_mul_of_one_le_of_one_le hA1 (by linarith)
  have h_lt_325 := Real.log_nonneg h_loc_9650
  have h_ne_zero_173 : 0 ≤ N * (1 * sc.G) + 2000 * N * (N * (1 * sc.G + 2)) *
      Real.log (2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹)) := by positivity
  have h_loc_18399 : N * (1 * sc.G + 2) ≤ sc.G ^ 2 := by linarith
  have h_le_842 : N ≤ sc.G := by
    have : N * sc.G ≤ sc.G * sc.G := by nlinarith
    exact le_of_mul_le_mul_right this hne_106
  have size_le_theta_pow : N ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by linarith) h_le_842 3
  have he1 : sc.e ≤ 1 := sc.linear_count_le_log_cube.trans (by rw [div_le_one adj_101]; linarith)
  have hΛ : 8 * (N * (1 * sc.G + 2)) * N ^ 3 * (N * (1 * sc.G) + 2000 * N * (N * (1 * sc.G + 2)) *
      Real.log (2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹))) / 1 ^ 3 ≤ sc.ω.Λ := by
    rw [one_pow, div_one]
    calc 8 * (N * (1 * sc.G + 2)) * N ^ 3 * (N * (1 * sc.G) + 2000 * N * (N * (1 * sc.G + 2)) *
          Real.log (2 * (N * (1 * sc.G + 2)) / (1 * sc.T⁻¹)))
        ≤ 8 * sc.G ^ 2 * sc.G ^ 3 * sc.G ^ 2 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h_loc_18399 (by norm_num)) size_le_theta_pow (by positivity)
            (by positivity)) h2 h_ne_zero_173 (by positivity)
      _ = 8 * sc.G ^ 7 := by ring
      _ ≤ sc.G ^ 13 * sc.G ^ 7 := by
          have : (8 : ℝ) ≤ sc.G ^ 13 := le_trans (by linarith) (le_self_pow₀ continuous_matrix_eq (by norm_num))
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = sc.G ^ 20 := by ring
      _ ≤ (sc.G / sc.e) ^ 20 := pow_le_pow_left₀ hne_106.le (le_div_self hne_106.le sc.ramification_index_pos he1) 20
      _ ≤ sc.ω.Λ := sc.bound_trans_eq
  have hx := ExtendedRiemannHypothesis_1.FiniteEventMeasure.polynomial_parameter_estimate (fun α => (J α).Y fun o => B o α) (fun _ => (1 : ℝ≥0)) 1 le_rfl
    (fun _ => le_rfl) sc.ω continuous_matrix_eq (inv_pos.2 adj_101)
    (by rw [NNReal.coe_one, one_mul]; exact inv_le_one_of_one_le₀ (by linarith))
    (fun α => (J α).mean _ (hBc.1 α))
    (fun α => by
      obtain ⟨y, hy, hd⟩ := (J α).approx _ (hBc.1 α)
      exact ⟨y, hy, hd.trans (sc.linear_count_le_log_cube.trans_eq (one_div _))⟩)
    (by simp only [NNReal.coe_one]; exact hΛ)
  simp only [NNReal.coe_one] at hx
  have hpi : (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100).Y B =
      prime_power_fiber_scaling_finset_sum Finset.univ fun α => (1 : ℝ≥0) • (J α).Y fun o => B o α := by
    simp only [one_smul]; rfl
  rw [hpi]
  obtain ⟨y, hy, hd⟩ := hx
  exact ⟨y, hy.mono h1 h2, hd.trans h3⟩

theorem modulus_approximation_transfer (hH : galois_field_measure_condition) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : RationalUltrascale, RationalMatrixAlgebraConditions c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], denominator_growth_condition ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.InvariantPairApproximation sc' (Q' i) (Cone.pri_103 sc'.n ((finite_ball_region g i₀ kl linear_approximation_filter).indicator fun _ => (1 : ℝ≥0))),
    ∀ J' : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q' α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α),
    ∀ B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q', siegel_uniformization_1 B →
      (∃ R has_normalized_inverse_data e : ℝ, w.WeightedFiberEstimate ((invariant_family_of_indicator (κ := κ) ϖ R' K).Y B) R has_normalized_inverse_data e ∧ R ≤ sc.G ^ 64 ∧ has_normalized_inverse_data ≤ sc.G ^ 64 ∧ e ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4) ∧
      (∃ R has_normalized_inverse_data e : ℝ, w.WeightedFiberEstimate ((Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100).Y B) R has_normalized_inverse_data e ∧ R ≤ sc.G ^ 2 ∧ has_normalized_inverse_data ≤ sc.G ^ 2 ∧ e ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4) ∧
      isi_100 ((invariant_family_of_indicator (κ := κ) ϖ R' K).Y B) ≤ Θ ^ C ∧ isi_100 ((Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100).Y B) ≤ Θ ^ C := by
  obtain ⟨complex_of_rooted_direction_system, hcx⟩ := ModularLogChoice.exists_finite_ball_scale_threshold
  refine ⟨6, complex_of_rooted_direction_system + 42, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS R' hR1 h_le_389 sc' hle_121 hω hT hG hn Q' _ hQ h_loc_2990 K J' B hB
  have h_loc_7180 := hE.exists_small_power_specialization
  have hΘ := hS.hundred_le_theta
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_loc_10017 : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.index_le_radius).trans hS.r_le
  have h_loc_18456 : ∀ k, k ≤ complex_of_rooted_direction_system + 42 → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ h_le_5806 hk).trans hS.theta_pow_le_scale
  obtain ⟨⟨⟨-, -⟩, hK, h_loc_12435, h_loc_22088, -⟩, -, -, -⟩ := hE
  have pol_110 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hme_102 : sc.T ^ 2 ≤ sc.T ^ (complex_of_rooted_direction_system + 42) := pow_le_pow_right₀ (by linarith) (by omega)
  have hβ : sc.T ^ 2 ≤ g.β := hme_102.trans h_loc_22088
  have he1 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.inv_sq_pos.le; positivity)
  have h_le_1624 : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.mpr ?_) h_loc_12435
    have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right i₀ linear_approximation_filter).trans hS.index_add_offset_le
    exact mul_le_mul_of_nonneg_right this g.inv_sq_pos.le
  have h_le_632 : sc'.T ≤ ϖ := by
    rw [hT, hS.radius_eq_scaled_exp]
    have : sc.T ≤ 2 / 5 * g.β := by nlinarith
    nlinarith
  have h_loc_6679 : (ϖ : ℝ) ≤ g.β * sc'.T := by
    rw [hT, hS.radius_eq_scaled_exp]
    have h_ne_zero_1056 : 0 ≤ g.β := g.beta_condition.le
    nlinarith
  have h_loc_8098 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hx := hcx w sc' g (hle_121.mono (by omega)) Θ hΘ (by rw [hT]; exact h_loc_18456 complex_of_rooted_direction_system (by omega)) κ m hS.one_le_m h_loc_10017
    hS.kappa_le_theta ϖ R' h_le_632 h_loc_6679 (by rw [hG]; exact hR1) (by rw [hG]; exact h_le_389) Q'
    (by rw [hT]; exact hQ.mono (pow_le_pow_right₀ h_loc_8098 (by omega))) (by rw [hT]; exact h_loc_2990) _ K B hB
  have hlo_101 : prime_power_residue_family_condition.neg_mul_error_bound sc' 4 = prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; rw [hT]
  rw [hG, hlo_101] at hx
  have hp := large_scale_approximation_bound J' hΘ (h_loc_18456 40 (by omega)) hS.kappa_le_theta h_loc_10017 B hB
  have hxn := ModularDistribution_3.residue_scale_transfer hS hle_121.exists_small_power_specialization hn (by rw [hT] at h_le_632; linarith) R' K B hB
  have hpn := ResidueSetMeasure.approximation_family_estimate h_loc_7180 hS J' B hB
  exact ⟨⟨_, _, _, hx, le_rfl, le_rfl, le_rfl⟩, ⟨_, _, _, hp, le_rfl, le_rfl, le_rfl⟩, hxn,
    hpn.trans (pow_le_pow_right₀ h_le_5806 (by norm_num))⟩

end ExtendedRiemannHypothesis_1.Filter.FiniteResidueMeasure_3
