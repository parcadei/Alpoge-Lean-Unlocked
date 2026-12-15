module

public import P.EqZeroOfGridVanishing_M91130
public import P.ExistsUniformNodeBound_M84754
public import P.CartierImageOfWeightedFiber_M35879
public import P.SeparatedScaleHeightBound_M19922
public import P.NormFinsetSumLe_M91638
public import P.LogCardEquivariantMapsLe_M36145
public import P.RealParameterBound_M10060
public import P.LogTermsLeFractionalPowers_M01410

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.SignedPairingIdentities

set_option maxHeartbeats 800000 in
theorem height_1 (hH : com_125.galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∀ BoundedProjectionData cs : ℕ, ∃ C : ℕ, ∀ CompatibleRealComplexCoordinates : ℕ, ∃ c : ℕ, ∀ (B x : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale)
    (h η ε Θ : ℝ) (m κ kl linear_approximation_filter N R : ℕ) [NeZero N], ∀ hS : ModularScaleParameters ce C c B x sc h η ε Θ m κ kl linear_approximation_filter N R,
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), weight_encoding_condition BoundedProjectionData 𝓔 N → (R : ℝ) ≤ nonnegative_scale_2 h * Θ ^ CompatibleRealComplexCoordinates →
      cartier_image_condition (lattice_span_locus_mono (w := w) 𝓔 N (nonnegative_scale_2 h) R) (Θ ^ (CompatibleRealComplexCoordinates + C))
        (C * nonnegative_scale_2 h * m ^ 2 * (κ * (m + 1) * (Real.log N + C * m + C * Real.log (κ * m))) + sc.T ^ c)
        (sc.T ^ (-(49 / 50 : ℝ))) := by
  obtain ⟨ChainMatrixConditions, h_le_1441, hf⟩ := FiniteEnumeration_14.exists_uniform_fiber_constant
  obtain ⟨SeparatingPolynomialData, h_arg_7249, hu⟩ := matrix_family_prime_weight_condition.ConeIndexMatrix.exists_separated_scale_constant
  refine ⟨0, fun ce _ BoundedProjectionData _ => ⟨⌈ChainMatrixConditions⌉₊ + 18 * ⌈SeparatingPolynomialData⌉₊ + BoundedProjectionData + 20, fun CompatibleRealComplexCoordinates => ⟨CompatibleRealComplexCoordinates + 1300, ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl linear_approximation_filter N R _ hS 𝓔 h_arg_9053 hR
  have projective_scalar_extension : ((⌈ChainMatrixConditions⌉₊ + 18 * ⌈SeparatingPolynomialData⌉₊ + BoundedProjectionData + 20 : ℕ) : ℝ) = (⌈ChainMatrixConditions⌉₊ : ℝ) + 18 * (⌈SeparatingPolynomialData⌉₊ : ℝ) + BoundedProjectionData + 20 := by
    push_cast; ring
  have h_ne_zero_1129 : ChainMatrixConditions ≤ (⌈ChainMatrixConditions⌉₊ : ℝ) := Nat.le_ceil ChainMatrixConditions
  have h_le_2869 : SeparatingPolynomialData ≤ (⌈SeparatingPolynomialData⌉₊ : ℝ) := Nat.le_ceil SeparatingPolynomialData
  have hn1 : (0 : ℝ) ≤ (⌈ChainMatrixConditions⌉₊ : ℝ) := Nat.cast_nonneg _
  have hn2 : (0 : ℝ) ≤ (⌈SeparatingPolynomialData⌉₊ : ℝ) := Nat.cast_nonneg _
  have hn3 : (0 : ℝ) ≤ (BoundedProjectionData : ℝ) := Nat.cast_nonneg _
  have h_loc_16224 := hS.finite_weight_condition_5
  rw [projective_scalar_extension] at h_loc_16224
  have h_le_2471 : ChainMatrixConditions ≤ Θ := by linarith
  have h_le_8135 : 18 * SeparatingPolynomialData ≤ Θ := by linarith
  have h_loc_1322 : (BoundedProjectionData : ℝ) + 2 ≤ Θ := by linarith
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hS.hundred_le_theta
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have h_le_999 : ∀ k : ℕ, k ≤ CompatibleRealComplexCoordinates + 1300 → Θ ^ k ≤ sc.T := fun k hk =>
    (pow_le_pow_right₀ h_le_5806 hk).trans hS.finite_family_condition_35
  have h_mem_1604 : ∀ k : ℕ, k ≤ CompatibleRealComplexCoordinates + 1300 → sc.T ^ k ≤ sc.T ^ (CompatibleRealComplexCoordinates + 1300) := fun k hk =>
    pow_le_pow_right₀ pol_110 hk
  have h_loc_2794 : sc.T ≤ h := (show sc.T ≤ sc.T ^ (CompatibleRealComplexCoordinates + 1300) by simpa using h_mem_1604 1 (by omega)).trans hS.exists_normal_closure_valuations.scale_pow_le_2
  have h_le_3732 : (1 : ℝ) ≤ h := by linarith
  have log_height_linear_family : (0 : ℝ) < h := by linarith
  have h_loc_7722 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
  have h_le_2736 : Real.log (h * sc.T) ≤ Θ := hS.linear_relation
  have h_le_4130 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg h_loc_7722
  have h_loc_4601 : Real.log sc.T ≤ Θ := le_trans (Real.log_le_log adj_101 (le_mul_of_one_le_left adj_101.le h_le_3732)) h_le_2736
  have h_ne_zero_849 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have theta_pow_le_scale_1 : Θ ≤ sc.T := by simpa using h_le_999 1 (by omega)
  have h_le_1350 : Θ ^ 2 ≤ sc.T := h_le_999 2 (by omega)
  have h_loc_3391 : Θ ^ 3 ≤ sc.T := h_le_999 3 (by omega)
  have h_le_5249 : 5 + Θ ≤ sc.T := by
    have a : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ h_le_3767.le
    linarith [show Θ ^ 2 = Θ * Θ from sq Θ]
  have h_le_1837 : Θ ^ 5 ≤ sc.T := h_le_999 5 (by omega)
  have h_ne_zero_1243 : (10 : ℝ) ^ 10 ≤ sc.T := by
    have : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
    norm_num at this ⊢; linarith
  have hϖ : (nonnegative_scale_2 h : ℝ) = 2 / 5 * h := by
    rw [nonnegative_scale_2, Real.coe_toNNReal _ (by positivity)]
  have h_loc_19816 : (1 : ℝ≥0) ≤ nonnegative_scale_2 h := by
    rw [← NNReal.coe_le_coe, hϖ]; push_cast; linarith
  have h_loc_13257 : (1 : ℝ) ≤ nonnegative_scale_2 h := by exact_mod_cast h_loc_19816
  have h_ne_zero_1094 : (0 : ℝ) < nonnegative_scale_2 h := by linarith
  have h_le_5519 : (nonnegative_scale_2 h : ℝ) ≤ h := by rw [hϖ]; linarith
  have h_loc_347 : 1 / (nonnegative_scale_2 h : ℝ) ≤ 3 * sc.T⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ h_ne_zero_1094 adj_101, hϖ]; linarith
  have h_loc_7253 : 1 / (nonnegative_scale_2 h : ℝ) ≤ 1 := by rw [div_le_one h_ne_zero_1094]; exact h_loc_13257
  have h_le_3822 : sc.T ≤ 3 * (nonnegative_scale_2 h : ℝ) := by rw [hϖ]; linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
  have h_loc_10017 : (m : ℝ) ≤ Θ := hS.log_eq
  have h_loc_6687 : (κ : ℝ) ≤ Θ := hS.local_log_condition
  have h_le_6600 : 1 ≤ κ := by
    have hε := hS.ε_pos
    have h_loc_13060 : 1 ≤ ε⁻¹ := by rw [← one_div, le_div_iff₀ hε]; linarith [hS.epsilon_le_one_div_hundred]
    have h1 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ h_loc_13060
    have h2 : (1 : ℝ) ≤ κ := by rw [hS.kappa_eq_ceil_inv_sq]; exact h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have h_le_1469 : (1 : ℝ) ≤ κ := by exact_mod_cast h_le_6600
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have h_ne_zero_180 : Real.log N ≤ Θ := hS.period_index_le_exp
  have h_ne_zero_58 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have h_loc_14540 : (1 : ℝ) ≤ κ * m := one_le_mul_of_one_le_of_one_le h_le_1469 hm1
  have h_le_5351 : 0 ≤ Real.log (κ * m) := Real.log_nonneg h_loc_14540
  have h_le_2018 : Real.log (κ * m) ≤ Θ ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < κ * m)
    have h2 : (κ : ℝ) * m ≤ Θ * Θ := mul_le_mul h_loc_6687 h_loc_10017 (by linarith) (by linarith)
    have e : Θ ^ 2 = Θ * Θ := sq Θ
    linarith
  have h_loc_9819 := NonnegativeRealBounds_2.projection_weight_bound hΘ hn3 h_loc_1322 hm1 h_loc_10017 h_le_1469 h_loc_6687 h_ne_zero_58 h_ne_zero_180 h_le_5351 h_le_2018
  have h_le_5310 : 0 ≤ (κ : ℝ) * (m + 1) * (Real.log N + (BoundedProjectionData + 2) * m + (BoundedProjectionData + 2) * Real.log (κ * m)) := by
    have a1 := mul_nonneg (by positivity : (0 : ℝ) ≤ (BoundedProjectionData : ℝ) + 2) h_le_5351
    have a2 := mul_nonneg (by positivity : (0 : ℝ) ≤ (BoundedProjectionData : ℝ) + 2) (by positivity : (0 : ℝ) ≤ (m : ℝ))
    exact mul_nonneg (by positivity) (by linarith)
  obtain ⟨σ, h_loc_6959⟩ : ∃ σ : ℝ, σ = Real.sqrt
      ((κ : ℝ) * (m + 1) * (Real.log N + (BoundedProjectionData + 2) * m + (BoundedProjectionData + 2) * Real.log (κ * m)) + 1) := ⟨_, rfl⟩
  have h_loc_1065 : σ ^ 2 =
      (κ : ℝ) * (m + 1) * (Real.log N + (BoundedProjectionData + 2) * m + (BoundedProjectionData + 2) * Real.log (κ * m)) + 1 := by
    rw [h_loc_6959]; exact Real.sq_sqrt (by linarith)
  have hσ1 : 1 ≤ σ := by
    rw [h_loc_6959]; simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤
      (κ : ℝ) * (m + 1) * (Real.log N + (BoundedProjectionData + 2) * m + (BoundedProjectionData + 2) * Real.log (κ * m)) + 1)
  have h_loc_18126 : σ ≤ Θ ^ 3 := by
    rw [h_loc_6959]
    calc _ ≤ Real.sqrt ((Θ ^ 3) ^ 2) := Real.sqrt_le_sqrt h_loc_9819
      _ = Θ ^ 3 := Real.sqrt_sq (by positivity)
  have h_loc_23734 : σ ≤ sc.T := h_loc_18126.trans h_loc_3391
  have h_le_1106 : σ ≤ sc.T ^ 2 := h_loc_23734.trans (le_self_pow₀ pol_110 (by norm_num))
  have hcard : Real.log (Fintype.card (EquivariantDomainMap 𝓔 N)) ≤ σ ^ 2 := by
    rw [h_loc_1065]
    have := WeightCongruences.log_card_equivariant_maps_le BoundedProjectionData 𝓔 N hS.m_pos h_le_6600 h_arg_9053
    linarith
  have h_le_3762 : 0 ≤ Real.log (σ / sc.T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hσ1 pol_110)
  have h_le_5840 : Real.log (σ / sc.T⁻¹) ≤ 2 * Θ := by
    rw [div_inv_eq_mul]
    have h1 : Real.log (σ * sc.T) ≤ Real.log (sc.T * sc.T) :=
      Real.log_le_log (mul_pos (by linarith) adj_101) (mul_le_mul_of_nonneg_right h_loc_23734 adj_101.le)
    have h2 : Real.log (sc.T * sc.T) = Real.log sc.T + Real.log sc.T := Real.log_mul adj_101.ne' adj_101.ne'
    linarith
  have h_loc_2028 : SeparatedScaleBounds ((h * sc.T) ^ 9) (sc.T ^ 2) sc.T⁻¹ :=
    NonnegativeRealBounds_2.log_terms_le_fractional_powers h_ne_zero_1243 h_loc_2794 ⟨sc.ω, (pow_le_pow_right₀ h_loc_7722 (by omega)).trans hS.exists_normal_closure_valuations.bound_trans_eq⟩
  have mem_of_coeff_mem : ChainMatrixConditions * ((m : ℝ) + 1) ≤ Θ * (2 * Θ) := mul_le_mul h_le_2471 (by linarith) (by positivity) (by linarith)
  have h_loc_14170 : 0 ≤ ChainMatrixConditions * ((m : ℝ) + 1) := mul_nonneg (by linarith) (by positivity)
  have h_loc_5255 : ChainMatrixConditions * ((m : ℝ) + 1) ≤ 2 * Θ ^ 2 := by linarith [show Θ * (2 * Θ) = 2 * Θ ^ 2 by ring]
  obtain ⟨HermitianLieRepresentation, h_arg_5696⟩ : ∃ HermitianLieRepresentation : ℝ, HermitianLieRepresentation = ChainMatrixConditions * (m + 1) * σ * (1 + Real.log (σ / sc.T⁻¹)) := ⟨_, rfl⟩
  obtain ⟨ReductionBounds, h_arg_8481⟩ : ∃ ReductionBounds : ℝ, ReductionBounds = ChainMatrixConditions * (m + 1) * (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9) := ⟨_, rfl⟩
  obtain ⟨smul_aeval_mem_of_integral, h_arg_13359⟩ : ∃ smul_aeval_mem_of_integral : ℝ, smul_aeval_mem_of_integral = ChainMatrixConditions * (m + 1) * sc.T⁻¹ := ⟨_, rfl⟩
  have h_le_3414 : 0 ≤ HermitianLieRepresentation := by
    rw [h_arg_5696]; exact mul_nonneg (mul_nonneg h_loc_14170 (by linarith)) (by linarith)
  have h_le_1608 : HermitianLieRepresentation ≤ Θ ^ 7 := by
    rw [h_arg_5696]; exact NonnegativeRealBounds_2.scaled_product_le_seventh_power hΘ h_loc_14170 h_loc_5255 (by linarith) h_loc_18126 h_le_3762 h_le_5840
  have h_mem_1551 : Real.log ((h * sc.T) ^ 9) = 9 * Real.log (h * sc.T) := by
    rw [Real.log_pow]; push_cast; ring
  have h_le_6483 : 0 ≤ Real.log ((h * sc.T) ^ 9) := by rw [h_mem_1551]; linarith
  have h_loc_102 : 9 * Real.log (h * sc.T) ≤ sc.T := by
    have : 9 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith [show Θ ^ 2 = Θ * Θ from sq Θ]
  have h_le_1860 : (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9) ≤ sc.T ^ 13 := by
    rw [h_mem_1551]
    have e : (sc.T ^ 2) ^ 6 = sc.T ^ 12 := by ring
    rw [e]
    calc sc.T ^ 12 * (9 * Real.log (h * sc.T)) ≤ sc.T ^ 12 * sc.T :=
          mul_le_mul_of_nonneg_left h_loc_102 (by positivity)
      _ = sc.T ^ 13 := by ring
  have h_le_2887 : 0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9) := mul_nonneg (by positivity) h_le_6483
  have h_loc_10155 : ChainMatrixConditions * ((m : ℝ) + 1) ≤ sc.T := by
    have : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
      have a : 2 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith [show Θ * Θ ^ 2 = Θ ^ 3 by ring]
    linarith
  have h_le_7612 : 0 ≤ ReductionBounds := by
    rw [h_arg_8481, mul_assoc]; exact mul_nonneg h_loc_14170 h_le_2887
  have hDz : ReductionBounds ≤ sc.T ^ 14 := by
    rw [h_arg_8481]
    calc ChainMatrixConditions * (m + 1) * (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)
        = (ChainMatrixConditions * (m + 1)) * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) := by ring
      _ ≤ sc.T * sc.T ^ 13 := mul_le_mul h_loc_10155 h_le_1860 h_le_2887 (by positivity)
      _ = sc.T ^ 14 := by ring
  have h_lt_227 : 0 < sc.T⁻¹ := inv_pos.mpr adj_101
  have h_le_7421 : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ pol_110
  have h_loc_3619 : 0 ≤ smul_aeval_mem_of_integral := by rw [h_arg_13359]; exact mul_nonneg h_loc_14170 h_lt_227.le
  have h_le_2582 : smul_aeval_mem_of_integral ≤ 1 := by
    rw [h_arg_13359]
    calc ChainMatrixConditions * (m + 1) * sc.T⁻¹ ≤ sc.T * sc.T⁻¹ := mul_le_mul_of_nonneg_right h_loc_10155 h_lt_227.le
      _ = 1 := mul_inv_cancel₀ adj_101.ne'
  have h_le_3819 : 10 * (h * sc.T ^ 16) ≤ (h * sc.T) ^ 9 / 10 ^ 9 := NonnegativeRealBounds_2.scale_product_power_bound h_ne_zero_1243 h_loc_2794
  have h_loc_8943 : sc.T ^ 14 ≤ 10 * (h * sc.T ^ 16) :=
    (pow_le_pow_right₀ pol_110 (by norm_num : 14 ≤ 16)).trans
      ((le_mul_of_one_le_left (by positivity) h_le_3732).trans
        (le_mul_of_one_le_left (mul_nonneg log_height_linear_family.le (by positivity)) (by norm_num)))
  have hfl : ∀ v : PrimeMeasureTheory.marked_geometric_fiber, cartier_image_condition (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N)) HermitianLieRepresentation ReductionBounds smul_aeval_mem_of_integral ∧
      specialized_height_data (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N)) ≤ m * σ := by
    intro v
    rw [h_arg_5696, h_arg_8481, h_arg_13359]
    refine hf w h_loc_2028 v (domain_weight_vector 𝓔 N) σ hσ1 h_le_1106 hcard ?_ ?_
    · rw [← h_arg_5696]; exact h_le_1608.trans ((h_le_999 7 (by omega)).trans (le_self_pow₀ pol_110 (by norm_num)))
    · rw [← h_arg_8481]; exact hDz.trans (h_loc_8943.trans h_le_3819)
  have h_loc_7750 : (nonnegative_scale_2 h : ℝ) * Θ ^ (⌈ChainMatrixConditions⌉₊ + 18 * ⌈SeparatingPolynomialData⌉₊ + BoundedProjectionData + 20) ≤ R := hS.five_mul_le_radius
  have h_le_8628 : Θ ^ 8 ≤ Θ ^ (⌈ChainMatrixConditions⌉₊ + 18 * ⌈SeparatingPolynomialData⌉₊ + BoundedProjectionData + 20) := pow_le_pow_right₀ h_le_5806 (by omega)
  have h_le_3823 : Θ ^ 8 ≤ sc.T := h_le_999 8 (by omega)
  have hR1 : (1 : ℝ) ≤ R := by
    have a : (1 : ℝ) ≤ Θ ^ (⌈ChainMatrixConditions⌉₊ + 18 * ⌈SeparatingPolynomialData⌉₊ + BoundedProjectionData + 20) := one_le_pow₀ h_le_5806
    exact (one_le_mul_of_one_le_of_one_le h_loc_13257 a).trans h_loc_7750
  have h_le_4590 : Θ ^ CompatibleRealComplexCoordinates ≤ sc.T := h_le_999 CompatibleRealComplexCoordinates (by omega)
  have h_le_864 : (R : ℝ) / nonnegative_scale_2 h ≤ Θ ^ CompatibleRealComplexCoordinates := by
    rw [div_le_iff₀ h_ne_zero_1094]; linarith
  have h_loc_20191 : (R : ℝ) ≤ h * sc.T :=
    hR.trans (mul_le_mul h_le_5519 h_le_4590 (by positivity) (by linarith))
  have h_le_1339 : 0 ≤ Real.log (6 * R) := Real.log_nonneg (by linarith)
  have h_le_5041 : Real.log (6 * R) ≤ 5 + Θ := by
    have h1 : Real.log (6 * R) ≤ Real.log (6 * (h * sc.T)) := Real.log_le_log (by linarith) (by linarith)
    have e : Real.log (6 * (h * sc.T)) = Real.log 6 + Real.log (h * sc.T) :=
      Real.log_mul (by norm_num) (mul_pos log_height_linear_family adj_101).ne'
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
    linarith
  have h_le_6475 : (R : ℝ) * Real.log (6 * R) / nonnegative_scale_2 h ≤ sc.T ^ 2 := by
    have e : (R : ℝ) * Real.log (6 * R) / nonnegative_scale_2 h = (R / nonnegative_scale_2 h) * Real.log (6 * R) := by ring
    rw [e, sq]
    exact mul_le_mul (h_le_864.trans h_le_4590) (by linarith) h_le_1339 (by linarith)
  have h_loc_5653 : (0 : ℝ) ≤ m * σ := by positivity
  have h_loc_14326 : (1 : ℝ) ≤ m * σ := one_le_mul_of_one_le_of_one_le hm1 hσ1
  have h_le_3427 : ((m : ℝ) * σ + smul_aeval_mem_of_integral + 1) ^ 2 ≤ 9 * ((m : ℝ) * σ) ^ 2 := NonnegativeRealBounds_2.sq_add_small_le_nine_sq h_loc_14326 h_loc_3619 h_le_2582
  have h_loc_16163 : ((m : ℝ) * σ) ^ 2 ≤ sc.T ^ 14 := by
    have a : (m : ℝ) * σ ≤ Θ * Θ ^ 3 := mul_le_mul h_loc_10017 h_loc_18126 (by linarith) (by linarith)
    have b : ((m : ℝ) * σ) ^ 2 ≤ (Θ * Θ ^ 3) ^ 2 := pow_le_pow_left₀ h_loc_5653 a 2
    have e : (Θ * Θ ^ 3) ^ 2 = Θ ^ 8 := by ring
    have c : sc.T ≤ sc.T ^ 14 := le_self_pow₀ pol_110 (by norm_num)
    linarith
  have hsum : ∑ i : Fin 3, (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) * (fun _ : PrimeMeasureTheory.marked_geometric_fiber => ReductionBounds) (marked_fiber_triple i) = 10 * ReductionBounds := by
    simp [Fin.sum_univ_three, marked_fiber_triple, bounded_weighted_family_estimate]; ring
  have h_le_7024 : SeparatingPolynomialData ≤ sc.T := by linarith
  have hc1 : (nonnegative_scale_2 h : ℝ) * (4 * HermitianLieRepresentation + 4 * smul_aeval_mem_of_integral + 2) + 4 ≤ R :=
    NonnegativeRealBounds_2.weighted_error_le_radius h_loc_13257 h_le_3414 h_le_1608 h_loc_3619 h_le_2582 hΘ h_le_8628 h_loc_7750
  have nor_101 : (R : ℝ) / nonnegative_scale_2 h + 4 * HermitianLieRepresentation + 4 * smul_aeval_mem_of_integral + 10 ≤ sc.T ^ 2 :=
    NonnegativeRealBounds_2.combined_error_le_scale_sq hT (h_le_864.trans h_le_4590) h_le_1608 h_le_2582 h_le_3823 hΘ
  have hV : (nonnegative_scale_2 h : ℝ) * ((m : ℝ) * σ + smul_aeval_mem_of_integral + 1) ^ 2 ≤ 9 * (h * sc.T ^ 14) := by
    have a : ((m : ℝ) * σ + smul_aeval_mem_of_integral + 1) ^ 2 ≤ 9 * sc.T ^ 14 := by linarith
    have b := mul_le_mul h_le_5519 a (by positivity) log_height_linear_family.le
    linarith [show h * (9 * sc.T ^ 14) = 9 * (h * sc.T ^ 14) by ring]
  have hc3 : SeparatingPolynomialData * (∑ i : Fin 3, (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) * (fun _ : PrimeMeasureTheory.marked_geometric_fiber => ReductionBounds) (marked_fiber_triple i) +
      nonnegative_scale_2 h * ((m : ℝ) * σ + smul_aeval_mem_of_integral + 1) ^ 2 + R * Real.log (6 * R) / nonnegative_scale_2 h +
      (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) ≤ (h * sc.T) ^ 9 / 10 ^ 9 := by
    rw [hsum]
    refine NonnegativeRealBounds_2.reduction_parameter_bound (by linarith) h_le_7024 hDz hV h_le_6475 h_le_1860 hT h_le_3732 ?_ h_le_3819
    have a : 0 ≤ (nonnegative_scale_2 h : ℝ) * ((m : ℝ) * σ + smul_aeval_mem_of_integral + 1) ^ 2 := by positivity
    have b : 0 ≤ (R : ℝ) * Real.log (6 * R) / nonnegative_scale_2 h :=
      div_nonneg (mul_nonneg (by positivity) h_le_1339) h_ne_zero_1094.le
    linarith
  have hme_108 := (hu w h_loc_2028 (nonnegative_scale_2 h) h_loc_19816 R (fun v => invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N)) (fun _ => ReductionBounds)
    h_le_3414 h_loc_3619 h_loc_5653 (fun _ => h_le_7612) (fun i => (hfl _).1) (fun i => (hfl _).2) hc1 nor_101 hc3).1
  have complex_derivative_eq : smul_aeval_mem_of_integral + sc.T⁻¹ + 1 / (nonnegative_scale_2 h : ℝ) ≤ 3 := by linarith
  have h_ne_zero_861 : 0 ≤ smul_aeval_mem_of_integral + sc.T⁻¹ + 1 / (nonnegative_scale_2 h : ℝ) := by
    have : 0 ≤ 1 / (nonnegative_scale_2 h : ℝ) := by positivity
    linarith
  have h_cont_15 : (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) = 5 * m := by push_cast; ring
  have h_loc_1106 : 20 * (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) * σ * (1 + Real.log (σ / sc.T⁻¹)) ≤ Θ ^ 7 := by
    rw [h_cont_15]
    have a : 20 * (5 * (m : ℝ)) ≤ 2 * Θ ^ 2 := by
      have b : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ (by linarith)
      nlinarith only [b, h_loc_10017, show Θ ^ 2 = Θ * Θ from sq Θ, hΘ]
    exact NonnegativeRealBounds_2.scaled_product_le_seventh_power hΘ (by positivity) a (by linarith) h_loc_18126 h_le_3762 h_le_5840
  have h_loc_19582 : SeparatingPolynomialData * (smul_aeval_mem_of_integral + sc.T⁻¹ + 1 / (nonnegative_scale_2 h : ℝ)) ≤ 3 * Θ := by
    have a := mul_le_mul_of_nonneg_left complex_derivative_eq (by linarith : (0 : ℝ) ≤ SeparatingPolynomialData)
    linarith
  have h_mem_1539 : (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) ≤ sc.T ^ 2 := by
    rw [h_cont_15]
    have a : (5 : ℝ) * m ≤ sc.T := by
      have b : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ h_le_3767.le
      linarith [show Θ ^ 2 = Θ * Θ from sq Θ]
    exact a.trans (le_self_pow₀ pol_110 (by norm_num))
  have polynomial_relation_iff : 10 * sc.T ≤ sc.T ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) adj_101.le
  have h_le_5079 : 3 * ((R : ℝ) / nonnegative_scale_2 h) + SeparatingPolynomialData * (smul_aeval_mem_of_integral + sc.T⁻¹ + 1 / (nonnegative_scale_2 h : ℝ)) ≤ sc.T ^ 2 := by
    linarith
  have h_loc_10765 : 3 * ((R : ℝ) / nonnegative_scale_2 h) + SeparatingPolynomialData * (smul_aeval_mem_of_integral + sc.T⁻¹ + 1 / (nonnegative_scale_2 h : ℝ)) +
      20 * (((5 : ℝ≥0) * (m : ℝ≥0) : ℝ≥0) : ℝ) * σ * (1 + Real.log (σ / sc.T⁻¹)) + 1 ≤ sc.T ^ 2 := by
    have a : Θ ^ 7 ≤ sc.T := h_le_999 7 (by omega)
    linarith
  have h_loc_544 : 0 ≤ ∑ i : Fin 3, (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) * (fun _ : PrimeMeasureTheory.marked_geometric_fiber => ReductionBounds) (marked_fiber_triple i) := by
    rw [hsum]; linarith
  have h_loc_1476 : ∑ i : Fin 3, (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) * (fun _ : PrimeMeasureTheory.marked_geometric_fiber => ReductionBounds) (marked_fiber_triple i) +
      SeparatingPolynomialData * (nonnegative_scale_2 h * ((m : ℝ) * σ + smul_aeval_mem_of_integral + 1) ^ 2 + R * Real.log (6 * R) / nonnegative_scale_2 h +
        (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) ≤ (h * sc.T) ^ 9 / 10 ^ 9 := by
    have a : ∑ i : Fin 3, (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) * (fun _ : PrimeMeasureTheory.marked_geometric_fiber => ReductionBounds) (marked_fiber_triple i) ≤
        SeparatingPolynomialData * ∑ i : Fin 3, (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) * (fun _ : PrimeMeasureTheory.marked_geometric_fiber => ReductionBounds) (marked_fiber_triple i) :=
      le_mul_of_one_le_left h_loc_544 h_arg_7249
    have e : SeparatingPolynomialData * (∑ i : Fin 3, (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) * (fun _ : PrimeMeasureTheory.marked_geometric_fiber => ReductionBounds) (marked_fiber_triple i) +
        nonnegative_scale_2 h * ((m : ℝ) * σ + smul_aeval_mem_of_integral + 1) ^ 2 + R * Real.log (6 * R) / nonnegative_scale_2 h +
        (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) =
        SeparatingPolynomialData * ∑ i : Fin 3, (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) * (fun _ : PrimeMeasureTheory.marked_geometric_fiber => ReductionBounds) (marked_fiber_triple i) +
        SeparatingPolynomialData * (nonnegative_scale_2 h * ((m : ℝ) * σ + smul_aeval_mem_of_integral + 1) ^ 2 + R * Real.log (6 * R) / nonnegative_scale_2 h +
        (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) := by ring
    linarith
  have h_loc_11894 := FiniteIndexData.invariant_family_error_bound h_loc_2028 ((5 : ℝ≥0) * (m : ℝ≥0)) h_mem_1539 hσ1 h_le_1106 hcard h_le_5079 h_loc_10765 h_loc_1476 hme_108
  unfold lattice_span_locus_mono SurjectiveParabolicLieEndomorphism
  refine FiniteIndexData.cartier_image_condition_mono h_loc_11894 ?_ ?_ ?_
  ·
    have ten_101 : Θ ^ CompatibleRealComplexCoordinates * Θ ^ 8 ≤ Θ ^ (CompatibleRealComplexCoordinates + (⌈ChainMatrixConditions⌉₊ + 18 * ⌈SeparatingPolynomialData⌉₊ + BoundedProjectionData + 20)) := by
      rw [← pow_add]; exact pow_le_pow_right₀ h_le_5806 (by omega)
    exact (NonnegativeRealBounds_2.sqrt_log_estimate hΘ (one_le_pow₀ h_le_5806) h_le_864 h_loc_19582 h_loc_1106).trans ten_101
  ·
    obtain ⟨K, h_loc_6184⟩ : ∃ K : ℝ, K = (⌈ChainMatrixConditions⌉₊ : ℝ) + 18 * (⌈SeparatingPolynomialData⌉₊ : ℝ) + BoundedProjectionData + 20 := ⟨_, rfl⟩
    rw [projective_scalar_extension, ← h_loc_6184]
    have h_le_4785 : 18 * SeparatingPolynomialData ≤ K := by rw [h_loc_6184]; linarith only [h_le_2869, hn1, hn3]
    have h_loc_18061 : (BoundedProjectionData : ℝ) + 2 ≤ K := by rw [h_loc_6184]; linarith only [hn1, hn2]
    have h_loc_11546 : (20 : ℝ) ≤ K := by rw [h_loc_6184]; linarith only [hn1, hn2, hn3]
    have h_le_1679 : Real.log N + (BoundedProjectionData + 2) * m + (BoundedProjectionData + 2) * Real.log (κ * m) ≤
        Real.log N + K * m + K * Real.log (κ * m) := by
      have h1 : ((BoundedProjectionData : ℝ) + 2) * m ≤ K * m := mul_le_mul_of_nonneg_right h_loc_18061 (by positivity)
      have h2 : ((BoundedProjectionData : ℝ) + 2) * Real.log (κ * m) ≤ K * Real.log (κ * m) :=
        mul_le_mul_of_nonneg_right h_loc_18061 h_le_5351
      linarith
    have h_ne_zero_173 : (1 : ℝ) ≤ Real.log N + K * m + K * Real.log (κ * m) := by
      have h1 : (20 : ℝ) * 1 ≤ K * m := mul_le_mul h_loc_11546 hm1 (by norm_num) (by linarith)
      have h2 : 0 ≤ K * Real.log (κ * m) := mul_nonneg (by linarith) h_le_5351
      linarith
    have hle_101 : (1 : ℝ) ≤ κ * (m + 1) * (Real.log N + K * m + K * Real.log (κ * m)) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_le_1469 (by linarith)) h_ne_zero_173
    have h_le_1965 : (κ : ℝ) * (m + 1) * (Real.log N + (BoundedProjectionData + 2) * m + (BoundedProjectionData + 2) * Real.log (κ * m)) + 1 ≤
        2 * (κ * (m + 1) * (Real.log N + K * m + K * Real.log (κ * m))) := by
      have := mul_le_mul_of_nonneg_left h_le_1679 (by positivity : (0 : ℝ) ≤ κ * (m + 1))
      linarith
    obtain ⟨bounded_field_representation, h_loc_20960⟩ : ∃ bounded_field_representation : ℝ, bounded_field_representation = κ * (m + 1) * (Real.log N + K * m + K * Real.log (κ * m)) := ⟨_, rfl⟩
    rw [← h_loc_20960] at h_le_1965 hle_101 ⊢
    have h_lt_975 : 0 ≤ bounded_field_representation := by linarith
    have hsq : ((m : ℝ) * σ + smul_aeval_mem_of_integral + 1) ^ 2 ≤ 18 * ((m : ℝ) ^ 2 * bounded_field_representation) := by
      have a : ((m : ℝ) * σ) ^ 2 = (m : ℝ) ^ 2 * σ ^ 2 := by ring
      have b := mul_le_mul_of_nonneg_left h_le_1965 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2)
      rw [← h_loc_1065] at b
      linarith
    have hP : SeparatingPolynomialData * ((nonnegative_scale_2 h : ℝ) * ((m : ℝ) * σ + smul_aeval_mem_of_integral + 1) ^ 2) ≤ K * nonnegative_scale_2 h * m ^ 2 * bounded_field_representation := by
      have h0 : (0 : ℝ) ≤ nonnegative_scale_2 h * ((m : ℝ) ^ 2 * bounded_field_representation) := by positivity
      have h1 : SeparatingPolynomialData * ((nonnegative_scale_2 h : ℝ) * ((m : ℝ) * σ + smul_aeval_mem_of_integral + 1) ^ 2) ≤
          SeparatingPolynomialData * ((nonnegative_scale_2 h : ℝ) * (18 * ((m : ℝ) ^ 2 * bounded_field_representation))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq h_ne_zero_1094.le) (by linarith)
      have h2 : 18 * SeparatingPolynomialData * ((nonnegative_scale_2 h : ℝ) * ((m : ℝ) ^ 2 * bounded_field_representation)) ≤ K * ((nonnegative_scale_2 h : ℝ) * ((m : ℝ) ^ 2 * bounded_field_representation)) :=
        mul_le_mul_of_nonneg_right h_le_4785 h0
      have e1 : SeparatingPolynomialData * ((nonnegative_scale_2 h : ℝ) * (18 * ((m : ℝ) ^ 2 * bounded_field_representation))) = 18 * SeparatingPolynomialData * ((nonnegative_scale_2 h : ℝ) * ((m : ℝ) ^ 2 * bounded_field_representation)) := by
        ring
      have e2 : K * ((nonnegative_scale_2 h : ℝ) * ((m : ℝ) ^ 2 * bounded_field_representation)) = K * nonnegative_scale_2 h * m ^ 2 * bounded_field_representation := by ring
      linarith
    have h_le_4944 : SeparatingPolynomialData ≤ Θ := by linarith
    have hX1 : SeparatingPolynomialData * ((R : ℝ) * Real.log (6 * R) / nonnegative_scale_2 h) ≤ Θ * sc.T ^ 2 :=
      mul_le_mul h_le_4944 h_le_6475 (div_nonneg (mul_nonneg (by positivity) h_le_1339) h_ne_zero_1094.le) (by linarith)
    have hX2 : SeparatingPolynomialData * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 9)) ≤ Θ * sc.T ^ 13 :=
      mul_le_mul h_le_4944 h_le_1860 h_le_2887 (by linarith)
    rw [hsum]
    exact NonnegativeRealBounds_2.projective_height_error_bound hDz hP hX1 hX2 h_le_1860 theta_pow_le_scale_1 hT (h_mem_1604 15 (by omega))
  ·
    rw [h_arg_13359, h_cont_15]
    exact NonnegativeRealBounds_2.prime_ideal_interpolation_formula hΘ adj_101 (by rw [← pow_mul]; exact h_le_999 200 (by omega)) (by linarith)
      (by linarith) h_loc_10017 h_loc_14170 mem_of_coeff_mem h_ne_zero_1094 h_le_3822

end ExtendedRiemannHypothesis_1.Base
