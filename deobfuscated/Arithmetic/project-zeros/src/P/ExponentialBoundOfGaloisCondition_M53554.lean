module
public import P.SumEqZeroOfMomentsEqZero_M24467
public import P.LocalExponentSumSubCorrection_M52190
public import P.PowLeRpowOfMulLe_M09480
public import P.CardCarryPairsLe_M29913
public import P.CardEquivariantDomainMapLe_M76062
public import P.PowLeRpowOfMulLe_M53740
public import P.PowLeRpowInvOfMulLe_M05345

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

def exponential_scale_condition : Prop :=
  ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ C c : ℕ, 8 ≤ C ∧ 2 ≤ c ∧ ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c₀ sc g →
    AdmissibleScale c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → sc.n * Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ), kl ≤ i₀ → i₀ + linear_approximation_filter ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → linear_approximation_filter = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∃ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), 𝓔.Nonempty ∧ Function.Injective (domain_weight_vector 𝓔 N) ∧
      (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
        FiniteIndexData.SquareCornerBounds (SurjectiveParabolicLieEndomorphism (w := w) 𝓔 N ϖ R) (FiniteIndexData.square_corner_bounds_map (5 * m : ℝ≥0) id (lattice_span_locus_mono 𝓔 N ϖ R)) (prime_power_residue_family_condition.neg_mul_error_bound sc 6) ∧
        FiniteIndexData.dist_le_of_observable_family_close (lattice_span_locus_mono (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (prime_power_residue_family_condition.neg_mul_error_bound sc 7) ∧
        (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
          ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc N₁ (finite_ball_weight_3 g i₀ kl linear_approximation_filter α), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
            Le (twist_equivariant_map (𝓔 := 𝓔) (N₁ := N₁)) (lattice_span_locus_mono (w := w) 𝓔 N ϖ R)
              (Inv_100.smul (5 * m : ℝ≥0) (Inv_100.wei_100 fun α => (ζ α).toInv_100))
              (C * m ^ 3 * √(ε * κ) + prime_power_residue_family_condition.neg_mul_error_bound sc 7))

set_option maxHeartbeats 800000 in
theorem exponential_bound_of_galois_condition (hF : arithmetic_condition_1) (hH : com_125.galois_field_measure_condition) : exponential_scale_condition := by
  obtain ⟨polynomial_index_type_3, cF, hFs⟩ := hF
  obtain ⟨complex_matrix_function_condition, scaled_observable_family, orbit_height⟩ := ResidueMeasure_1.modular_scale_implication
  obtain ⟨CompatibleRealComplexCoordinates, nat_matrix_to_real, hrank⟩ := ResidueMeasure_1.integer_weight_family_bound
  obtain ⟨exists_nonvanishing_differentiable_multiplier, nat_matrix_cast, h_arg_8374⟩ := ResidueMeasure_1.finite_measure_scale_estimate_2
  obtain ⟨cN, hmono⟩ := ResidueMeasure_1.exists_domain_map_exponent
  obtain ⟨h_arg_2297, h_arg_8574⟩ := ResidueMeasure_1.exists_finite_ball_power_estimate hH
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = polynomial_index_type_3 + (CompatibleRealComplexCoordinates + exists_nonvanishing_differentiable_multiplier) * (polynomial_index_type_3 + 2) + 211 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 2 * A + 210 + complex_matrix_function_condition + CompatibleRealComplexCoordinates + exists_nonvanishing_differentiable_multiplier + polynomial_index_type_3 + 10 := ⟨_, rfl⟩
  obtain ⟨cr, h_loc_16502⟩ : ∃ cr : ℕ, cr = nat_matrix_to_real + 10 := ⟨_, rfl⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, K₀ = 1000 * C + cr + cF + scaled_observable_family + nat_matrix_cast + cN + 20100 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * K₀ + 2 * cN + 40 + h_arg_2297 := ⟨_, rfl⟩
  refine ⟨K, fun ce hce => ?_⟩
  obtain ⟨c₂, hsup⟩ := h_arg_8574 ce (by omega)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = K + c₂ := ⟨_, rfl⟩
  refine ⟨C, c, by omega, by omega, ?_⟩
  intro w sc g hlo_118 h_loc_999 hG h_le_4697 he hT ε Θ m κ hε congruent_one_pow hη hκ hm hmn h_loc_10017 h_loc_6687 h_le_7869 hY hΘ h_loc_16224 theta_pow_le_scale_1 ϖ i₀ kl linear_approximation_filter exists_compatible_local_transform h_loc_10353 hϖ
    h_loc_13998 h_le_1483 N _ hN h_le_5243
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_loc_2635 : ∀ j, j ≤ K → FiniteMeasureScaleBounds j sc g := fun j hj => com_125.FiniteMeasureScaleBounds.mono hj hlo_118
  have h_le_1970 : ∀ j, j ≤ c → Θ ^ j ≤ sc.T := fun j hj => (pow_le_pow_right₀ h_le_5806 hj).trans theta_pow_le_scale_1
  have h_le_1699 : (1 : ℝ) ≤ g.β * sc.T := by
    have h1 : sc.T ^ c ≤ g.β := h_loc_999.2.2.1
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ pol_110
    exact one_le_mul_of_one_le_of_one_le (h2.trans h1) pol_110
  have h_le_4151 : ∀ j, j ≤ c → (g.β * sc.T) ^ j ≤ sc.G := fun j hj => (pow_le_pow_right₀ h_le_1699 hj).trans hG
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := le_trans pol_110 sc.cubic_splitting_bound
  have h_le_2787 : ∀ j, j ≤ c → sc.G ^ j ≤ sc.ω.Λ := fun j hj => (pow_le_pow_right₀ continuous_matrix_eq hj).trans h_le_4697
  have h_loc_12429 : ∀ D : ℕ, D ≤ C → (D : ℝ) ≤ Θ := fun D hD => le_trans (by exact_mod_cast hD) h_loc_16224
  have h_le_2271 : Θ ^ (1000 * C) ≤ sc.T := h_le_1970 _ (by omega)
  have h_le_4227 : 4 * Θ ≤ sc.T := by
    have h2 := h_le_1970 2 (by omega)
    nlinarith only [h2, hΘ]
  have h_loc_4153 : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h := ResidueMeasure_1.pow_le_rpow_of_mul_le (j := 1) (r := 2000) h_le_5806 theta_pow_le_scale_1 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have h_loc_2028 := ResidueMeasure_1.rpow_add_log_le_rpow hΘ theta_pow_le_scale_1 (by omega)
  have h_le_6454 : Real.log sc.Y ≤ Θ := by
    rcases le_or_gt (Real.log sc.Y) 0 with h | h
    · linarith
    · have hn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_parameter
      nlinarith only [hn, h, hY]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_loc_13060 : (10 : ℝ) ≤ ε⁻¹ := by
    have h := one_div_le_one_div_of_le hε congruent_one_pow
    norm_num at h
    linarith
  have h_le_8383 : ε⁻¹ ^ 2 ≤ (κ : ℝ) := hκ ▸ Nat.le_ceil _
  have h_le_1469 : (1 : ℝ) ≤ κ := le_trans (one_le_pow₀ (by linarith)) h_le_8383
  have h_le_3121 : 1 ≤ ε * (κ : ℝ) := by
    have h1 : ε * ε⁻¹ ^ 2 = ε⁻¹ := by field_simp
    nlinarith only [mul_le_mul_of_nonneg_left h_le_8383 hε.le, h1, h_loc_13060]
  have hs1 : (1 : ℝ) ≤ √(ε * κ) := Real.one_le_sqrt.mpr h_le_3121
  have integral_finset : (1 : ℝ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
  have h_le_3811 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le h_le_1469 hm1
  have h_loc_14540 : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ C := one_le_pow₀ h_le_3811
  have h_loc_542 : (1 : ℝ) ≤ (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ integral_finset) h_loc_14540
  have h_lt_236 : (1 : ℝ) ≤ (C : ℝ) / ε := by rw [le_div_iff₀ hε]; linarith only [integral_finset, congruent_one_pow]
  have h_loc_4742 : ((κ * (m + 1) : ℕ) : ℝ) ≤ Θ ^ 3 := by
    have h1 : (m : ℝ) + 1 ≤ Θ * Θ := by nlinarith only [h_loc_10017, hΘ]
    have h2 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * (Θ * Θ) := mul_le_mul h_loc_6687 h1 (by positivity) (by positivity)
    calc ((κ * (m + 1) : ℕ) : ℝ) = (κ : ℝ) * ((m : ℝ) + 1) := by push_cast; ring
      _ ≤ Θ * (Θ * Θ) := h2
      _ = Θ ^ 3 := by ring
  have hcard : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine h_loc_4742.trans ?_
    have h := ResidueMeasure_1.pow_le_rpow_of_mul_le (j := 3) (r := 1000) h_le_5806 theta_pow_le_scale_1 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have h_le_5949 : sc.T ^ c ≤ N := by
    refine le_trans ?_ hN
    have h1 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) := one_le_pow₀ h_lt_236
    exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h1 h_loc_14540)
  have hNF : ∀ D : ℕ, D ≤ C → ∀ j r, j ≤ c → r ≤ m → ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ N := by
    intro D hD j r hj hr
    calc ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c := by
          refine mul_le_mul ?_ (pow_le_pow_right₀ pol_110 hj) (by positivity) (by positivity)
          calc ((D : ℝ) / ε) ^ r ≤ ((C : ℝ) / ε) ^ r := by gcongr <;> exact_mod_cast hD
            _ ≤ ((C : ℝ) / ε) ^ (2 * m) := pow_le_pow_right₀ h_lt_236 (by omega)
            _ ≤ _ := le_mul_of_one_le_right (by positivity) h_loc_14540
      _ ≤ N := hN
  obtain ⟨𝓔, h_arg_9053, hinj, log_height_le_of_size_bound, szp_100⟩ := hFs w sc g (h_loc_2635 cF (by omega)) (h_le_4151 cF (by omega)) (h_le_2787 cF (by omega)) hT
    ε Θ m κ hε congruent_one_pow hη hκ hmn h_loc_10017 h_loc_6687 h_le_7869 h_le_6454 hΘ (h_loc_12429 polynomial_index_type_3 (by omega)) (h_le_1970 cF (by omega)) ϖ i₀ kl linear_approximation_filter exists_compatible_local_transform h_loc_10353 hϖ h_loc_13998 h_le_1483
    N (hNF polynomial_index_type_3 (by omega) cF m (by omega) le_rfl) h_le_5243 m hm le_rfl
  have hsz' : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by
    intro x α
    refine (log_height_le_of_size_bound x α).trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m) (by positivity))
      (pow_le_pow_right₀ h_le_3811 (by omega)) (by positivity) (by positivity)
    exact_mod_cast (show polynomial_index_type_3 ≤ C by omega)
  refine ⟨𝓔, h_arg_9053, hinj, hsz', fun R hR1 h_le_389 => ?_⟩
  have h_loc_591 : (ϖ : ℝ) * Θ ^ polynomial_index_type_3 ≤ R :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_5806 (by omega)) ϖ.2) hR1
  obtain ⟨h_le_7000, hsupp⟩ := szp_100 R h_loc_591 h_le_389
  have h_loc_547 : ∀ j, j ≤ c → sc.T ^ j ≤ N := fun j hj => (pow_le_pow_right₀ pol_110 hj).trans h_le_5949
  have h_loc_19175 := orbit_height C K₀ (by omega) (by omega) (w := w) (𝓔 := 𝓔) (h_loc_2635 K₀ (by omega)) hT hε hκ h_loc_10017 h_loc_6687 hΘ h_loc_16224
    (h_le_1970 K₀ (by omega)) hϖ hR1 h_le_389 hinj hsz' h_le_5243 (h_loc_547 K₀ (by omega))
  refine ⟨h_le_7000, h_loc_19175, ?_⟩
  intro N₁ _ hN₁ hN₁' ζ hζ
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈sc.T⌉₊ := ⟨_, rfl⟩
  have mem_base_of_mem_dvr_localizations : sc.T ≤ t := ht ▸ Nat.le_ceil _
  have exc_101 : t ≠ 0 := by rw [ht]; exact (Nat.ceil_pos.mpr adj_101).ne'
  have height_pair_one : (t : ℝ) ≤ sc.T ^ 2 := by
    have h := Nat.ceil_lt_add_one adj_101.le
    rw [← ht] at h
    nlinarith only [h, sc.hundred_le_thirtieth_power]
  have htp : ∀ a : ℕ, sc.T ^ a ≤ (t : ℝ) ^ a ∧ (t : ℝ) ^ a ≤ sc.T ^ (2 * a) := fun a =>
    ⟨pow_le_pow_left₀ adj_101.le mem_base_of_mem_dvr_localizations a, by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) height_pair_one a⟩
  have h_le_4593 : ∀ j, j ≤ c → (N₁ : ℝ) * sc.T ^ j ≤ N := by
    intro j hj
    calc (N₁ : ℝ) * sc.T ^ j ≤ (N₁ : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) * sc.T ^ c :=
          mul_le_mul (le_mul_of_one_le_right (Nat.cast_nonneg _) h_loc_542) (pow_le_pow_right₀ pol_110 hj) (by positivity)
            (by positivity)
      _ = (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by ring
      _ ≤ N := hN₁
  have h_loc_16035 : ∀ D : ℕ, D ≤ C → ∀ j r, j ≤ c → r ≤ m → ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ N₁ := by
    intro D hD j r hj hr
    calc ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ ((C : ℝ) / ε) ^ m * sc.T ^ c := by
          refine mul_le_mul ?_ (pow_le_pow_right₀ pol_110 hj) (by positivity) (by positivity)
          calc ((D : ℝ) / ε) ^ r ≤ ((C : ℝ) / ε) ^ r := by gcongr <;> exact_mod_cast hD
            _ ≤ ((C : ℝ) / ε) ^ m := pow_le_pow_right₀ h_lt_236 hr
      _ ≤ N₁ := hN₁'
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = N₁ * t ^ (cN + 11) := ⟨_, rfl⟩
  haveI : NeZero Q := ⟨by rw [hQ]; exact Nat.mul_ne_zero (NeZero.ne N₁) (pow_ne_zero _ exc_101)⟩
  have h_loc_8283 : ∀ j, j ≤ cN + 11 → (N₁ : ℝ) * sc.T ^ j ≤ Q := by
    intro j hj
    rw [hQ]
    push_cast
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ pol_110 hj).trans (htp _).1) (by positivity)
  have h_le_947 : (Q : ℝ) ≤ N₁ * sc.T ^ (2 * (cN + 11)) := by
    rw [hQ]
    push_cast
    exact mul_le_mul_of_nonneg_left (htp _).2 (by positivity)
  have h_loc_7919 : (Q : ℝ) * sc.T ^ 10 ≤ N := by
    calc (Q : ℝ) * sc.T ^ 10 ≤ N₁ * sc.T ^ (2 * (cN + 11)) * sc.T ^ 10 := by gcongr
      _ = N₁ * sc.T ^ (2 * (cN + 11) + 10) := by ring
      _ ≤ N := h_le_4593 _ (by omega)
  have h_loc_19865 : (Q : ℝ) ≤ N := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ pol_110)) h_loc_7919
  have h_loc_3082 : (N₁ : ℝ) ≤ Q := by simpa using h_loc_8283 0 (by omega)
  have h_loc_2990 : Real.log Q ≤ Θ := (Real.log_le_log (ResidueMeasure_1.nat_cast_pos_of_ne_zero Q) h_loc_19865).trans h_le_5243
  have h_loc_12726 : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ) := h_loc_2990.trans h_loc_4153
  obtain ⟨τ, h_arg_5288⟩ : ∃ τ : ℝ, τ = ((κ * (m + 1) : ℕ) : ℝ) / sc.T ^ 11 := ⟨_, rfl⟩
  have h_loc_22882 : 0 < sc.T ^ 11 := by positivity
  have h_loc_6163 : 0 ≤ τ := by rw [h_arg_5288]; positivity
  have h_loc_18271 : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ 11 :=
    h_loc_4742.trans ((h_le_1970 3 (by omega)).trans (le_self_pow₀ pol_110 (by norm_num)))
  have hτ₁ : τ ≤ 1 := by rw [h_arg_5288]; exact (div_le_one h_loc_22882).mpr h_loc_18271
  have h_mem_2499 : ((κ * (m + 1) * N₁ : ℕ) : ℝ) ≤ τ * Q := by
    rw [h_arg_5288, div_mul_eq_mul_div, le_div_iff₀ h_loc_22882]
    calc ((κ * (m + 1) * N₁ : ℕ) : ℝ) * sc.T ^ 11 = ((κ * (m + 1) : ℕ) : ℝ) * ((N₁ : ℝ) * sc.T ^ 11) := by
          push_cast; ring
      _ ≤ ((κ * (m + 1) : ℕ) : ℝ) * Q := mul_le_mul_of_nonneg_left (h_loc_8283 11 (by omega)) (by positivity)
  have h_mem_1138 : τ * Θ ^ C ≤ 1 := by
    rw [h_arg_5288, div_mul_eq_mul_div, div_le_one h_loc_22882]
    calc ((κ * (m + 1) : ℕ) : ℝ) * Θ ^ C ≤ Θ ^ 3 * Θ ^ C := by gcongr
      _ = Θ ^ (C + 3) := by ring
      _ ≤ sc.T := h_le_1970 _ (by omega)
      _ ≤ sc.T ^ 11 := le_self_pow₀ pol_110 (by norm_num)
  have hkp := ResidueMeasure_1.lex_product_le_two h_loc_6163 hτ₁ h_mem_1138
  have h_le_5725 : ((10 : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ := by
    have h := h_loc_16035 10 (by omega) c m le_rfl le_rfl
    push_cast at h
    exact h
  have h_le_5590 : Real.log N₁ ≤ sc.T / 4 :=
    (Real.log_le_log (ResidueMeasure_1.nat_cast_pos_of_ne_zero N₁) h_loc_3082).trans (by linarith only [h_loc_2990, h_le_4227])
  have h_le_313 : ResidueMeasure_1.finite_ball_condition w sc g i₀ kl linear_approximation_filter m Q :=
    hsup c (by omega) w sc g (h_loc_2635 h_arg_2297 (by omega)) h_loc_999 hG he hT Θ ε i₀ kl linear_approximation_filter m hΘ theta_pow_le_scale_1 hY hε congruent_one_pow h_le_7869 hη exists_compatible_local_transform h_loc_10353 h_loc_13998
      h_le_1483 hmn Q (h_le_5725.trans h_loc_3082) (by linarith only [h_loc_2990, h_le_4227])
  have hsq : ResidueMeasure_1.finite_ball_condition w sc g i₀ kl linear_approximation_filter m N₁ :=
    hsup c (by omega) w sc g (h_loc_2635 h_arg_2297 (by omega)) h_loc_999 hG he hT Θ ε i₀ kl linear_approximation_filter m hΘ theta_pow_le_scale_1 hY hε congruent_one_pow h_le_7869 hη exists_compatible_local_transform h_loc_10353 h_loc_13998
      h_le_1483 hmn N₁ h_le_5725 h_le_5590
  have h0 : ∀ h_loc_1633 : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc Q (normalized_ball_weight g i₀ kl linear_approximation_filter α), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (h_loc_1633 α)) →
      Le (twist_equivariant_map (𝓔 := 𝓔) (N₁ := Q)) (lattice_span_locus_mono (w := w) 𝓔 N ϖ R)
        (Inv_100.smul (5 * m : ℝ≥0) (Inv_100.wei_100 fun α => (h_loc_1633 α).toInv_100)) ((polynomial_index_type_3 : ℝ) * (m : ℝ) ^ 2 * √(ε * κ)) :=
    fun h_loc_1633 prime_measure_eq_1 => hsupp Q h_loc_7919 ((h_loc_16035 polynomial_index_type_3 (by omega) cF m (by omega) le_rfl).trans h_loc_3082)
      (fun α Q₀ _ h₁ h₂ => ResidueMeasure_1.normalized_weight_modulus_estimate h_loc_10353 le_rfl h_le_313 α Q₀ h₁ h₂) h_loc_1633 prime_measure_eq_1
  have h_loc_18332 := ResidueMeasure_1.exists_small_error_index sc 7
  have hbase : 0 ≤ (polynomial_index_type_3 : ℝ) * (m : ℝ) ^ 2 * √(ε * κ) := by positivity
  have hk : ∀ k, k < m → ∀ ζ₂ : ∀ β : NormalizedWeightCoordinates κ k, ResidueCellEstimate w sc N₁ (normalized_ball_weight g i₀ kl linear_approximation_filter β), (∀ β, prime_power_residue_family_condition.ResidueMomentBounds (ζ₂ β)) →
      Le (marked_fiber_weight (k := k) 𝓔 N (N₁ := N₁)) (lattice_span_locus_mono (w := w) 𝓔 N ϖ R)
        (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 ((m - k : ℕ) : ℝ≥0)) (Inv_100.smul ((4 * m + k : ℕ) : ℝ≥0) (Inv_100.wei_100 fun β => (ζ₂ β).toInv_100)))
        (((CompatibleRealComplexCoordinates : ℝ) + exists_nonvanishing_differentiable_multiplier) * ((polynomial_index_type_3 : ℝ) * (m : ℝ) ^ 2 * √(ε * κ) + (m + 1) * prime_power_residue_family_condition.neg_mul_error_bound sc 7)) := by
    intro k global_bound_of_local_estimates_1 ζ₂ hζ₂
    have h_le_2842 : 0 ≤ ((m : ℝ) + 1) * prime_power_residue_family_condition.neg_mul_error_bound sc 7 := by have := h_loc_18332.1; positivity
    rcases Nat.eq_zero_or_pos k with rfl | val_151
    · have h := h_arg_8374 C K₀ (by omega) (by omega) (w := w) (𝓔 := 𝓔) (kl := kl) (linear_approximation_filter := linear_approximation_filter) (h_loc_2635 K₀ (by omega)) hT hε hκ
        h_loc_10017 h_loc_6687 hΘ h_loc_16224 (h_le_1970 K₀ (by omega)) hϖ hR1 h_le_389 hinj hsz' h_le_5243 (h_loc_547 K₀ (by omega)) h_le_2271 hm
        (h_le_4593 K₀ (by omega)) h_loc_19175 ζ₂ hζ₂
      refine FiniteIndexData.family_le_mono h ?_
      have h_loc_21661 : (exists_nonvanishing_differentiable_multiplier : ℝ) ≤ (CompatibleRealComplexCoordinates : ℝ) + exists_nonvanishing_differentiable_multiplier := le_add_of_nonneg_left (Nat.cast_nonneg CompatibleRealComplexCoordinates)
      exact mul_le_mul h_loc_21661 (le_add_of_nonneg_left hbase) h_le_2842 (by positivity)
    · have h_loc_21150 : (k : ℝ) ≤ m := by exact_mod_cast global_bound_of_local_estimates_1.le
      have h := ResidueMeasure_1.combine_residue_estimates         hFs hrank (c := c) (K₀ := K₀) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) integral_finset (h_loc_2635 K₀ (by omega)) (h_le_4151 cF (by omega)) (h_le_2787 cF (by omega)) hT hε congruent_one_pow hη hκ h_le_1469 hmn
        h_loc_10017 h_loc_6687 h_le_7869 h_le_6454 hΘ h_loc_16224 (h_le_1970 K₀ (by omega)) h_le_2271 exists_compatible_local_transform h_loc_10353 hϖ h_loc_13998 h_le_1483 hinj hsz' h_le_5243 (h_loc_547 K₀ (by omega)) hR1 h_le_389
        h_loc_19175 hN₁ (h_loc_16035 polynomial_index_type_3 (by omega) cF k (by omega) global_bound_of_local_estimates_1.le) hsq val_151 global_bound_of_local_estimates_1 ζ₂ hζ₂
      refine FiniteIndexData.family_le_mono h ?_
      have projective_scalar_extension : (CompatibleRealComplexCoordinates : ℝ) ≤ (CompatibleRealComplexCoordinates : ℝ) + exists_nonvanishing_differentiable_multiplier := le_add_of_nonneg_right (Nat.cast_nonneg exists_nonvanishing_differentiable_multiplier)
      exact mul_le_mul projective_scalar_extension (by gcongr) (by positivity) (by positivity)
  obtain ⟨ζ₁, hζ₁⟩ : ∃ ζ₁ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc Q (ResidueMeasure_1.iterate_ball_bound g i₀ kl linear_approximation_filter m m α.2), ∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ₁ α) := by
    choose ζ₁ hζ₁ using fun α : NormalizedWeightCoordinates κ m => ResidueMeasure_1.exists_residue_cell_estimate_1 (kl := kl) h_loc_10353 h_le_313 m α.2
    exact ⟨ζ₁, hζ₁⟩
  have h_loc_22908 := ResidueMeasure_1.siegel_coordinate_estimate hmn h_loc_10353 hT h_loc_2028 hcard h_le_313 hsq (h_loc_8283 10 (by omega)) h_loc_12726 h_loc_19175 h_loc_6163 hτ₁ h_mem_2499
    h0 hk m le_rfl ζ₁ hζ₁
  have hfin := hmono hT hmn h_loc_10353 h_loc_2028 h_le_313 (h_loc_8283 cN (by omega)) h_loc_12726 ζ₁ ζ hζ₁ hζ h_loc_22908 h_loc_19175 h_loc_6163 hτ₁ h_mem_2499
  refine FiniteIndexData.family_le_mono hfin ?_
  have h_le_3914 := ResidueMeasure_1.error_mul_small_power_le_one (sc := sc) (k := 6) (by norm_num)
  have intertwine_transformed_operator := ResidueMeasure_1.error_mul_small_power_le_one (sc := sc) (k := 2) (by norm_num)
  have h_loc_3348 := (ResidueMeasure_1.exists_small_error_index sc 6).1
  have h_loc_15880 := (ResidueMeasure_1.exists_small_error_index sc 2).1
  have h_loc_17881 : √((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have hx1 : (1 : ℝ) ≤ ((κ * (m + 1) : ℕ) : ℝ) := by
      push_cast
      nlinarith only [h_le_1469, hm1]
    have h3 : Θ ^ 3 ≤ sc.T ^ (1 / 2000 : ℝ) := by
      have h := ResidueMeasure_1.pow_le_rpow_of_mul_le (j := 3) (r := 2000) h_le_5806 theta_pow_le_scale_1 (by norm_num) (by omega)
      norm_num at h ⊢
      exact h
    calc √((κ * (m + 1) : ℕ) : ℝ) ≤ √(((κ * (m + 1) : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hx1])
      _ = ((κ * (m + 1) : ℕ) : ℝ) := Real.sqrt_sq (by positivity)
      _ ≤ Θ ^ 3 := h_loc_4742
      _ ≤ sc.T ^ (1 / 2000 : ℝ) := h3
  have abv_100 : prime_power_residue_family_condition.neg_mul_error_bound sc 6 * √((κ * (m + 1) : ℕ) : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left h_loc_17881 h_loc_3348.le).trans h_le_3914
  have h2 : prime_power_residue_family_condition.neg_mul_error_bound sc 2 * √((κ * (m + 1) : ℕ) : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left h_loc_17881 h_loc_15880.le).trans intertwine_transformed_operator
  have h_loc_20093 : 2 * (polynomial_index_type_3 : ℝ) + 2 * ((CompatibleRealComplexCoordinates : ℝ) + exists_nonvanishing_differentiable_multiplier) * ((polynomial_index_type_3 : ℝ) + 2) + 632 ≤ C := by
    have h : 2 * polynomial_index_type_3 + 2 * (CompatibleRealComplexCoordinates + exists_nonvanishing_differentiable_multiplier) * (polynomial_index_type_3 + 2) + 632 ≤ C := by
      rw [hC, hA]
      linarith only []
    exact_mod_cast h
  exact ResidueMeasure_1.positive_parameter_estimate h_loc_20093 hm1 hs1 h_loc_18332.1.le h_loc_18332.2 (by positivity) abv_100 (by positivity) h2 (Real.sqrt_nonneg _) hkp

end ExtendedRiemannHypothesis_1.SignedPairingIdentities
