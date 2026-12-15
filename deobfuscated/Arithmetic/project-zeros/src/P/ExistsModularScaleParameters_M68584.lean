module
public import P.EqZeroOfGridVanishing_M91130
public import P.ExistsUniformPrimeThresholds_M88318
public import P.UniformWeightScaleEstimate_M27595

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.FiniteLogWeights.WeightLogBounds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Base

theorem exists_modular_scale_parameters (hH : com_125.galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ cS c₀ : ℕ, ∀ C c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (h η ε Θ : ℝ) (m κ kl linear_approximation_filter N R : ℕ),
    ModularScaleParameters ce C c B x sc h η ε Θ m κ kl linear_approximation_filter N R →
    ∀ P : RootEnumerationCertificate, P.AffineRelationSystem m (-(kl : ℤ)) linear_approximation_filter →
      (∀ (Q : ℕ) [NeZero Q], ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ Real.log Q →
        Real.log Q ≤ sc.T / 4 → Nonempty (w.InvariantPairApproximation sc Q (P.concatenate_intervals h η))) ∧
      ∀ (q : ℕ) [NeZero q], (16 / ε) ^ m * sc.T ^ cS ≤ q → Real.log q ≤ sc.T / 4 →
        ∃ ζ : ResidueCellEstimate w sc q (P.concatenate_intervals h η), ResidueMomentBounds ζ := by
  obtain ⟨h_arg_12463, hce⟩ := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.exists_uniform_prime_thresholds hH
  refine ⟨h_arg_12463, fun ce h_loc_12517 => ?_⟩
  obtain ⟨cS, h_mem_621⟩ := hce ce h_loc_12517
  refine ⟨cS, max cS 3, fun C c hc B x w sc h η ε Θ m κ kl linear_approximation_filter N R hS P hP => ?_⟩
  have h_le_2226 : cS ≤ c := le_trans (le_max_left _ _) hc
  have hc3 : 3 ≤ c := le_trans (le_max_right _ _) hc
  have hη := hS.hη
  have complex_coordinates := hS.complex_coordinates
  have hε := hS.ε_pos
  have hε' := hS.epsilon_le_one_div_hundred
  have hΘ := hS.hundred_le_theta
  have h_le_7869 := hS.scale_upper_bound_1
  have h_le_2539 := hS.log_radius_bound
  have theta_pow_le_scale_1 : Θ ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith) hc3) hS.finite_family_condition_35
  have h_loc_3391 : Θ ^ 3 = Θ * Θ * Θ := by ring
  have h_le_8536 : 100 * Θ ≤ Θ * Θ := by nlinarith
  have h_le_6599 : 100 * (Θ * Θ) ≤ Θ * Θ * Θ := by nlinarith
  have h_loc_22210 : 100 ≤ sc.T := by nlinarith
  have adj_101 : 0 < sc.T := by linarith
  have h_loc_13060 : (10 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith [show (10 : ℝ)⁻¹ = 1 / 10 by norm_num]
  have h_le_3421 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by linarith)
  have h_le_6330 : Real.log ε⁻¹ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hε)
    linarith
  have h_loc_5194 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_le_4425 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have he1 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have h_le_1081 : Real.exp η ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have h_le_4360 : Real.exp (2 * η) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have h_lt_1029 : Real.exp (2 * η) < 2.7182818286 := by
    have := Real.exp_one_lt_d9
    linarith
  have h_loc_10353 : (linear_approximation_filter : ℝ) * η < Real.log 2 + η := by
    have h1 : (linear_approximation_filter : ℝ) < Real.log 2 / η + 1 := by
      rw [hS.steps_eq_ceil_log_two]
      exact Nat.ceil_lt_add_one (div_nonneg h_le_4425 hη.le)
    have := mul_lt_mul_of_pos_right h1 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have exists_compatible_local_transform : (kl : ℝ) * η < Real.log ε⁻¹ + η := by
    have h1 : (kl : ℝ) < Real.log ε⁻¹ / η + 1 := by
      rw [hS.reindex_apply_2]
      exact Nat.ceil_lt_add_one (div_nonneg h_le_3421 hη.le)
    have := mul_lt_mul_of_pos_right h1 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h_loc_1867 : (linear_approximation_filter : ℝ) ≤ Θ + 1 := by
    have h1 : (linear_approximation_filter : ℝ) < Real.log 2 / η + 1 := by
      rw [hS.steps_eq_ceil_log_two]
      exact Nat.ceil_lt_add_one (div_nonneg h_le_4425 hη.le)
    have h2 : Real.log 2 / η ≤ 1 * Θ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul h_loc_5194.le h_le_2539 (inv_nonneg.mpr hη.le) (by norm_num)
    linarith
  have h_loc_1686 : (kl : ℝ) ≤ Θ * Θ + 1 := by
    have h1 : (kl : ℝ) < Real.log ε⁻¹ / η + 1 := by
      rw [hS.reindex_apply_2]
      exact Nat.ceil_lt_add_one (div_nonneg h_le_3421 hη.le)
    have h2 : Real.log ε⁻¹ / η ≤ Θ * Θ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul h_le_6330 h_le_2539 (inv_nonneg.mpr hη.le) (by linarith)
    linarith
  have form_nonneg_of_mem : ⌊8 / ε⌋₊ ≠ 0 := (Nat.floor_pos.mpr (by rw [le_div_iff₀ hε]; linarith)).ne'
  obtain ⟨q₀, h_arg_3603, h_arg_12269, h_le_3480⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊8 / ε⌋₊ form_nonneg_of_mem
  have h_le_7455 : 8 * ε⁻¹ ≤ (q₀ : ℝ) := by
    have h1 := Nat.lt_floor_add_one (8 / ε)
    have h2 : ((⌊8 / ε⌋₊ : ℕ) : ℝ) + 1 ≤ q₀ := by exact_mod_cast h_arg_12269
    have h3 : (8 : ℝ) / ε = 8 * ε⁻¹ := div_eq_mul_inv _ _
    linarith
  have h_loc_20388 : (q₀ : ℝ) ≤ 16 / ε := by
    have h1 : (q₀ : ℝ) ≤ 2 * ((⌊8 / ε⌋₊ : ℕ) : ℝ) := by exact_mod_cast h_le_3480
    have h2 := Nat.floor_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hε.le)
    have h3 : (16 : ℝ) / ε = 2 * (8 / ε) := by ring
    linarith
  have h_loc_8255 : (q₀ : ℝ) ≤ sc.T := by
    have h3 : (16 : ℝ) / ε = 16 * ε⁻¹ := by ring
    nlinarith
  have hSup := h_mem_621 c h_le_2226 B x w sc h η m (-(kl : ℤ)) (linear_approximation_filter : ℤ) q₀
    (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4) hS.exists_normal_closure_valuations hS.exists_small_power_specialization hη complex_coordinates
    (by omega) h_arg_3603 h_loc_8255
    (by
      refine le_trans (Real.exp_le_exp.mpr (?_ : _ ≤ Real.log 2 + Real.log ε⁻¹ + 2 * η)) ?_
      · push_cast
        linarith
      · rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (inv_pos.mpr hε)]
        have h1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_loc_22210
        have h2 : 8 * ε⁻¹ * (99 / 100) ≤ (q₀ : ℝ) * (1 - 1 / sc.T) :=
          mul_le_mul h_le_7455 (by linarith) (by norm_num) (by positivity)
        have h3 : 2 * ε⁻¹ * Real.exp (2 * η) ≤ 2 * ε⁻¹ * 2.7182818286 :=
          mul_le_mul_of_nonneg_left h_lt_1029.le (by positivity)
        nlinarith)
    (by
      refine le_trans (Real.exp_le_exp.mpr (?_ : _ ≤ Real.log ε⁻¹ + η)) ?_
      · push_cast
        linarith
      · rw [Real.exp_add, Real.exp_log (inv_pos.mpr hε)]
        have h1 : ε⁻¹ * Real.exp η ≤ Θ * 3 :=
          mul_le_mul h_le_7869 (by linarith) (Real.exp_pos _).le (by linarith)
        nlinarith)
    (by
      have hβ := hS.mem_log_set
      simp only [finite_ball_parameters] at hβ
      convert hβ using 3 <;> (push_cast; ring))
    (by
      refine le_trans (Real.exp_le_exp.mpr (?_ : _ ≤ Real.log 2 + η)) ?_
      · push_cast
        linarith
      · rw [Real.exp_add, Real.exp_log (by norm_num)]
        nlinarith)
    (by
      push_cast
      nlinarith)
    hS.nat_abs_le_level_bound le_rfl le_rfl
  obtain ⟨h_cont_47, hcell⟩ := hSup P hP
  refine ⟨fun Q h_ne_zero_368 h_loc_3705 h_le_3344 => @h_cont_47 Q h_ne_zero_368 h_loc_3705 h_le_3344, fun q tan_101 tangent_size_one_of_height_axioms rat_norm_inv_two_le_one => @hcell q tan_101 ?_ rat_norm_inv_two_le_one⟩
  have h_lt_382 : (0 : ℝ) < 16 / ε := div_pos (by norm_num) hε
  have hpos : 0 < (16 / ε) ^ m * sc.T ^ cS := mul_pos (pow_pos h_lt_382 m) (pow_pos adj_101 cS)
  have h1 := Real.log_le_log hpos tangent_size_one_of_height_axioms
  rw [Real.log_mul (pow_pos h_lt_382 m).ne' (pow_pos adj_101 cS).ne', Real.log_pow, Real.log_pow] at h1
  have h_lt_1326 : (0 : ℝ) < q₀ := by exact_mod_cast h_arg_3603.pos
  have hlq := Real.log_le_log h_lt_1326 h_loc_20388
  have h2 : (m : ℝ) * Real.log q₀ ≤ m * Real.log (16 / ε) := mul_le_mul_of_nonneg_left hlq (Nat.cast_nonneg _)
  linarith

end ExtendedRiemannHypothesis_1.Base.FiniteLogWeights.WeightLogBounds
