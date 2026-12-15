module

public import P.EqZeroOfGridVanishing_M91130
public import P.AdmissibleScaleOfSmallParameters_M09247
public import P.ExistsIntegralAdjointSeparator_M34069
public import P.HeightLeRadiusAddError_M43701
public import P.SeparatedScaleBounds_M23067
public import P.AnalyticMatrixBoundsMono_M00916
public import P.CombineResidueCoordinatesBijective_M11926
public import P.InverseScaleErrorBounds_M05341
public import P.IndexedModulusApproximationBound_M10658
public import P.MeasureValLtLe_M34013
public import P.ExistsUniformPrimeGrowthBound_M32319
public import P.FiniteBallParameterFormula_M23901
public import P.AdmissibleScaleOfLe_M09968


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.absolute_value_valuation_compatibility.FiniteWeightSums

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition ExtendedRiemannHypothesis_1.Filter

theorem exists_modular_scale_parameters_2 (hH : com_125.galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c₀ : ℕ, ∀ C c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (h η ε Θ : ℝ) (m κ kl linear_approximation_filter N R : ℕ),
    ModularScaleParameters ce C c B x sc h η ε Θ m κ kl linear_approximation_filter N R →
    ∀ (W : ℕ) [NeZero W], (16 / ε) ^ m * sc.T ^ c ≤ W → W ≤ N →
    ∃ ζ : ∀ α : NormalizedWeightCoordinates κ m, ResidueCellEstimate w sc W ((root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) α.2).concatenate_intervals h η), ∀ α, ResidueMomentBounds (ζ α) := by
  obtain ⟨tot_100, hC⟩ := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.exists_uniform_prime_growth_bound hH
  refine ⟨tot_100, fun ce hce => ⟨max tot_100 2, fun C c hc => ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl linear_approximation_filter N R hS W _ hW h_loc_14161
  have h_loc_19548 : tot_100 ≤ c := le_trans (le_max_left _ _) hc
  have nor_101 : 2 ≤ c := le_trans (le_max_right _ _) hc
  have h_loc_7234 : (100 : ℝ) ≤ Θ := hS.hundred_le_theta
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_2145 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_le_5806 nor_101).trans hS.finite_family_condition_35
  have theta_pow_le_scale_1 : Θ ≤ sc.T / 4 := by nlinarith
  have integral_base_eq : (4 : ℝ) ≤ sc.T := by nlinarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have hε0 : 0 < ε := hS.ε_pos
  obtain ⟨-, -, h_loc_22088, -⟩ := hS.wide
  have h_le_1699 : (1 : ℝ) ≤ (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates kl linear_approximation_filter).β := (one_le_pow₀ pol_110).trans h_loc_22088
  have h_mem_2083 : (1 : ℝ) ≤ (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates kl linear_approximation_filter).β * sc.T :=
    one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have he : sc.e ≤ (sc.T ^ tot_100)⁻¹ := by
    rw [hS.exists_normal_closure_valuations.eval_fderiv_eq_sum]
    exact inv_anti₀ (pow_pos adj_101 _) (pow_le_pow_right₀ pol_110 hce)
  have hG : ((finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates kl linear_approximation_filter).β * sc.T) ^ tot_100 ≤ sc.G :=
    (pow_le_pow_right₀ h_mem_2083 h_loc_19548).trans hS.finite_family_bound_17
  have h_loc_5538 : (1 : ℝ) ≤ 4 / ε := by
    rw [le_div_iff₀ hε0]; linarith [hS.epsilon_le_one_div_hundred]
  have form_nonneg_of_mem : ⌊4 / ε⌋₊ ≠ 0 := (Nat.floor_pos.2 h_loc_5538).ne'
  obtain ⟨q₀, hq₀, h_arg_325, h_arg_5341⟩ := Nat.exists_prime_lt_and_le_two_mul _ form_nonneg_of_mem
  have h_le_76 : 4 / ε ≤ q₀ := by
    have h1 := Nat.lt_floor_add_one (4 / ε)
    have h2 : ((⌊4 / ε⌋₊ : ℕ) : ℝ) + 1 ≤ q₀ := by exact_mod_cast h_arg_325
    linarith
  have h_loc_21627 : (q₀ : ℝ) ≤ 8 / ε := by
    have h1 : (q₀ : ℝ) ≤ 2 * (⌊4 / ε⌋₊ : ℝ) := by exact_mod_cast h_arg_5341
    have h2 : (⌊4 / ε⌋₊ : ℝ) ≤ 4 / ε := Nat.floor_le (by linarith)
    have h3 : 8 / ε = 2 * (4 / ε) := by ring
    linarith
  have h_loc_9582 : 8 / ε ≤ 8 * Θ := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hS.scale_upper_bound_1 (by norm_num)
  have h_le_4596 : Θ ≤ sc.T / 100 := by nlinarith
  have h_loc_12004 : (q₀ : ℝ) ≤ sc.T := by linarith
  have h_lt_382 : (q₀ : ℝ) ≤ 16 / ε :=
    h_loc_21627.trans ((div_le_div_iff_of_pos_right hε0).2 (by norm_num))
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (((kl + linear_approximation_filter : ℕ) : ℝ) * η) ≤ (q₀ : ℝ) * (1 - 1 / sc.T) := by
    have h1 := NonnegativeSums.exp_index_le_inv_scale hS.hη hS.complex_coordinates hε0 hS.epsilon_le_one_div_hundred hS.steps_eq_ceil_log_two hS.reindex_apply_2
    have h2 : (3 : ℝ) / 4 ≤ 1 - 1 / sc.T := by
      have : 1 / sc.T ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) integral_base_eq
      linarith
    have h3 : 3 / ε = 4 / ε * (3 / 4) := by ring
    have h4 : 4 / ε * (3 / 4) ≤ (q₀ : ℝ) * (1 - 1 / sc.T) :=
      mul_le_mul h_le_76 h2 (by norm_num) (Nat.cast_nonneg _)
    linarith
  have hqW : (q₀ : ℝ) ^ m * sc.T ^ tot_100 ≤ W := by
    have h1 : (q₀ : ℝ) ^ m ≤ (16 / ε) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) h_lt_382 m
    have h2 : sc.T ^ tot_100 ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 h_loc_19548
    calc (q₀ : ℝ) ^ m * sc.T ^ tot_100 ≤ (16 / ε) ^ m * sc.T ^ c :=
          mul_le_mul h1 h2 (pow_pos adj_101 _).le (pow_pos (div_pos (by norm_num) hε0) _).le
      _ ≤ W := hW
  have h_le_8808 : Real.log W ≤ sc.T / 4 := by
    have polynomial_condition_6 : (1 : ℝ) ≤ W := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne W)
    have h1 : Real.log W ≤ Real.log N := Real.log_le_log (by linarith) (by exact_mod_cast h_loc_14161)
    linarith [hS.period_index_le_exp]
  have key : ∀ α : NormalizedWeightCoordinates κ m, ∃ ζ : ResidueCellEstimate w sc W ((root_enumeration_certificate_at_scale_1 m η (-(kl : ℤ)) α.2).concatenate_intervals h η), ResidueMomentBounds ζ := by
    intro α
    obtain ⟨hon, hst, hle, -⟩ :=
      NonnegativeSums.finite_ball_parameter_formula hS.hh hS.hη hS.complex_coordinates hε0 hS.epsilon_le_one_div_hundred hS.m_pos hS.steps_eq_ceil_log_two hS.reindex_apply_2 (α.2 : ℕ)
    refine hC w sc (finite_ball_parameters h η hS.hh hS.hη hS.complex_coordinates kl linear_approximation_filter) ⟨⟨he, hS.mem_log_set⟩, com_125.LogarithmicSums_1.admissible_scale_of_le hS.wide h_loc_19548⟩ hG
      q₀ hq₀ h_loc_12004 0 (kl + linear_approximation_filter) (zero_add _).le parabolic_lie_automorphism_exp_of_nilpotent_ad _ m hS.nat_abs_le_level_bound hst hle hon ?_ W hqW h_le_8808
    intro j μ eva_108
    by_contra hno
    apply eva_108
    refine hon.2 j μ fun i hi hμ => hno ⟨i, Finset.mem_Ico.2 ⟨Nat.zero_le _, ?_⟩, hμ⟩
    rw [zero_add]; exact hi
  choose ζ hζ using key
  exact ⟨ζ, hζ⟩

end ExtendedRiemannHypothesis_1.Base.absolute_value_valuation_compatibility.FiniteWeightSums
