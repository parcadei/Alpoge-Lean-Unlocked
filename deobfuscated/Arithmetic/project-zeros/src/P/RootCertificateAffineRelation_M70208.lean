module
public import P.EqZeroOfGridVanishing_M91130
public import P.UltrascaleProfileEstimate_M07908
public import P.FiniteBallEstimate_M71805
public import P.AdmissibleScaleOfLe_M44134

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.WeightedSum_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.Base

theorem root_certificate_affine_relation {η : ℝ} {m i kl linear_approximation_filter : ℕ} (hη : 0 < η) (hm : 1 ≤ m) (h_loc_10353 : Real.log 2 / η ≤ linear_approximation_filter) :
    (root_enumeration_certificate_at_scale η m i).AffineRelationSystem m (-(kl : ℤ)) linear_approximation_filter := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [root_enumeration_certificate_at_scale, matrix_family_prime_weight_condition.exists_integral_adjoint_separator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have h1 : (j : ℝ) ≤ j' := by exact_mod_cast hjj'
      have h2 := div_le_div_of_nonneg_right (by linarith : (i : ℝ) + j ≤ i + j') hm0.le
      linarith
    · exact le_rfl
  · intro j k
    simp only [root_enumeration_certificate_at_scale, matrix_family_prime_weight_condition.exists_integral_adjoint_separator]
    split_ifs
    · rw [Real.toNNReal_le_one]
      have : 0 ≤ ((i : ℝ) + j) / m := by positivity
      linarith
    · exact zero_le_one
  · intro j k hj
    simp only [root_enumeration_certificate_at_scale, matrix_family_prime_weight_condition.exists_integral_adjoint_separator]
    split_ifs
    · rw [Real.toNNReal_eq_zero, sub_nonpos, le_div_iff₀ hm0]
      have h1 : (m : ℝ) ≤ j := by exact_mod_cast hj
      have h2 : (0 : ℝ) ≤ i := by positivity
      linarith
    · rfl
  · intro j k eva_108
    have hb : matrix_family_prime_weight_condition.admissible_scale_index η k := by
      by_contra hb
      exact eva_108 (by simp [root_enumeration_certificate_at_scale, hb])
    obtain ⟨h1, h2⟩ := hb
    constructor
    · have matrix_comparison_of_local_data : (0 : ℤ) ≤ k := by
        by_contra hk
        have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        linarith
      omega
    · have h3 : ((k : ℝ) + 1) * η ≤ Real.log (8 / 5) := by
        have := Real.log_le_log (Real.exp_pos _) h2
        rwa [Real.log_exp] at this
      have h4 : Real.log (8 / 5) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
      have abv_100 : (k : ℝ) + 1 < Real.log 2 / η := by
        rw [lt_div_iff₀ hη]
        linarith
      have h7 : (k : ℝ) < ((linear_approximation_filter : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast h7

theorem exists_scale_extension_threshold (hH : com_125.galois_field_measure_condition) : ∀ ce : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (C : ℕ) (B x : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (h η ε Θ : ℝ) (m κ kl linear_approximation_filter N R : ℕ),
    ModularScaleParameters ce C c B x sc h η ε Θ m κ kl linear_approximation_filter N R →
    ∀ (Q : ℕ) [NeZero Q], (h * sc.T) ^ c ≤ Q → 3 * sc.n * Real.log sc.Y ≤ Real.log Q →
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → ∀ i : ℕ, Nonempty (w.InvariantPairApproximation sc Q ((root_enumeration_certificate_at_scale η m i).concatenate_intervals h η)) := by
  intro ce
  obtain ⟨cF, hF⟩ := ScaledFiltrationCompatibility.FinitePartition_3.ultrascale_profile_estimate hH ce
  refine ⟨max (2 * cF) 1, fun c hc => ?_⟩
  intro C B x w sc h η ε Θ m κ kl linear_approximation_filter N R hS Q _ hQ h3 h_loc_2990 i
  have h_le_5645 : 2 * cF ≤ c := le_trans (le_max_left _ _) hc
  have hcF : cF ≤ c := by omega
  have h_loc_24702 := hS.exists_normal_closure_valuations
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_3732 : 1 ≤ h := le_trans (one_le_pow₀ pol_110) h_loc_24702.scale_pow_le_2
  have log_height_linear_family : 0 < h := hS.hh
  have h_loc_7722 : 1 ≤ h * sc.T := by nlinarith
  have hlt_103 : 0 < η := hS.hη
  have h_le_900 : η ≤ 1 / 50 := hS.complex_coordinates
  have h_le_6454 : 1 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
    have h1 := (sc.exists_computable_growth_exponent P hP)
    have h2 : 1 ≤ sc.lo := le_trans (one_le_pow₀ h_loc_7722) h_loc_24702.lower_scale_ge
    linarith [h1.1, h1.2]
  have h_loc_18451 : ScaledFiltrationCompatibility.FinitePartition_3.interval_ball_data log_height_linear_family hlt_103 h_le_900 (-(kl : ℤ)) (linear_approximation_filter : ℤ) = hS.eq_zero_of_grid_vanishing := by
    simp only [ModularScaleParameters.eq_zero_of_grid_vanishing, finite_ball_parameters, ScaledFiltrationCompatibility.FinitePartition_3.interval_ball_data]
    congr 1
    · push_cast
      ring_nf
    · first
        | omega
        | (rw [show ((linear_approximation_filter : ℤ) - -(kl : ℤ)) = ((kl + linear_approximation_filter : ℕ) : ℤ) by push_cast; ring]
           exact Int.toNat_natCast _)
  have h_le_8096 : hS.eq_zero_of_grid_vanishing.β ≤ h := by
    simp only [ModularScaleParameters.eq_zero_of_grid_vanishing, finite_ball_parameters]
    have exists_compatible_local_transform : (0 : ℝ) ≤ kl * η := by positivity
    have : Real.exp (-(kl * η)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith
  have h_ne_zero_1056 : 0 < hS.eq_zero_of_grid_vanishing.β := hS.eq_zero_of_grid_vanishing.beta_condition
  have h_loc_10353 : Real.log 2 / η ≤ linear_approximation_filter := by rw [hS.steps_eq_ceil_log_two]; exact Nat.le_ceil _
  obtain ⟨hIs, hle, h_mem_1067, -⟩ := ScaledFiltrationCompatibility.FinitePartition_3.finite_ball_estimate (root_enumeration_certificate_at_scale η m i) (root_certificate_affine_relation hlt_103 hS.m_pos h_loc_10353)
    log_height_linear_family hlt_103 h_le_900
  rw [h_loc_18451] at h_mem_1067
  have h_loc_13864 : nonnegative_function_family_bound sc.n ((root_enumeration_certificate_at_scale η m i).concatenate_intervals h η) :=
    ⟨hIs.1, hIs.2.1, hIs.2.2.1, fun j hj => hIs.2.2.2 j (le_trans hS.nat_abs_le_level_bound hj)⟩
  have h_mem_2083 : 0 ≤ hS.eq_zero_of_grid_vanishing.β * sc.T := by positivity
  have hB : (hS.eq_zero_of_grid_vanishing.β * sc.T) ^ cF ≤ (h * sc.T) ^ cF :=
    pow_le_pow_left₀ h_mem_2083 (mul_le_mul_of_nonneg_right h_le_8096 (by linarith)) cF
  have hG : (hS.eq_zero_of_grid_vanishing.β * sc.T) ^ cF ≤ sc.G := by
    rcases le_total (hS.eq_zero_of_grid_vanishing.β * sc.T) 1 with h_le_3549 | h_loc_18989
    · exact le_trans (pow_le_one₀ h_mem_2083 h_le_3549) (le_trans (one_le_pow₀ h_loc_7722) h_loc_24702.bound_eq_trans)
    · exact le_trans (pow_le_pow_right₀ h_loc_18989 hcF) hS.finite_family_bound_17
  have h_loc_3705 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q)
  have h_ne_zero_368 : (0 : ℝ) < Q := by linarith
  have h_loc_13118 : 0 < sc.Y ^ sc.n := by positivity
  have hA : (sc.Y ^ sc.n) ^ 3 ≤ (Q : ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) h_ne_zero_368, Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have submodule_independence : ((hS.eq_zero_of_grid_vanishing.β * sc.T) ^ cF) ^ 2 ≤ (Q : ℝ) := by
    calc ((hS.eq_zero_of_grid_vanishing.β * sc.T) ^ cF) ^ 2 ≤ ((h * sc.T) ^ cF) ^ 2 := pow_le_pow_left₀ (by positivity) hB 2
      _ = (h * sc.T) ^ (2 * cF) := by rw [← pow_mul, Nat.mul_comm cF 2]
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_loc_7722 h_le_5645
      _ ≤ Q := hQ
  have h_loc_13687 : sc.Y ^ sc.n * (hS.eq_zero_of_grid_vanishing.β * sc.T) ^ cF ≤ Q := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) h_ne_zero_368.le ?_
    calc (sc.Y ^ sc.n * (hS.eq_zero_of_grid_vanishing.β * sc.T) ^ cF) ^ 6
        = ((sc.Y ^ sc.n) ^ 3) ^ 2 * (((hS.eq_zero_of_grid_vanishing.β * sc.T) ^ cF) ^ 2) ^ 3 := by ring
      _ ≤ (Q : ℝ) ^ 2 * (Q : ℝ) ^ 3 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hA 2) (pow_le_pow_left₀ (by positivity) submodule_independence 3)
          (by positivity) (by positivity)
      _ = (Q : ℝ) ^ 5 := by ring
      _ ≤ (Q : ℝ) ^ 6 := pow_le_pow_right₀ h_loc_3705 (by norm_num)
  have h_loc_3903 : Real.log Q ≤ sc.T := by
    refine le_trans h_loc_2990 ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  exact hF w sc hS.eq_zero_of_grid_vanishing (Full_1.LocalPlaceEstimates.AdmissibleScales.admissible_scale_of_le hcF hS.wide) hG h_loc_24702.eval_fderiv_eq_sum hS.mem_log_set _ Q h_loc_13864 h_mem_1067 hle
    h_loc_13687 h_loc_3903

end ExtendedRiemannHypothesis_1.Base.WeightedSum_1
