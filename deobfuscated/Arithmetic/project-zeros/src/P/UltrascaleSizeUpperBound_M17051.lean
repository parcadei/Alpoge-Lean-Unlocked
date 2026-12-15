module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.SquareCornerBoundsMap_M16091
public import P.ExistsUniformPrimeGrowthBound_M32319
public import P.UltrascaleProfileEstimate_M07908
public import P.ConcatenateIntervalsBound_M72443
public import P.AdmissibleScaleOfLe_M09968
public import P.SevenLeScale_M02033

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2.FiniteWeightSum

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

theorem ultrascale_size_upper_bound (hH : galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (M m q₃ : ℕ),
    FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → UltrascaleParameterBounds c Θ sc h η M → (m : ℝ) ≤ sc.n →
    sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₃ →
    ∀ P : RootEnumerationCertificate, P.AffineRelationSystem m 0 (integer_scale η) →
      (∀ (Q : ℕ) [NeZero Q], (q₃ : ℝ) ≤ Q → Real.log Q ≤ Θ →
        ∃ ζ : ResidueCellEstimate w sc Q (P.concatenate_intervals h η), prime_power_residue_family_condition.ResidueMomentBounds ζ) ∧
      (∀ (Q : ℕ) [NeZero Q], (q₃ : ℝ) ≤ Q → Real.log Q ≤ sc.T →
        Nonempty (w.InvariantPairApproximation sc Q (P.concatenate_intervals h η))) := by
  obtain ⟨tot_100, hC⟩ := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.exists_uniform_prime_growth_bound hH
  refine ⟨tot_100, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.ultrascale_profile_estimate hH ce
  refine ⟨max (max tot_100 cF) 2, fun c hc => ?_⟩
  have h_loc_19548 : tot_100 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcF : cF ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have nor_101 : 2 ≤ c := le_trans (le_max_right _ _) hc
  intro Θ B x w sc h η M m q₃ hS hSt hm h_ne_zero_406 P hP
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110).trans hS.scale_pow_le_2
  have log_height_linear_family : (0 : ℝ) < h := by linarith
  have h_loc_16353 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
  have hlt_103 := hSt.coeff_gap_sub_one
  have h_le_7144 := hSt.error_le_inv_two_pow
  have h_le_900 : η ≤ 1 / 50 := h_le_7144.trans (by norm_num)
  have hmN : m ≤ sc.n := by exact_mod_cast hm
  have h_lt_228 : (7 : ℝ) ≤ sc.Y := sc.seven_le_scale
  have h_loc_7234 := hSt.ge
  have theta_pow_le_scale_1 : Θ ≤ sc.T / 4 := by
    have h2 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ (by linarith) nor_101).trans hSt.pow_le
    nlinarith
  have h_le_2965 : 0 ≤ integer_scale η := Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hlt_103.le)
  have h_loc_18653 : ((integer_scale η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := Int.ceil_lt_add_one _
  set K : ℕ := (integer_scale η).toNat with h_loc_10744
  have hne_109 : (K : ℤ) = integer_scale η := Int.toNat_of_nonneg h_le_2965
  have h_loc_5254 : (K : ℝ) = ((integer_scale η : ℤ) : ℝ) := by rw [← hne_109]; norm_cast
  have h_le_3975 : Real.log 1.8 ≤ 0.7 := by
    have h1 : Real.log 1.8 ≤ Real.log 2 := Real.log_le_log (by norm_num) (by norm_num)
    linarith [Real.log_two_lt_d9]
  have h_le_306 : 0 ≤ Real.log 1.8 := Real.log_nonneg (by norm_num)
  have h_le_363 : (K : ℝ) ≤ sc.T := by
    have h1 : Real.log 1.8 / η ≤ Real.log 1.8 * Θ := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hSt.eta h_le_306
    nlinarith
  have h_loc_12435 : (K : ℝ) * η ≤ Real.log 1.8 + η := by
    have h1 := mul_lt_mul_of_pos_right h_loc_18653 hlt_103
    have h2 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    rw [h_loc_5254]; linarith
  have h_le_1081 : Real.exp η * (1 - η) ≤ 1 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 := Real.exp_pos η
    calc Real.exp η * (1 - η) ≤ Real.exp η * Real.exp (-η) := by
          apply mul_le_mul_of_nonneg_left _ h2.le; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  have h_le_4759 : Real.exp η ≤ 1.0002 := by
    have h1 : (0 : ℝ) < 1 - η := by linarith
    nlinarith [Real.exp_pos η]
  have h_le_5467 : Real.exp ((K : ℝ) * η) ≤ 1.81 := by
    calc Real.exp ((K : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h_loc_12435
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1.81 := by linarith
  let g : FiniteSetWithZeroAndFinset := ⟨h, η, K, log_height_linear_family, hlt_103, h_le_900⟩
  have hW : AdmissibleScale c sc g sc.T :=
    ⟨h_le_363, by show Real.exp ((K : ℝ) * η) ≤ sc.T; linarith [sc.hundred_le_thirtieth_power], hS.scale_pow_le_2, hS.lower_scale_ge, hS.bound_trans_eq,
      hS.valuation_identity, hS.thin, hS.scale_bounds_1⟩
  have hon : g.is_ball_bound (P.concatenate_intervals h η) := RootEnumerationCertificate.interval_condition_of_affine_relation hP g le_rfl hne_109.ge
  have h_le_3549 : ∀ j μ, P.concatenate_intervals h η j μ ≤ 1 := by
    intro j μ; unfold RootEnumerationCertificate.concatenate_intervals; split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  refine ⟨fun Q _ hQ h_le_4437 => ?_, fun Q _ hQ h_le_4437 => ?_⟩
  · have heC : sc.e ≤ (sc.T ^ tot_100)⁻¹ := by
      rw [hS.eval_fderiv_eq_sum]; exact inv_anti₀ (pow_pos adj_101 _) (pow_le_pow_right₀ pol_110 hce)
    have h_loc_2635 : FiniteMeasureScaleBounds tot_100 sc g := ⟨⟨heC, hS.prime_estimate_identity⟩, com_125.LogarithmicSums_1.admissible_scale_of_le hW h_loc_19548⟩
    have analytic_polynomial_condition_13 : (g.β * sc.T) ^ tot_100 ≤ sc.G := (pow_le_pow_right₀ h_loc_16353 h_loc_19548).trans hS.bound_eq_trans
    have h_le_3087 : Real.exp ((K : ℝ) * g.η) ≤ ((2 : ℕ) : ℝ) * (1 - 1 / sc.T) := by
      have h1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) sc.hundred_le_thirtieth_power
      show Real.exp ((K : ℝ) * η) ≤ ((2 : ℕ) : ℝ) * (1 - 1 / sc.T)
      push_cast; linarith
    have h_exists_52 : ∀ j μ, P.concatenate_intervals h η j μ ≠ 0 → ∃ i ∈ Finset.Ico 0 (0 + K), μ ∈ g.tendsto_centered_value_log i := by
      intro j μ eva_108
      by_contra hno
      apply eva_108
      apply hon.2 j μ
      intro i hi hμ
      exact hno ⟨i, Finset.mem_Ico.mpr ⟨Nat.zero_le _, by simp only [zero_add]; exact hi⟩, hμ⟩
    have hq : ((2 : ℕ) : ℝ) ^ m * sc.T ^ tot_100 ≤ Q := by
      have h1 : (2 : ℝ) ^ m ≤ sc.Y ^ sc.n :=
        (pow_le_pow_right₀ (by norm_num) hmN).trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)
      have h2 : sc.T ^ tot_100 ≤ (h * sc.T) ^ c :=
        (pow_le_pow_left₀ adj_101.le (by nlinarith) tot_100).trans (pow_le_pow_right₀ h_loc_16353 h_loc_19548)
      have h3 : (2 : ℝ) ^ m * sc.T ^ tot_100 ≤ sc.Y ^ sc.n * (h * sc.T) ^ c :=
        mul_le_mul h1 h2 (pow_pos adj_101 _).le (pow_nonneg (by linarith) _)
      push_cast; linarith
    exact hC w sc g h_loc_2635 analytic_polynomial_condition_13 2 Nat.prime_two (by push_cast; linarith [sc.hundred_le_thirtieth_power]) 0 K
      (Nat.zero_add K).le h_le_3087 (P.concatenate_intervals h η) m hmN (RootEnumerationCertificate.concatenate_intervals_bound_1 hP h η) h_le_3549 hon
      h_exists_52 Q hq (h_le_4437.trans theta_pow_le_scale_1)
  · have h_loc_1368 : P.AffineRelationSystem sc.n 0 (integer_scale η) :=
      ⟨hP.1, hP.2.1, fun j k hj => hP.2.2.1 j k (hmN.trans hj), hP.2.2.2⟩
    have h_loc_23403 : (g.β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ h_loc_16353 hcF).trans hS.bound_eq_trans
    have h_loc_17049 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q := by
      have h2 : (h * sc.T) ^ cF ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_loc_16353 hcF
      have h3 : sc.Y ^ sc.n * (h * sc.T) ^ cF ≤ sc.Y ^ sc.n * (h * sc.T) ^ c :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _)
      show sc.Y ^ sc.n * (h * sc.T) ^ cF ≤ Q
      linarith
    exact hF w sc g (com_125.LogarithmicSums_1.admissible_scale_of_le hW hcF) h_loc_23403 hS.eval_fderiv_eq_sum hS.prime_estimate_identity (P.concatenate_intervals h η) Q
      (RootEnumerationCertificate.concatenate_intervals_bound_1 h_loc_1368 h η) hon h_le_3549 h_loc_17049 h_le_4437

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2.FiniteWeightSum
