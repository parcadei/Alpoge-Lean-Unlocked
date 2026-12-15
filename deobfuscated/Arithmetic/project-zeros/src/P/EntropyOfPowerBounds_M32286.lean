module

public import P.UltrascalePowerBounds_M06661
public import P.LocalExponentSumSubCorrection_M52190
public import P.UltrascaleProfileEstimate_M07908
public import P.FiniteBallEstimate_M71805
public import P.ExistsUniformPrimeGrowthBound_M32319
public import P.NumberFieldApproximationData_M04769

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2.FiniteWeightedSums
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

theorem exp_scale_bound {ce c : ℕ} {B x : ℝ} {sc : RationalUltrascale} {h η : ℝ} (hS : ExtendedRiemannHypothesis_1.FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h)
    (hh : 0 < h) (hη : 0 < η) (complex_coordinates : η ≤ 1 / 50) {k₁ : ℤ} (hk : 0 ≤ k₁)
    (val_151 : Real.exp (k₁ * η) ≤ sc.T) (hK : (k₁ : ℝ) ≤ sc.T) {c' : ℕ} (hc : 2 * c' + 2 ≤ c) :
    AdmissibleScale c' sc (ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 k₁) sc.T ∧
      ((ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 k₁).β * sc.T) ^ c' ≤ sc.G := by
  have pol_110 : 1 ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : 0 < sc.T := by linarith
  have hKc : (((k₁ - 0).toNat : ℕ) : ℝ) = (k₁ : ℝ) := by
    have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hk)
    rw [sub_zero] at h1 ⊢
    exact_mod_cast h1
  have hβ : (ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 k₁).β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have h_loc_16353 : 1 ≤ h := le_trans (one_le_pow₀ pol_110) hS.scale_pow_le_2
  have h_loc_7722 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_loc_16353 pol_110
  have hcc : c' ≤ c := by omega
  have ten_101 : (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_loc_7722 hcc
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hS.valuation_identity, ?_, hS.scale_bounds_1⟩, ?_⟩
  · show (((k₁ - 0).toNat : ℕ) : ℝ) ≤ sc.T
    rw [hKc]
    exact hK
  · show Real.exp ((((k₁ - 0).toNat : ℕ) : ℝ) * η) ≤ sc.T
    rw [hKc]
    exact val_151
  · rw [hβ]
    exact (pow_le_pow_right₀ pol_110 hcc).trans hS.scale_pow_le_2
  · rw [hβ]
    exact ten_101.trans hS.lower_scale_ge
  · rw [hβ]
    exact ten_101.trans hS.bound_trans_eq
  · intro P hP
    obtain ⟨hl, hr⟩ := hS.thin P hP
    refine ⟨hl, hr.trans ?_⟩
    have : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 hcc)
    gcongr
  · rw [hβ]
    exact ten_101.trans hS.bound_eq_trans

theorem exp_integer_scale_bounds {sc : RationalUltrascale} {η : ℝ} (hη : 0 < η) (complex_coordinates : η ≤ 1 / 50) (h_loc_17807 : η⁻¹ ≤ sc.T - 1) :
    0 ≤ integer_scale η ∧ ((integer_scale η : ℤ) : ℝ) ≤ sc.T ∧ Real.exp ((integer_scale η : ℝ) * η) ≤ 5 * (1 - 1 / sc.T) ∧
      Real.exp ((integer_scale η : ℝ) * η) ≤ sc.T := by
  have hT := sc.hundred_le_thirtieth_power
  have hl : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have exc_100 : Real.log 1.8 < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  have hlt := Real.log_two_lt_d9
  have hgt := Real.log_two_gt_d9
  have hc := Int.ceil_lt_add_one (Real.log 1.8 / η)
  have hc0 : (0 : ℝ) ≤ Real.log 1.8 / η := div_nonneg hl.le hη.le
  have hw : (integer_scale η : ℝ) < Real.log 1.8 / η + 1 := hc
  have hw0 : 0 ≤ integer_scale η := by
    unfold integer_scale
    exact Int.ceil_nonneg hc0
  have height_ratio_le : Real.log 1.8 / η ≤ η⁻¹ := by
    rw [div_eq_mul_inv]
    have : Real.log 1.8 ≤ 1 := by linarith
    nlinarith [inv_pos.2 hη]
  have height_bound_prod : (integer_scale η : ℝ) * η ≤ Real.log 1.8 + 1 / 50 := by
    have e1 : (integer_scale η : ℝ) * η ≤ (Real.log 1.8 / η + 1) * η := mul_le_mul_of_nonneg_right hw.le hη.le
    have e2 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    linarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp ((integer_scale η : ℝ) * η) ≤ 1.8 * 2 := by
    calc Real.exp ((integer_scale η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + Real.log 2) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 1.8 * 2 := by
          rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
  have hinv : 1 / sc.T ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  refine ⟨hw0, by linarith, by linarith, by linarith⟩

theorem entropy_of_power_bounds (hH : galois_field_measure_condition) : ∃ tot_100 : ℕ, ∀ ce : ℕ, tot_100 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (B x : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m : ℕ) (P : RootEnumerationCertificate),
    ExtendedRiemannHypothesis_1.FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → 0 < η → η ≤ 1 / 50 → η⁻¹ ≤ sc.T - 1 → m ≤ sc.n → P.AffineRelationSystem m 0 (integer_scale η) →
    (∀ (Q : ℕ) [NeZero Q], sc.Y ^ sc.n * (h * sc.T) ^ c ≤ Q → Real.log Q ≤ sc.T →
        Nonempty (w.InvariantPairApproximation sc Q (P.concatenate_intervals h η))) ∧
      ∀ (q : ℕ) [NeZero q], (5 : ℝ) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
        ∃ ζ : ExtendedRiemannHypothesis_1.ResidueCellEstimate w sc q (P.concatenate_intervals h η), ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ResidueMomentBounds ζ := by
  obtain ⟨tot_100, hC⟩ := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.exists_uniform_prime_growth_bound hH
  refine ⟨tot_100, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.ultrascale_profile_estimate hH ce
  refine ⟨2 * (cF + tot_100) + 2, fun c hc => ?_⟩
  intro B x w sc h η m P hS hη complex_coordinates h_loc_17807 hm hP
  have pol_110 : 1 ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : 0 < sc.T := by linarith
  have hh : 0 < h := lt_of_lt_of_le (pow_pos adj_101 c) hS.scale_pow_le_2
  have h_loc_16353 : 1 ≤ h := le_trans (one_le_pow₀ pol_110) hS.scale_pow_le_2
  have h_loc_7722 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_loc_16353 pol_110
  obtain ⟨hw0, h_mem_1890, h_le_2916, h_loc_10541⟩ := exp_integer_scale_bounds (sc := sc) hη complex_coordinates h_loc_17807
  obtain ⟨h_le_1248, h_loc_23403⟩ := exp_scale_bound hS hh hη complex_coordinates hw0 h_loc_10541 h_mem_1890 (c' := cF) (by omega)
  obtain ⟨h_le_4505, analytic_polynomial_condition_13⟩ := exp_scale_bound hS hh hη complex_coordinates hw0 h_loc_10541 h_mem_1890 (c' := tot_100) (by omega)
  have hβ : (ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (integer_scale η)).β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have hτ : (ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (integer_scale η)).β⁻¹ ≤ sc.τ := by
    rw [hβ]
    exact hS.prime_estimate_identity
  obtain ⟨hst, h_le_3549, h_mem_1067, h_mem_156⟩ := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.finite_ball_estimate P hP hh hη complex_coordinates
  have h_loc_7690 : nonnegative_function_family_bound sc.n (P.concatenate_intervals h η) :=
    ⟨hst.1, hst.2.1, hst.2.2.1, fun j hj => hst.2.2.2 j (hm.trans hj)⟩
  refine ⟨fun Q _ hQ h_le_4437 => ?_, fun q _ hq hlq => ?_⟩
  · refine hF w sc _ h_le_1248 h_loc_23403 hS.eval_fderiv_eq_sum hτ (P.concatenate_intervals h η) Q h_loc_7690 h_mem_1067 h_le_3549 ?_ h_le_4437
    rw [hβ]
    refine le_trans ?_ hQ
    have : (h * sc.T) ^ cF ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_loc_7722 (by omega)
    have hY : 0 ≤ sc.Y ^ sc.n := by
      have := hS.scale_bounds_1
      obtain ⟨IntegralFieldRealization, h_le_7967⟩ :=
        Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
      have h_le_6472 : sc.lo ≤ sc.Y := ((sc.exists_computable_growth_exponent IntegralFieldRealization h_le_7967).1).trans (sc.exists_computable_growth_exponent IntegralFieldRealization h_le_7967).2
      have hle_130 : 0 ≤ sc.lo := le_trans (by positivity) hS.lower_scale_ge
      exact pow_nonneg (hle_130.trans h_le_6472) _
    exact mul_le_mul_of_nonneg_left this hY
  · refine hC w sc _ ⟨⟨?_, hτ⟩, h_le_4505⟩ analytic_polynomial_condition_13 5 Nat.prime_five (by push_cast; linarith [sc.hundred_le_thirtieth_power]) 0
      (ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.interval_ball_data hh hη complex_coordinates 0 (integer_scale η)).K (by simp) ?_ (P.concatenate_intervals h η) m hm hst h_le_3549 h_mem_1067 h_mem_156 q
      ?_ (by linarith)
    · rw [hS.eval_fderiv_eq_sum]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 hce)
    · show Real.exp ((((integer_scale η - 0).toNat : ℕ) : ℝ) * η) ≤ _
      have hKc : (((integer_scale η - 0).toNat : ℕ) : ℝ) = (integer_scale η : ℝ) := by
        have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hw0)
        rw [sub_zero] at h1 ⊢
        exact_mod_cast h1
      rw [hKc]
      push_cast
      exact h_le_2916
    · refine le_trans ?_ hq
      push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by omega)) (by positivity)

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2.FiniteWeightedSums
