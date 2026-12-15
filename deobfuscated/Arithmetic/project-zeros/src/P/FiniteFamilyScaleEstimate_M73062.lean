module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.CubicSplittingHeightData_M83958
public import P.ExistsResidueCellWithMomentBounds_M18009
public import P.UltrascaleProfileEstimate_M07908
public import P.ConcatenateIntervalsBound_M72443

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteLogSums_3.FiniteAverage_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

theorem finite_family_scale_estimate (hH : galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em : ℝ),
    CubicSplittingHeightData ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em →
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc ∧ ∀ P : RootEnumerationCertificate, P.AffineRelationSystem r k₀ ⌈Real.log 2 / η⌉ →
      (∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ Θ →
        ∃ ζ : ResidueCellEstimate w sc Q (P.concatenate_intervals h η), prime_power_residue_family_condition.ResidueMomentBounds ζ) ∧
      (∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.InvariantPairApproximation sc Q (P.concatenate_intervals h η))) := by
  refine ⟨20, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.ultrascale_profile_estimate hH ce
  refine ⟨max (cF + 11) 2500, fun c hc => ?_⟩
  have hcF : cF + 11 ≤ c := le_trans (le_max_left _ _) hc
  have h_le_7796 : 2500 ≤ c := le_trans (le_max_right _ _) hc
  intro Θ B x w sc h η β m r σ₀ _ g q q₁ k₀ D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em hY
  have hS := hY.exists_normal_closure_valuations
  have hSt := hY.step
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110).trans hS.scale_pow_le_2
  have log_height_linear_family : (0 : ℝ) < h := by linarith
  have h_loc_16353 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
  have hlt_103 := hSt.coeff_gap_sub_one
  have h_le_7144 := hSt.error_le_inv_two_pow
  have h_le_900 : η ≤ 1 / 50 := h_le_7144.trans (by norm_num)
  have h_loc_7234 := hSt.ge
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_loc_18456 : Θ ^ c ≤ sc.T := hSt.pow_le
  have h_le_1350 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_le_5806 (by omega)).trans h_loc_18456
  have theta_pow_le_scale_1 : Θ ≤ sc.T / 4 := by
    have h1 : 4 * Θ ≤ Θ ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have h_le_1600 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : Θ ^ (1000 : ℕ) ≤ sc.T := (pow_le_pow_right₀ h_le_5806 (by omega)).trans h_loc_18456
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num] at h2 ⊢
    rwa [Real.pow_rpow_inv_natCast (by linarith) (by norm_num)] at h2
  have h_loc_8922 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le pol_110 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
  have hk₀ : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hY.initial_index_nonpos
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := hY.exp_le_pow_mul_exp
  have hlk : -((k₀ : ℝ) * η) ≤ Real.log Θ := by
    rw [← Real.log_exp (-((k₀ : ℝ) * η))]
    exact Real.log_le_log (Real.exp_pos _) parabolic_lie_automorphism_exp_of_nilpotent_ad
  have hw0 : (0 : ℤ) < ⌈Real.log 2 / η⌉ := Int.ceil_pos.mpr (div_pos (Real.log_pos one_lt_two) hlt_103)
  set K : ℕ := (⌈Real.log 2 / η⌉ - k₀).toNat with h_loc_10744
  have hne_109 : (K : ℤ) = ⌈Real.log 2 / η⌉ - k₀ := Int.toNat_of_nonneg (by have := hY.initial_index_nonpos; omega)
  have h_loc_5254 : (K : ℝ) = ((⌈Real.log 2 / η⌉ : ℤ) : ℝ) - k₀ := by
    have h1 : ((K : ℤ) : ℝ) = ((⌈Real.log 2 / η⌉ - k₀ : ℤ) : ℝ) := by rw [hne_109]
    push_cast at h1
    exact h1
  have hceil : ((⌈Real.log 2 / η⌉ : ℤ) : ℝ) < Real.log 2 / η + 1 := Int.ceil_lt_add_one _
  have h_loc_12435 : (K : ℝ) * η ≤ Real.log 2 + η + Real.log Θ := by
    have h1 : (K : ℝ) * η < (Real.log 2 / η + 1) * η - k₀ * η := by
      rw [h_loc_5254, sub_mul]; linarith [mul_lt_mul_of_pos_right hceil hlt_103]
    have h2 : (Real.log 2 / η + 1) * η = Real.log 2 + η := by field_simp
    linarith
  have h_le_1081 : Real.exp η * (1 - η) ≤ 1 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 := Real.exp_pos η
    calc Real.exp η * (1 - η) ≤ Real.exp η * Real.exp (-η) := by
          apply mul_le_mul_of_nonneg_left _ h2.le; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  have h_le_4759 : Real.exp η ≤ 1.0002 := by
    have h1 : (0 : ℝ) < 1 - η := by linarith
    have h2 : Real.exp η ≤ 1 / (1 - η) := by rw [le_div_iff₀ h1]; exact h_le_1081
    have h3 : 1 / (1 - η) ≤ 1.0002 := by rw [div_le_iff₀ h1]; linarith
    exact h2.trans h3
  have h_le_5467 : Real.exp ((K : ℝ) * η) ≤ 3 * Θ := by
    calc Real.exp ((K : ℝ) * η) ≤ Real.exp (Real.log 2 + η + Real.log Θ) := Real.exp_le_exp.mpr h_loc_12435
      _ = 2 * Real.exp η * Θ := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by linarith)]
      _ ≤ 3 * Θ := by
          have := mul_le_mul_of_nonneg_right h_le_4759 (by linarith : (0 : ℝ) ≤ Θ)
          linarith
  have h_loc_6797 : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h_le_1717 : η⁻¹ ≤ Θ := hSt.eta
  have exc_100 : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
  have h_le_363 : (K : ℝ) ≤ sc.T := by
    have uniform_intermediate_valuation_condition_1 : -(k₀ : ℝ) ≤ Real.log Θ * η⁻¹ := by
      rw [le_mul_inv_iff₀ hlt_103]; linarith
    have h1 : (K : ℝ) < Real.log 2 * η⁻¹ + 1 + Real.log Θ * η⁻¹ := by
      rw [h_loc_5254]; linarith [div_eq_mul_inv (Real.log 2) η]
    have h2 : Real.log 2 * η⁻¹ ≤ 0.7 * Θ := mul_le_mul exc_100 h_le_1717 (inv_nonneg.mpr hlt_103.le) (by norm_num)
    have h3 : Real.log Θ * η⁻¹ ≤ (Θ - 1) * Θ := mul_le_mul h_loc_6797 h_le_1717 (inv_nonneg.mpr hlt_103.le) (by linarith)
    linarith
  have h_ne_zero_1056 : 0 < h * Real.exp ((k₀ : ℝ) * η) := mul_pos log_height_linear_family (Real.exp_pos _)
  let transfer_invariant_valuation_predicate : FiniteSetWithZeroAndFinset := ⟨h * Real.exp ((k₀ : ℝ) * η), η, K, h_ne_zero_1056, hlt_103, h_le_900⟩
  have h_le_8096 : transfer_invariant_valuation_predicate.β ≤ h := by
    have h1 : Real.exp ((k₀ : ℝ) * η) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := mul_le_mul_of_nonneg_right hk₀ hlt_103.le
      simpa using this)
    show h * Real.exp ((k₀ : ℝ) * η) ≤ h
    exact mul_le_of_le_one_right log_height_linear_family.le h1
  have h_le_4283 : h ≤ transfer_invariant_valuation_predicate.β * Θ := by
    have h1 : Real.exp ((k₀ : ℝ) * η) * Real.exp (-((k₀ : ℝ) * η)) = 1 := by rw [← Real.exp_add]; simp
    have h2 : h = h * Real.exp ((k₀ : ℝ) * η) * Real.exp (-((k₀ : ℝ) * η)) := by rw [mul_assoc, h1, mul_one]
    show h ≤ h * Real.exp ((k₀ : ℝ) * η) * Θ
    calc h = _ := h2
      _ ≤ h * Real.exp ((k₀ : ℝ) * η) * Θ := mul_le_mul_of_nonneg_left parabolic_lie_automorphism_exp_of_nilpotent_ad h_ne_zero_1056.le
  have h_loc_8098 : h ≤ transfer_invariant_valuation_predicate.β * sc.T := h_le_4283.trans (mul_le_mul_of_nonneg_left (by linarith) h_ne_zero_1056.le)
  have h_loc_22088 : sc.T ^ cF ≤ transfer_invariant_valuation_predicate.β := by
    have h1 : sc.T ^ cF * sc.T ≤ sc.T ^ c := by rw [← pow_succ]; exact pow_le_pow_right₀ pol_110 (by omega)
    have h2 : sc.T ^ cF * sc.T ≤ transfer_invariant_valuation_predicate.β * sc.T := (h1.trans hS.scale_pow_le_2).trans h_loc_8098
    exact le_of_mul_le_mul_right h2 adj_101
  have h_loc_21265 : (1 : ℝ) ≤ transfer_invariant_valuation_predicate.β * sc.T := one_le_mul_of_one_le_of_one_le ((one_le_pow₀ pol_110).trans h_loc_22088) pol_110
  have h_le_577 : transfer_invariant_valuation_predicate.β * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right h_le_8096 adj_101.le
  have ten_101 : ∀ n : ℕ, n ≤ c → (transfer_invariant_valuation_predicate.β * sc.T) ^ n ≤ (h * sc.T) ^ c := fun n hn =>
    (pow_le_pow_left₀ (by linarith) h_le_577 n).trans (pow_le_pow_right₀ h_loc_16353 hn)
  have hW : AdmissibleScale cF sc transfer_invariant_valuation_predicate sc.T := by
    refine ⟨h_le_363, h_le_5467.trans (by linarith), h_loc_22088, (ten_101 cF (by omega)).trans hS.lower_scale_ge,
      (ten_101 cF (by omega)).trans hS.bound_trans_eq, hS.valuation_identity, ?_, hS.scale_bounds_1⟩
    intro P hP
    obtain ⟨h1, h2⟩ := hS.thin P hP
    refine ⟨h1, h2.trans ?_⟩
    have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ cF)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega))
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hG : (transfer_invariant_valuation_predicate.β * sc.T) ^ cF ≤ sc.G := (ten_101 cF (by omega)).trans hS.bound_eq_trans
  have hτ : transfer_invariant_valuation_predicate.β⁻¹ ≤ sc.τ := by
    have h1 : h * sc.T⁻¹ ≤ transfer_invariant_valuation_predicate.β := by rw [← div_eq_mul_inv, div_le_iff₀ adj_101]; exact h_loc_8098
    have h2 := inv_anti₀ (by positivity) h1
    exact (h2.trans (le_of_eq (by rw [mul_inv, inv_inv, mul_comm]))).trans hS.scale_mul_inv_le_tau
  have hrn : r ≤ sc.n := by exact_mod_cast hY.r_le
  have h_cont_47 : ∀ P : RootEnumerationCertificate, P.AffineRelationSystem r k₀ ⌈Real.log 2 / η⌉ → ∀ (Q : ℕ) [NeZero Q], (q₁ : ℝ) ≤ Q * sc.T ^ 11 →
      Real.log Q ≤ sc.T → Nonempty (w.InvariantPairApproximation sc Q (P.concatenate_intervals h η)) := by
    intro P hP Q _ hQ h_le_4437
    have h_loc_13333 : (P.shift (-k₀)).AffineRelationSystem r 0 (⌈Real.log 2 / η⌉ - k₀) := by
      refine ⟨fun k => hP.1 (k - -k₀), fun j k => hP.2.1 j (k - -k₀), fun j k hj => hP.2.2.1 j (k - -k₀) hj,
        fun j k eva_108 => ?_⟩
      obtain ⟨a, b⟩ := hP.2.2.2 j (k - -k₀) eva_108
      constructor <;> omega
    have hst : (P.shift (-k₀)).concatenate_intervals (h * Real.exp ((k₀ : ℝ) * η)) η = P.concatenate_intervals h η := by
      rw [← RootEnumerationCertificate.concatenate_intervals_shift P h_ne_zero_1056 hlt_103 (-k₀)]
      congr 1
      rw [mul_assoc, ← Real.exp_add, show (k₀ : ℝ) * η + ((-k₀ : ℤ) : ℝ) * η = 0 by push_cast; ring,
        Real.exp_zero, mul_one]
    have hon : transfer_invariant_valuation_predicate.is_ball_bound (P.concatenate_intervals h η) := by
      have h1 := RootEnumerationCertificate.interval_condition_of_affine_relation h_loc_13333 transfer_invariant_valuation_predicate le_rfl (show ⌈Real.log 2 / η⌉ - k₀ ≤ ((K : ℕ) : ℤ) from hne_109.ge)
      rwa [show transfer_invariant_valuation_predicate.β = h * Real.exp ((k₀ : ℝ) * η) from rfl, show transfer_invariant_valuation_predicate.η = η from rfl, hst] at h1
    have h_loc_1368 : P.AffineRelationSystem sc.n k₀ ⌈Real.log 2 / η⌉ :=
      ⟨hP.1, hP.2.1, fun j k hj => hP.2.2.1 j k (hrn.trans hj), hP.2.2.2⟩
    have h_le_3549 : ∀ j μ, P.concatenate_intervals h η j μ ≤ 1 := by
      intro j μ; unfold RootEnumerationCertificate.concatenate_intervals; split_ifs
      · exact hP.2.1 _ _
      · exact zero_le_one
    have h_mem_1528 : 0 ≤ sc.Y ^ sc.n := pow_nonneg (by linarith [sc.seven_le_scale]) _
    have h_loc_17049 : sc.Y ^ sc.n * (transfer_invariant_valuation_predicate.β * sc.T) ^ cF ≤ Q := by
      have h1 : (transfer_invariant_valuation_predicate.β * sc.T) ^ cF * sc.T ^ 11 ≤ (h * sc.T) ^ c := by
        calc (transfer_invariant_valuation_predicate.β * sc.T) ^ cF * sc.T ^ 11 ≤ (h * sc.T) ^ cF * (h * sc.T) ^ 11 :=
              mul_le_mul (pow_le_pow_left₀ (by linarith) h_le_577 _) (pow_le_pow_left₀ adj_101.le (le_mul_of_one_le_left adj_101.le h_le_3732) _)
                (by positivity) (by positivity)
          _ = (h * sc.T) ^ (cF + 11) := by rw [pow_add]
          _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_loc_16353 hcF
      have h2 : sc.Y ^ sc.n * (transfer_invariant_valuation_predicate.β * sc.T) ^ cF * sc.T ^ 11 ≤ Q * sc.T ^ 11 := by
        calc _ = sc.Y ^ sc.n * ((transfer_invariant_valuation_predicate.β * sc.T) ^ cF * sc.T ^ 11) := by ring
          _ ≤ sc.Y ^ sc.n * (h * sc.T) ^ c := mul_le_mul_of_nonneg_left     h1 h_mem_1528
          _ ≤ q₁ := hY.scale_product_le_first_modulus
          _ ≤ Q * sc.T ^ 11 := hQ
      exact le_of_mul_le_mul_right h2 (by positivity)
    exact hF w sc transfer_invariant_valuation_predicate hW hG hS.eval_fderiv_eq_sum hτ (P.concatenate_intervals h η) Q (RootEnumerationCertificate.concatenate_intervals_bound_1 h_loc_1368 h η) hon h_le_3549 h_loc_17049 h_le_4437
  have h_loc_22471 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := by
    refine ⟨?_, hSt.log_growth_bound_1.trans h_le_1600, ?_⟩
    · have h0 : (10 : ℝ) ^ 2 ≤ Θ := by norm_num; linarith
      calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := (pow_mul (10 : ℝ) 2 2500 :)
        _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) h0 2500
        _ ≤ Θ ^ c := pow_le_pow_right₀ h_le_5806 h_le_7796
        _ ≤ sc.T := h_loc_18456
    · rw [hS.eval_fderiv_eq_sum, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg adj_101.le, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 hce)
  refine ⟨h_loc_22471, fun P hP => ⟨fun Q _ hQ h_le_4437 => ?_, fun Q _ hQ h_le_4437 => h_cont_47 P hP Q hQ (h_le_4437.trans h_loc_8922)⟩⟩
  obtain ⟨J⟩ := h_cont_47 P hP Q hQ (h_le_4437.trans (theta_pow_le_scale_1.trans (by linarith)))
  obtain ⟨ζ, -, hζ⟩ := ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.exists_residue_cell_with_moment_bounds h_loc_22471 (h_le_4437.trans h_le_1600) J
  exact ⟨ζ, hζ⟩

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteLogSums_3.FiniteAverage_1
