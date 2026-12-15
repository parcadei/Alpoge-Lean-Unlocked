module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.ResidueMeasureOfGalois_M86618
public import P.UltrascaleProfileEstimate_M07908
public import P.FiniteBallEstimate_M71805

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteWeights_5

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

theorem affine_relation_root_enumeration {σ₀ : Type} {η : ℝ} {m r : ℕ} {g : σ₀ → ℤ → ℕ} (hη : 0 < η) (hr : 1 ≤ r)
    (hlo_138 : residue_family_bound η m g) (a : σ₀) (l : ℕ) :
    (root_enumeration_certificate_of_multiplicities r (g a) l).AffineRelationSystem m 0 ⌈Real.log 1.47 / η⌉ := by
  have hr' : (0 : ℝ≥0) < 10 * r := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [root_enumeration_certificate_of_multiplicities]
    split_ifs with h1 h2 h2
    · apply div_le_div_of_nonneg_right _ hr'.le
      exact_mod_cast (by omega)
    all_goals first | positivity | exact le_rfl | (exfalso; omega)
  · intro j k
    simp only [root_enumeration_certificate_of_multiplicities]
    split_ifs with h1
    · rw [div_le_one hr']
      have : (5 * r + (r - (l + j)) - (l + j + 1 - g a k) : ℕ) ≤ 10 * r := by omega
      exact_mod_cast this
    · positivity
  · intro j k hj
    have : ¬ j < g a k := by have := hlo_138.1 a k; omega
    simp [root_enumeration_certificate_of_multiplicities, this]
  · intro j k eva_108
    have hj : j < g a k := by
      by_contra hj
      exact eva_108 (by simp [root_enumeration_certificate_of_multiplicities, hj])
    obtain ⟨h1, h2⟩ := hlo_138.2 a k (by omega)
    constructor
    · by_contra hk
      have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      linarith
    · have h3 : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
        have := Real.log_le_log (Real.exp_pos _) h2
        rwa [Real.log_exp] at this
      have h4 : (k : ℝ) + 1 ≤ Real.log 1.47 / η := by rw [le_div_iff₀ hη]; exact h3
      have h5 : ((k + 1 : ℤ) : ℝ) ≤ ⌈Real.log 1.47 / η⌉ := by
        push_cast
        exact le_trans h4 (Int.le_ceil _)
      have abv_100 : k + 1 ≤ ⌈Real.log 1.47 / η⌉ := by exact_mod_cast h5
      omega

theorem exists_ultrascale_parameter_threshold (hH : galois_field_measure_condition) : ∀ ce : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ),
    FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → UltrascaleParameterBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → residue_family_bound η m g → 0 < η → η ≤ 1 / 10000 → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc →
    ∀ (Q₀ : ℕ) [NeZero Q₀], sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ → Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (∀ α : σ₀ × Fin (r + 1), w.InvariantPairApproximation sc Q₀ ((root_enumeration_certificate_of_multiplicities r (g α.1) α.2).concatenate_intervals h η)) := by
  intro ce
  obtain ⟨cF, hF⟩ := ScaledFiltrationCompatibility.FinitePartition_3.ultrascale_profile_estimate hH ce
  refine ⟨max cF 1, fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g h_loc_24702 h_loc_22189 h1r hrm hmn hlo_138 hlt_103 h_le_3447 _ Q₀ _ h_monic_37 h_le_8335
  have hcF : cF ≤ c := le_trans (le_max_left _ _) hc
  have hc1 : 1 ≤ c := le_trans (le_max_right _ _) hc
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_3732 : 1 ≤ h := le_trans (one_le_pow₀ pol_110) h_loc_24702.scale_pow_le_2
  have log_height_linear_family : 0 < h := by linarith
  have h_loc_7722 : 1 ≤ h * sc.T := by nlinarith
  have h_le_900 : η ≤ 1 / 50 := by linarith
  have theta_pow_le_scale_1 : Θ ≤ sc.T := le_trans (le_self_pow₀ (by linarith [h_loc_22189.ge]) (by omega)) h_loc_22189.pow_le
  have h_le_6070 : (h * sc.T) ^ cF ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_loc_7722 hcF
  have h_le_6454 : 1 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
    have h1 := (sc.exists_computable_growth_exponent P hP)
    have h2 : 1 ≤ sc.lo := le_trans (one_le_pow₀ h_loc_7722) h_loc_24702.lower_scale_ge
    linarith [h1.1, h1.2]
  set k₁ : ℤ := ⌈Real.log 1.47 / η⌉ with hk₁
  set transfer_invariant_valuation_predicate := ScaledFiltrationCompatibility.FinitePartition_3.interval_ball_data log_height_linear_family hlt_103 h_le_900 0 k₁ with hgr
  have hβ : transfer_invariant_valuation_predicate.β = h := by simp [transfer_invariant_valuation_predicate, ScaledFiltrationCompatibility.FinitePartition_3.interval_ball_data]
  have exh_100 : Real.log 1.47 ≤ 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.47)
    linarith
  have hx0 : 0 ≤ Real.log 1.47 / η := div_nonneg (Real.log_nonneg (by norm_num)) hlt_103.le
  have h_loc_1452 : 0 ≤ k₁ := Int.ceil_nonneg hx0
  have hK : (transfer_invariant_valuation_predicate.K : ℝ) = k₁ := by
    simp only [transfer_invariant_valuation_predicate, ScaledFiltrationCompatibility.FinitePartition_3.interval_ball_data, sub_zero]
    exact_mod_cast Int.toNat_of_nonneg h_loc_1452
  have h_loc_22179 : (k₁ : ℝ) < Real.log 1.47 / η + 1 := Int.ceil_lt_add_one _
  have h_mem_1242 : transfer_invariant_valuation_predicate.η = η := by simp [transfer_invariant_valuation_predicate, ScaledFiltrationCompatibility.FinitePartition_3.interval_ball_data]
  have h_loc_16275 : AdmissibleScale cF sc transfer_invariant_valuation_predicate sc.T := by
    refine ⟨?_, ?_, ?_, ?_, ?_, h_loc_24702.valuation_identity, ?_, h_loc_24702.scale_bounds_1⟩
    · rw [hK]
      have h1 : Real.log 1.47 / η ≤ 1 / 2 * η⁻¹ := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right exh_100 (inv_nonneg.2 hlt_103.le)
      have h2 := h_loc_22189.eta
      have h3 := h_loc_22189.ge
      nlinarith
    · rw [hK, h_mem_1242]
      have h1 : (k₁ : ℝ) * η ≤ 1 := by
        have : (k₁ : ℝ) * η < (Real.log 1.47 / η + 1) * η := mul_lt_mul_of_pos_right h_loc_22179 hlt_103
        rw [add_mul, div_mul_cancel₀ _ hlt_103.ne'] at this
        linarith
      have h2 : Real.exp ((k₁ : ℝ) * η) ≤ Real.exp 1 := Real.exp_le_exp.2 h1
      have h3 := Real.exp_one_lt_d9
      linarith
    · rw [hβ]; exact le_trans (pow_le_pow_right₀ pol_110 hcF) h_loc_24702.scale_pow_le_2
    · rw [hβ]; exact le_trans h_le_6070 h_loc_24702.lower_scale_ge
    · rw [hβ]; exact le_trans h_le_6070 h_loc_24702.bound_trans_eq
    · intro P hP
      obtain ⟨h1, h2⟩ := h_loc_24702.thin P hP
      refine ⟨h1, le_trans h2 ?_⟩
      have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ cF)⁻¹ :=
        inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ pol_110 hcF)
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hG : (transfer_invariant_valuation_predicate.β * sc.T) ^ cF ≤ sc.G := by rw [hβ]; exact le_trans h_le_6070 h_loc_24702.bound_eq_trans
  have hτ : transfer_invariant_valuation_predicate.β⁻¹ ≤ sc.τ := by rw [hβ]; exact h_loc_24702.prime_estimate_identity
  have hmn' : m ≤ sc.n := by exact_mod_cast hmn
  have h_loc_13687 : sc.Y ^ sc.n * (transfer_invariant_valuation_predicate.β * sc.T) ^ cF ≤ Q₀ := by
    rw [hβ]
    refine le_trans (mul_le_mul (pow_le_pow_right₀ h_le_6454 (by omega)) h_le_6070 (by positivity)
      (by positivity)) h_monic_37
  have h_loc_3903 : Real.log Q₀ ≤ sc.T := by
    refine le_trans h_le_8335 ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  refine ⟨fun α => Classical.choice ?_⟩
  obtain ⟨hIs, hle, h_mem_1067, -⟩ := ScaledFiltrationCompatibility.FinitePartition_3.finite_ball_estimate (root_enumeration_certificate_of_multiplicities r (g α.1) α.2)
    (affine_relation_root_enumeration hlt_103 h1r hlo_138 α.1 α.2) log_height_linear_family hlt_103 h_le_900
  have h_loc_13864 : nonnegative_function_family_bound sc.n ((root_enumeration_certificate_of_multiplicities r (g α.1) α.2).concatenate_intervals h η) :=
    ⟨hIs.1, hIs.2.1, hIs.2.2.1, fun j hj => hIs.2.2.2 j (le_trans hmn' hj)⟩
  exact hF w sc transfer_invariant_valuation_predicate h_loc_16275 hG h_loc_24702.eval_fderiv_eq_sum hτ _ Q₀ h_loc_13864 h_mem_1067 hle h_loc_13687 h_loc_3903

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteWeights_5
