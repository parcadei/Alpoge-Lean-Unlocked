module
public import P.ExistsNonnegUniformBound_M14122
public import P.IntegerScaleNonneg_M17136
public import P.PowLeRpowInvOfPowMulLe_M19210
public import P.ExistsLogScale_M46844
public import P.SqrtLogEstimate_M72006
public import P.ScaledLogLeLogPower_M27173

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.FiniteEntropy_1.ModularMeasureBounds_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.FiniteEntropy_1 ExtendedRiemannHypothesis_1.FiniteEntropy_1.SignedIntervalSums

def matrix_approximation_condition : Prop := ∃ c₀ : ℕ, ∀ c₄ : ℕ, c₀ ≤ c₄ → ∀ (A a₄ : ℝ) (ce cS differential_coefficient_eval : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ differential_coefficient_eval → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : FlatUltrafilterModel) (sc sc' : RationalUltrascale) (h : ℝ) (k₀ : ℤ), ResidueDerivationData differential_coefficient_eval B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc' →
      UltrascalePowerBounds ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → ultrascale_measure_condition w sc' (h * Real.exp (-(k₀ * η))) η cS →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ adjoin_complex_parameters cF : ℕ) (E ρ o ε D R : ℝ), 1 ≤ r → r ≤ n → 1 ≤ N → 1 ≤ M' → (e₀ : ℝ) ≤ x ^ 2 →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ → NumberFieldApproximationData η g → (∀ t k, g t k ≤ r) →
      (r + 1) * Real.log 5 + ((cF + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (q : ℝ) * sc.T ^ 10 ≤ 2 ^ adjoin_complex_parameters → (2 : ℝ) ^ adjoin_complex_parameters ≤ 2 * q * sc.T ^ 10 →
      0 ≤ E → E ≤ x ^ 6 → 0 ≤ ρ → ρ ≤ x ^ a₄ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
      ε ≤ x ^ (-(A + 1)) →
      weighted_count_estimate (h * Real.exp (-(k₀ * η))) η r (fun α : Fin N × Fin M' => g α.1) (level_sequence e₀ adjoin_complex_parameters) E + h ≤ D →
      x ^ (3 * a₄ + 10) ≤ R →
      ultrascale_encoding w sc' (h * Real.exp (-(k₀ * η))) η r (Λ := Fin N × Fin M') (fun α => g α.1) (level_sequence e₀ adjoin_complex_parameters) E ρ o ε →
      ∃ D₁ R₁ o₁ ε₁ : ℝ, D₁ ≤ D ∧ R₁ ≤ R ∧ 0 ≤ ε₁ ∧
        o₁ + (ε₁ + (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) / Real.sqrt sc'.T) *
              Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) +
            2 * (Fintype.card (Fin N × Fin n × Fin M') : ℝ) / sc'.T ≤
          x ^ (-A) * Real.sqrt (Fintype.card (Fin N × Fin n × Fin M') : ℝ) ∧
        Nonempty (RationalBoxApproximation w sc' (h * Real.exp (-(k₀ * η))) η
          (fun β : Fin N × Fin r × Fin M' => RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g β.1 k - β.2.1) (fun _ => q) D₁ R₁ o₁ ε₁)

set_option maxHeartbeats 800000 in
theorem exponential_growth_estimate : matrix_approximation_condition := by
  obtain ⟨cd, h_loc_14014⟩ := box_reindex_scale_bound
  obtain ⟨cr, hres⟩ := exists_ultrascale_exponent
  refine ⟨cd + cr + 10000, fun c₄ hc₄ A a₄ ce cS differential_coefficient_eval hce h_loc_16318 B => ⟨100 * (|B| + cd + cr + 100), ?_⟩⟩
  intro x hx η hlt_103 h_le_3447 n hn1 hnx w sc sc' h k₀ h_loc_4613 hk₀ h_arg_4797 hn' hT' hY' lie_bracket_eq_zero_of_ne h_loc_7180 h_arg_5225 hsup q _ rat_norm_inv_two_le_one hq3
    r N M' g e₀ adjoin_complex_parameters cF E ρ o ε D R hr1 hr hN hM' he₀ hNM h_loc_17340 hg exh_100 h_arg_3230 h_arg_9074 h_loc_1940 number_field_polynomial_4 h_lt_505 h_le_5827 h_le_1001 h_le_1058 hε0 congruent_one_pow
    hD hR st
  rw [← hT'] at exh_100 h_arg_3230 h_arg_9074 h_le_1058
  have h_mem_229 : x ^ differential_coefficient_eval ≤ sc'.T := by rw [hT']; exact h_loc_4613.hundred_le_thirtieth_power
  have h_le_1936 : (10 : ℝ) ^ 12 ≤ sc'.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) h_loc_7180.1
  have pol_110 : (1 : ℝ) ≤ sc'.T := le_trans (by norm_num) h_le_1936
  have adj_101 : (0 : ℝ) < sc'.T := lt_of_lt_of_le one_pos pol_110
  have h_le_1779 : 0 ≤ (k₀ : ℝ) * η := mul_nonneg (by exact_mod_cast hk₀) hlt_103.le
  have h_le_5400 : Real.exp (-(k₀ * η)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hle_101 : 1 ≤ h * Real.exp (-(k₀ * η)) := le_trans (one_le_pow₀ pol_110) h_arg_5225.scale_pow_le_2
  have h_le_5420 : h * Real.exp (-(k₀ * η)) ≤ h := by
    have h_le_1161 : 0 < h := by
      by_contra hc
      have hc' := not_lt.mp hc
      nlinarith [Real.exp_pos (-(k₀ * η))]
    calc h * Real.exp (-(k₀ * η)) ≤ h * 1 := mul_le_mul_of_nonneg_left h_le_5400 h_le_1161.le
      _ = h := mul_one h
  generalize hH : h * Real.exp (-(k₀ * η)) = H at st h_arg_5225 hsup hD h_le_5420 hle_101
  have hB0 := abs_nonneg B
  have h_loc_3023 : (0 : ℝ) ≤ cd := Nat.cast_nonneg _
  have h_loc_9209 : (0 : ℝ) ≤ cr := Nat.cast_nonneg _
  have hx0 : 10000 + 100 * |B| + 100 * ((cd : ℝ) + cr) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have exists_square_parameter_configuration : ∀ k : ℕ, 100 * x ^ k ≤ x ^ k * x := fun k => by
    have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ x by linarith) (pow_nonneg hxpos.le k)
    linarith
  have h_loc_19369 : 100 * |B| ≤ x := by linarith
  have h_loc_13326 : 100 * ((cd : ℝ) + cr) ≤ x := by linarith
  have h_loc_8028 : x ^ c₄ ≤ sc'.T := h_arg_5225.hundred_le_thirtieth_power
  have hHT : sc'.T ^ c₄ ≤ H := h_arg_5225.scale_pow_le_2
  have h_le_7457 := ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.scaled_log_le_log_power h_arg_5225 hxpos
  have h_loc_2041 : (1 : ℝ) ≤ c₄ := by exact_mod_cast (by omega : 1 ≤ c₄)
  have h_loc_12662 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have h_le_7194 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_le_1647 : sc'.T ≤ H * sc'.T := le_mul_of_one_le_left adj_101.le hle_101
  have h_le_5507 : 1 ≤ H * sc'.T := pol_110.trans h_le_1647
  have h_le_8633 : 0 ≤ Real.log (H * sc'.T) := Real.log_nonneg h_le_5507
  have h_loc_11024 : B * Real.log x ≤ |B| * x :=
    (mul_le_mul_of_nonneg_right (le_abs_self B) h_le_7194).trans (mul_le_mul_of_nonneg_left h_loc_12662 hB0)
  have h_le_2268 : Real.log (H * sc'.T) ≤ |B| * x := by
    have := mul_le_mul_of_nonneg_right h_loc_2041 h_le_8633
    linarith
  have h_le_1594 : 0 ≤ Real.log sc'.T := Real.log_nonneg pol_110
  have h_le_2366 : Real.log sc'.T ≤ |B| * x := (Real.log_le_log adj_101 h_le_1647).trans h_le_2268
  have h_le_7067 : 30 * (|B| * x) ≤ x ^ 2 := by
    have := mul_le_mul_of_nonneg_right (show 30 * |B| ≤ x by linarith) hxpos.le
    linarith
  have h_le_6690 : sc'.T ^ 14 ≤ H := le_trans (pow_le_pow_right₀ pol_110 (show 14 ≤ c₄ by omega)) hHT
  have h_ne_zero_467 : 10000 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1) ≤ differential_coefficient_eval := le_trans (Nat.mul_le_mul (by omega) (by omega)) h_loc_16318
  have hu : x ^ (10 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1)) ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    have := pow_le_rpow_inv_of_pow_mul_le hx1 adj_101 _ 1000 (by norm_num)
      (le_trans (pow_le_pow_right₀ hx1 (show 10 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1) * 1000 ≤ differential_coefficient_eval by omega)) h_mem_229)
    rwa [show ((1000 : ℕ) : ℝ)⁻¹ = 1 / 1000 by norm_num] at this
  have hw : x ^ (⌈A⌉₊ + ⌈a₄⌉₊ + 6) ≤ sc'.T ^ (1 / 243 : ℝ) := by
    have := pow_le_rpow_inv_of_pow_mul_le hx1 adj_101 _ 243 (by norm_num)
      (le_trans (pow_le_pow_right₀ hx1 (show (⌈A⌉₊ + ⌈a₄⌉₊ + 6) * 243 ≤ differential_coefficient_eval by omega)) h_mem_229)
    rwa [show ((243 : ℕ) : ℝ)⁻¹ = 1 / 243 by norm_num] at this
  have h_le_6105 : (1 : ℝ) ≤ x ^ ⌈a₄⌉₊ := one_le_pow₀ hx1
  have hua : x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊ * x ^ 9 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    rw [← pow_add, ← pow_add]
    exact le_trans (pow_le_pow_right₀ hx1 (show ⌈a₄⌉₊ + ⌈a₄⌉₊ + 9 ≤ 10 * (⌈A⌉₊ + ⌈a₄⌉₊ + cS + 1) by omega)) hu
  have h_loc_18133 : 1 ≤ x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊ := one_le_mul_of_one_le_of_one_le h_le_6105 h_le_6105
  have billion_le_parameter : x ^ 9 ≤ x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊ * x ^ 9 := le_mul_of_one_le_left (by positivity) h_loc_18133
  have hu0 : 0 ≤ sc'.T ^ (1 / 1000 : ℝ) := by positivity
  have h_loc_1774 : 3 * sc'.T ^ (1 / 1000 : ℝ) ≤ sc'.T := three_mul_small_power_le adj_101 (by
    linarith [exists_square_parameter_configuration 1, exists_square_parameter_configuration 2, pow_le_pow_right₀ hx1 (show 2 ≤ 9 by norm_num)])
  have h_loc_2572 : (1 : ℝ) ≤ ((N * M' : ℕ) : ℝ) := by exact_mod_cast (by simpa using Nat.mul_le_mul hN hM' : 1 ≤ N * M')
  have h_loc_2332 : x ^ a₄ ≤ x ^ ⌈a₄⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil a₄)
  have hX1 : (1 : ℝ) ≤ x ^ a₄ := h_loc_2572.trans hNM
  have h_loc_2675 : (n : ℝ) ≤ x :=
    hnx.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (0.95 : ℝ) ≤ 1)).trans (Real.rpow_one x).le)
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast hr
  have h_le_6257 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have h_loc_6540 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h_loc_986 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) = ((N * M' : ℕ) : ℝ) * ((r : ℝ) + 1) := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_loc_4632 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) = ((N * M' : ℕ) : ℝ) * r := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_loc_15075 : (Fintype.card (Fin N × Fin n × Fin M') : ℝ) = ((N * M' : ℕ) : ℝ) * n := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hcF : (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) ≤ ((N * M' : ℕ) : ℝ) * n := by
    have h1 : ((n - r : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n r
    have h2 : (Fintype.card (Fin N × Fin (n - r) × Fin M') : ℝ) = ((N * M' : ℕ) : ℝ) * ((n - r : ℕ) : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h_loc_23703 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) ≤ x ^ a₄ * (2 * x) := by
    rw [h_loc_986]
    exact mul_le_mul hNM (by linarith) (by positivity) (by positivity)
  have h_loc_19612 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) ≤ x ^ ⌈a₄⌉₊ * (2 * x) :=
    h_loc_23703.trans (mul_le_mul_of_nonneg_right h_loc_2332 (by positivity))
  have h_loc_25086 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) ≤ Fintype.card ((Fin N × Fin M') × Fin (r + 1)) := by
    rw [h_loc_986, h_loc_4632]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h_loc_5213 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) ≤ x ^ a₄ * x := by
    rw [h_loc_4632]
    exact mul_le_mul hNM (hrn.trans h_loc_2675) (by positivity) (by positivity)
  have h_loc_11049 : (1 : ℝ) ≤ Fintype.card (Fin N × Fin r × Fin M') := by
    rw [h_loc_4632]
    exact one_le_mul_of_one_le_of_one_le h_loc_2572 h_le_6257
  have h_le_1160 : (1 : ℝ) ≤ Fintype.card (Fin N × Fin n × Fin M') := by
    rw [h_loc_15075]
    exact one_le_mul_of_one_le_of_one_le h_loc_2572 h_loc_6540
  have h_mem_578 : (Fintype.card (Fin N × Fin n × Fin M') : ℝ) ≤ x ^ ⌈a₄⌉₊ * x := by
    rw [h_loc_15075]
    exact mul_le_mul (hNM.trans h_loc_2332) h_loc_2675 (by positivity) (by positivity)
  have hsq : ∀ y : ℝ, 1 ≤ y → Real.sqrt y ≤ y := fun y hy =>
    (Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ y); linarith)).trans
      (Real.sqrt_sq (by linarith)).le
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have exc_100 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_loc_11107 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have h_mem_945 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have h_le_5554 : Real.log 5 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have h_loc_1053 : Real.log q + 10 * Real.log sc'.T ≤ (adjoin_complex_parameters : ℝ) * Real.log 2 := by
    have := Real.log_le_log (by positivity) h_arg_3230
    rw [Real.log_mul tan_101.ne' (by positivity), Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have h_loc_6809 : (adjoin_complex_parameters : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log q + 10 * Real.log sc'.T := by
    have := Real.log_le_log (by positivity) h_arg_9074
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) tan_101.ne', Real.log_pow,
      Real.log_pow] at this
    push_cast at this
    linarith
  push_cast at exh_100
  have h_loc_22852 : 0 ≤ (cF : ℝ) * Real.log sc'.T := mul_nonneg (Nat.cast_nonneg _) h_le_1594
  have h_loc_21431 : (0 : ℝ) ≤ e₀ := Nat.cast_nonneg _
  have h_loc_17486 : (e₀ : ℝ) * Real.log 2 ≤ x ^ 2 := by
    have := mul_le_mul_of_nonneg_left h_loc_11107.le h_loc_21431
    linarith
  have h_loc_21266 : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ (e₀ : ℝ) * Real.log 2 := by linarith
  have h_loc_3557 : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ x ^ 2 := h_loc_21266.trans h_loc_17486
  have h_loc_5723 : (cS : ℝ) * Real.log sc'.T ≤ x ^ 2 := by
    have : 0 ≤ (r : ℝ) * Real.log 5 := mul_nonneg (Nat.cast_nonneg _) h_mem_945
    linarith
  have hlm : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (indexed_exponent r (level_sequence e₀ adjoin_complex_parameters) α) =
      ((level_sequence e₀ adjoin_complex_parameters α.2 : ℕ) : ℝ) * Real.log 2 := by
    intro α
    unfold indexed_exponent
    push_cast
    exact Real.log_pow _ _
  have h_le_3124 := exists_square_parameter_configuration 2
  have hx12 := exists_square_parameter_configuration 1
  have h_le_5300 := exists_square_parameter_configuration 3
  have h_loc_22441 : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (indexed_exponent r (level_sequence e₀ adjoin_complex_parameters) α) ≤ 2 * x ^ 3 := by
    intro α
    rw [hlm]
    unfold level_sequence
    split_ifs
    · linarith [pow_nonneg hxpos.le 2]
    · linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have h_loc_21033 : ∀ α : (Fin N × Fin M') × Fin (r + 1),
      (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ Real.log (indexed_exponent r (level_sequence e₀ adjoin_complex_parameters) α) := by
    intro α
    rw [hlm]
    unfold level_sequence
    split_ifs
    · exact h_loc_21266
    · linarith
  have hqz : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (indexed_exponent r (level_sequence e₀ adjoin_complex_parameters) α) ≤ x ^ 4 :=
    fun α => (h_loc_22441 α).trans (by linarith [pow_nonneg hxpos.le 3])
  have coordinate_height_bound_one : (1 : ℝ) ≤ x ^ 4 := one_le_pow₀ hx1
  have h_le_375 : max (Real.log sc'.Y) 0 ≤ |B| * x := max_le (h_arg_5225.log_scale_le_3.trans h_loc_11024) (by positivity)
  have hle_130 : ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 ≤ x ^ 3 := by
    have h1 : ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 ≤ (3 * x) * (|B| * x) :=
      mul_le_mul (by linarith) h_le_375 (le_max_right _ _) (by positivity)
    have h2 : 3 * |B| * x ^ 2 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hlo : ((sc'.n : ℝ) + 2) * Real.log sc'.Y + cS * Real.log sc'.T ≤
      ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 + cS * Real.log sc'.T := by
    rw [hn']
    have h1 : ((n : ℝ) + 2) * Real.log sc'.Y ≤ ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have h2 : 0 ≤ (r : ℝ) * Real.log 5 := mul_nonneg (Nat.cast_nonneg _) h_mem_945
    linarith
  have h_le_3308 : 100 * x ^ 3 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    linarith [exists_square_parameter_configuration 4, exists_square_parameter_configuration 5, exists_square_parameter_configuration 6, exists_square_parameter_configuration 7, exists_square_parameter_configuration 8, pow_nonneg hxpos.le 3, pow_nonneg hxpos.le 4, pow_nonneg hxpos.le 5, pow_nonneg hxpos.le 6,
      pow_nonneg hxpos.le 7, pow_nonneg hxpos.le 8]
  have h_le_4861 : x ^ 2 ≤ sc'.T := by linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hUT : sc'.T ^ (1 / 1000 : ℝ) / 2 + 30 * Real.log sc'.T ≤ sc'.T / 4 := by
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hsupp := hsup r (by omega) (((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 +
    cS * Real.log sc'.T) (sc'.T ^ (1 / 1000 : ℝ) / 2 + 30 * Real.log sc'.T) hlo hUT
  have h_loc_17865 : ∀ c : ℕ, c ≤ ce → sc'.e ≤ (sc'.T ^ c)⁻¹ := fun c hc => by
    rw [lie_bracket_eq_zero_of_ne, ← hT']
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 hc)
  have hed : sc'.e ≤ (sc'.T ^ cd)⁻¹ := h_loc_17865 cd (by omega)
  have torsion_points_modular_matrix_property : sc'.e ≤ (sc'.T ^ cr)⁻¹ := h_loc_17865 cr (by omega)
  have h_loc_2816 : ∀ α : (Fin N × Fin M') × Fin (r + 1), (indexed_root_certificate r (fun α : Fin N × Fin M' => g α.1) α).AffineRelationSystem r 0 (integer_scale η) :=
    indexed_root_affine_relation hlt_103 (fun ℓ k hk => h_loc_17340 ℓ.1 k hk) (fun ℓ k => hg ℓ.1 k)
  have h_loc_20974 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * x ^ 4 ≤ 2 * x ^ ⌈a₄⌉₊ * x ^ 5 := by
    have := mul_le_mul_of_nonneg_right h_loc_19612 (by positivity : (0 : ℝ) ≤ x ^ 4)
    linarith
  have h_le_2279 : 2 * x ^ 5 ≤ x ^ 9 := by
    linarith [exists_square_parameter_configuration 5, exists_square_parameter_configuration 6, exists_square_parameter_configuration 7, exists_square_parameter_configuration 8, pow_nonneg hxpos.le 5, pow_nonneg hxpos.le 6, pow_nonneg hxpos.le 7, pow_nonneg hxpos.le 8]
  have h_le_6650 : x ^ ⌈a₄⌉₊ * x ^ 9 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ hua
    have := mul_le_mul_of_nonneg_right h_le_6105 (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊ * x ^ 9)
    linarith
  have hcz : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * x ^ 4 ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    refine h_loc_20974.trans (le_trans ?_ h_le_6650)
    have := mul_le_mul_of_nonneg_left h_le_2279 (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊)
    linarith
  have h_loc_15142 : sc'.T ^ (1 / 1000 : ℝ) ≤ sc'.T := by linarith
  have h_loc_13189 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * x ^ 4 ≤ sc'.T := hcz.trans h_loc_15142
  have h_loc_12309 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) * x ^ 4 ≤ sc'.T ^ (1 / 1000 : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right h_loc_25086 (by positivity)) hcz
  have h_loc_21771 : (Fintype.card (Fin N × Fin r × Fin M') : ℝ) * x ^ 4 ≤ sc'.T := h_loc_12309.trans h_loc_15142
  have h_loc_2028 : SeparatedScaleBounds ((H * sc'.T) ^ 2) sc'.T (1 / sc'.T) :=
    separated_scale_bounds_sq h_le_1936 (le_trans (pow_le_pow_right₀ pol_110 (show 3 ≤ c₄ by omega)) hHT)
      (le_trans (pow_le_pow_right₀ h_le_5507 (show 280 ≤ c₄ by omega)) h_arg_5225.bound_trans_eq)
  have h_loc_8589 : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    have hs1 : (1 : ℝ) ≤ Fintype.card ((Fin N × Fin M') × Fin (r + 1)) := h_loc_11049.trans h_loc_25086
    have h1 : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) ≤
        x ^ ⌈a₄⌉₊ * (x ^ ⌈a₄⌉₊ * (2 * x)) :=
      mul_le_mul (h_le_5827.trans h_loc_2332) ((hsq _ hs1).trans h_loc_19612) (Real.sqrt_nonneg _) (by positivity)
    refine h1.trans (le_trans ?_ hua)
    have h2 : 2 * x ≤ x ^ 9 := by
      have := pow_le_pow_right₀ hx1 (by norm_num : 2 ≤ 9)
      linarith [exists_square_parameter_configuration 1]
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊ * x ^ ⌈a₄⌉₊)
    linarith
  have h_loc_13445 : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) ≤ sc'.T / 2 := by linarith
  have h_loc_15205 : ρ * Real.sqrt (Fintype.card ((Fin N × Fin M') × Fin (r + 1))) + 1 / sc'.T ≤ sc'.T / 2 := by
    have : 1 / sc'.T ≤ 1 := (div_le_one adj_101).mpr pol_110
    linarith
  have h_ne_zero_173 : (0 : ℝ) ≤ H := by linarith
  have h_le_610 : ∀ s : ℕ, ((level_sequence e₀ adjoin_complex_parameters s : ℕ) : ℝ) * Real.log 2 ≤ 2 * x ^ 3 := by
    intro s
    unfold level_sequence
    split_ifs
    · linarith [pow_nonneg hxpos.le 2]
    · linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have h_loc_14190 : weighted_count_estimate H η r (fun α : Fin N × Fin M' => g α.1) (level_sequence e₀ adjoin_complex_parameters) E ≤ H * sc'.T := by
    refine (weighted_count_estimate_le (Λ := Fin N × Fin M') h_ne_zero_173 hlt_103 h_le_3447 (fun α : Fin N × Fin M' => g α.1) (fun ℓ k => hg ℓ.1 k) (level_sequence e₀ adjoin_complex_parameters) E (2 * x ^ 3) h_le_610).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ h_ne_zero_173
    have h_loc_9130 := mul_le_mul_of_nonneg_right (hrn.trans h_loc_2675) (pow_nonneg hxpos.le 3)
    have abv_100 : 3 * (r : ℝ) * (2 * x ^ 3) + E ≤ 7 * x ^ 6 := by
      linarith [exists_square_parameter_configuration 4, exists_square_parameter_configuration 5, pow_nonneg hxpos.le 4, pow_nonneg hxpos.le 5]
    have hc1 : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) * (3 * (r : ℝ) * (2 * x ^ 3) + E) ≤
        (x ^ ⌈a₄⌉₊ * (2 * x)) * (7 * x ^ 6) :=
      mul_le_mul h_loc_19612 abv_100 (by positivity) (by positivity)
    have h7 : 14 * x ^ 7 ≤ x ^ 9 := by
      linarith [exists_square_parameter_configuration 7, exists_square_parameter_configuration 8, pow_nonneg hxpos.le 7, pow_nonneg hxpos.le 8]
    have nor_101 := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ x ^ ⌈a₄⌉₊)
    linarith
  have h_le_6405 : 2 * 10 ^ 10 ≤ H * sc'.T := le_trans (by norm_num) (h_le_1936.trans h_le_1647)
  have h_le_958 : 2 * (H * sc'.T) ≤ (H * sc'.T) ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left h_le_6405 (by linarith : (0 : ℝ) ≤ H * sc'.T)
    linarith
  have h_le_2598 : weighted_count_estimate H η r (fun α : Fin N × Fin M' => g α.1) (level_sequence e₀ adjoin_complex_parameters) E ≤ (H * sc'.T) ^ 2 / 10 ^ 10 := by
    linarith
  have h_le_4274 : Real.log ((H * sc'.T) ^ 2) ≤ x ^ 2 := by
    rw [Real.log_pow]
    push_cast
    linarith
  have h_le_6900 : sc'.T ^ 7 ≤ H := le_trans (pow_le_pow_right₀ pol_110 (show 7 ≤ 14 by norm_num)) h_le_6690
  have h_le_3161 : sc'.T ^ 6 * Real.log ((H * sc'.T) ^ 2) ≤ sc'.T ^ 7 := by
    have := mul_le_mul_of_nonneg_left (h_le_4274.trans h_le_4861) (by positivity : (0 : ℝ) ≤ sc'.T ^ 6)
    linarith
  have h_le_6867 : sc'.T ^ 7 ≤ H * sc'.T := h_le_6900.trans (le_mul_of_one_le_right h_ne_zero_173 pol_110)
  have h_loc_9630 : weighted_count_estimate H η r (fun α : Fin N × Fin M' => g α.1) (level_sequence e₀ adjoin_complex_parameters) E +
      sc'.T ^ 6 * Real.log ((H * sc'.T) ^ 2) ≤ (H * sc'.T) ^ 2 / 10 ^ 10 := by
    linarith
  have h_mem_2319 : ∀ α : (Fin N × Fin M') × Fin (r + 1), Real.log (indexed_exponent r (level_sequence e₀ adjoin_complex_parameters) α) + 30 * Real.log sc'.T ≤
      sc'.T ^ (1 / 1000 : ℝ) / 2 := fun α => by
    have := h_loc_22441 α
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hloc : ∀ c : ℕ, (c : ℝ) ≤ cd + cr → ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 +
      cS * Real.log sc'.T + (c + 30) * Real.log sc'.T ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun c hc => by
    have h1 : ((c : ℝ) + 30) * Real.log sc'.T ≤ x * (|B| * x) :=
      mul_le_mul (by linarith) h_le_2366 h_le_1594 (by linarith)
    have h2 : |B| * x * x ≤ x * x * x := by
      have := mul_le_mul_of_nonneg_right (by linarith : |B| ≤ x) (by positivity : (0 : ℝ) ≤ x * x)
      linarith
    have h3 : (r : ℝ) * Real.log 5 ≤ x * 4 := mul_le_mul (hrn.trans h_loc_2675) h_le_5554 h_mem_945 (by linarith)
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have h_loc_8843 := hloc cd (by linarith)
  have h_loc_13648 := hloc cr (by linarith)
  have h_loc_6987 : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤
      ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 + (r : ℝ) * Real.log 5 + cS * Real.log sc'.T := by
    have : 0 ≤ ((n : ℝ) + 2) * max (Real.log sc'.Y) 0 := mul_nonneg (by positivity) (le_max_right _ _)
    linarith
  have hlo_105 : sc'.T ^ (1 / 1000 : ℝ) / 2 + 30 * Real.log sc'.T ≤ sc'.T ^ (1 / 1000 : ℝ) := by
    linarith [pow_nonneg hxpos.le 2, pow_nonneg hxpos.le 3]
  have hpos : 0 < Fintype.card (Fin N × Fin r × Fin M') := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos hN (Nat.mul_pos hr1 hM')
  obtain ⟨s1, -, -⟩ := h_loc_14014 (w := w) (sc := sc') (h := H) (η := η) (m := r) (k₀ := 0) (k₁ := integer_scale η)
    (z := x ^ 4) (S := (H * sc'.T) ^ 2) (S₁ := sc'.T) (hle_112 := 1 / sc'.T) (sum_product_fin_succ_equiv N r M') h_loc_7180 hed hsupp h_loc_2816
    h_loc_21033 hqz coordinate_height_bound_one hcz h_loc_2028 h_loc_13445 h_loc_13189 h_le_2598 h_mem_2319 h_loc_8843 h_loc_6987 hlo_105 hpos st
  have h_loc_18007 : (r : ℝ) * Real.log 5 + cS * Real.log sc'.T ≤ Real.log q := h_loc_3557.trans rat_norm_inv_two_le_one
  have h_loc_15440 : ∀ a : Fin N × Fin r × Fin M', (q : ℝ) * sc'.T ^ 4 ≤
      (indexed_exponent r (level_sequence e₀ adjoin_complex_parameters) (sum_product_fin_succ_equiv N r M' (Sum.inl a)) : ℝ) := by
    intro a
    rw [left_index_weight_eq]
    push_cast
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) (Nat.cast_nonneg _)) h_arg_3230
  have h_lt_1150 : 1 ≤ Fintype.card (Fin N × Fin r × Fin M') := hpos
  obtain ⟨s2, -, -⟩ := hres (w := w) (sc := sc') (h := H) (η := η) (m := r) (k₀ := 0) (k₁ := integer_scale η)
    (z := x ^ 4) (S := (H * sc'.T) ^ 2) (S₁ := sc'.T) (hle_112 := 1 / sc'.T) (fun _ => q) h_loc_7180 torsion_points_modular_matrix_property hsupp
    (fun a => h_loc_2816 _) (fun a => h_loc_21033 _) (fun a => hqz _) coordinate_height_bound_one h_loc_12309 h_loc_2028 h_loc_15205 h_loc_21771 h_loc_9630 (fun a => h_mem_2319 _) h_loc_13648 h_loc_6987
    hlo_105 h_loc_15440 (fun _ => h_loc_18007) h_lt_1150 s1
  have h_loc_19951 : (fun a : Fin N × Fin r × Fin M' =>
      indexed_root_certificate r (fun α : Fin N × Fin M' => g α.1) (sum_product_fin_succ_equiv N r M' (Sum.inl a))) =
      fun β : Fin N × Fin r × Fin M' => RootEnumerationCertificate.exists_refined_invariant_approximation fun k => g β.1 k - β.2.1 :=
    funext fun a => indexed_shift_approximation g a
  rw [h_loc_19951] at s2
  have h_le_7030 : 0 ≤ o₁ sc' := by unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound; positivity
  refine ⟨_, _, _, _, ?_, ?_, add_nonneg (add_nonneg (mul_nonneg hε0 (Real.sqrt_nonneg _)) h_le_7030) h_le_7030, ?_, ⟨s2⟩⟩
  ·
    have h3 : 3 * sc'.T ^ 7 ≤ sc'.T ^ 14 := by
      have := pow_le_pow_right₀ pol_110 (by norm_num : 8 ≤ 14)
      have h_loc_3245 := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ sc'.T by linarith) (pow_nonneg adj_101.le 7)
      linarith
    linarith
  ·
    exact polynomial_scale_comparison (by linarith) h_loc_19369 pol_110 hX1 h_le_5827 (h_loc_11049.trans h_loc_25086) h_loc_23703 h_loc_11049 h_loc_5213 h_le_1594 h_le_2366 hR
  ·
    have hcc : (Fintype.card ((Fin N × Fin M') × Fin (r + 1)) : ℝ) ≤ 4 * Fintype.card (Fin N × Fin r × Fin M') := by
      rw [h_loc_986, h_loc_4632]
      have := mul_le_mul_of_nonneg_left (show (r : ℝ) + 1 ≤ 4 * r by linarith)
        (by positivity : (0 : ℝ) ≤ ((N * M' : ℕ) : ℝ))
      linarith
    exact scale_error_absorption ⌈A⌉₊ ⌈a₄⌉₊ (by linarith) pol_110 hw hε0 congruent_one_pow (Nat.le_ceil A) h_le_1058 (by unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound; rfl) h_le_1160 h_mem_578
      (hcF.trans h_loc_15075.symm.le) (by linarith) hcc

end ExtendedRiemannHypothesis_1.FiniteEntropy_1.ModularMeasureBounds_1
