module
public import P.RelativeDifferentialPointData_M26888

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field.Quantitative_1.subspace_bound_condition.GaloisAction_12
open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

omit [IsGalois ℚ L] in
theorem house_nat_cast_2 (m : ℕ) : NumberField.house (((m : 𝓞 L) : L)) = m := by
  have h := NumberField.house_intCast (K := L) (m : ℤ)
  simpa using h

set_option maxHeartbeats 800000 in
theorem relative_differential_point_bound {w : FlatUltrafilterModel L} {c₂ cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : UltrascaleBallData w c₂ cF sc g measure_eq_2 σ p κ) (hc : 1 ≤ c₂) {N : ℕ}
    (hN : K.RelativeDifferentialPointData N) (hY : 1 ≤ sc.Y) :
    ∃ N₁ ρ : ℕ, K.Γ ^ 2 ∣ N ∧ K.Γ ^ 2 ∣ N₁ ∧ K.Γ ^ 2 ∣ ρ ∧ 1 < K.Γ ∧ 0 < N / K.Γ ^ 2 ∧ 0 < N₁ / K.Γ ^ 2 ∧
      N₁ ≤ N ∧ K.finite_scale_condition N₁ ∧ K.finite_scale_condition ρ ∧ K.finite_scale_condition (N / K.Γ ^ 2) ∧
      N / K.Γ ^ 2 * K.Γ ≤ 2 * N₁ ∧ ρ * K.Γ ≤ 2 * N₁ ∧
      (Fintype.card w.D : ℝ) * N₁ / N ≤ sc.τ / 4 ∧
      (Fintype.card w.D : ℝ) * (w.extension_set_of_finset * ((w.extension_set_of_finset * (place_index p : ℕ)) * (w.extension_set_of_finset * Fintype.card w.D * ρ))) / N₁ ≤ sc.τ / 4 ∧
      Real.log (1 + NumberField.house (((K.Γ ^ 2 : ℕ) : 𝓞 L) : L)) ≤ sc.T ^ 2 ∧
      Real.log (1 + w.extension_set_of_finset * (place_index p : ℕ)) ≤ sc.T ^ 2 := by
  classical
  obtain ⟨⟨⟨-, h_mem_1684⟩, -, -, h_loc_22088, h_le_6179, -, -, -, -⟩, -⟩ := K.log_terms_le_fractional_powers
  have hT := K.T_eq
  have h_loc_3358 := K.hundred_le_parameter
  have h_diff_28 : K.rational_scale_1.Y = sc.Y := K.scale_parameters_eq.2.2.1
  have hn : K.rational_scale_1.n = sc.n := K.scale_parameters_eq.2.1
  have adj_101 : K.rational_scale_1.T = sc.T := K.scale_parameters_eq.2.2.2.1
  obtain ⟨lie_103, hdvd, h_mem_1609, h_arg_6676⟩ := hN
  rw [h_diff_28, hn, adj_101] at h_mem_1609
  have h_loc_22210 := sc.hundred_le_thirtieth_power
  have pol_110 : 1 ≤ sc.T := by linarith
  have h_mem_2083 : sc.T ≤ g.β := (le_self_pow₀ pol_110 (by omega)).trans h_loc_22088
  have h_le_5166 : measure_eq_2 ^ 30 ≤ g.β := by rw [← hT]; exact h_mem_2083
  have h_le_3143 : measure_eq_2 ≤ sc.T := by rw [hT]; exact le_self_pow₀ (by linarith) (by norm_num)
  have h_lt_1188 : 0 < g.β := g.beta_condition
  have h_le_1196 : 100 ≤ g.β := by linarith
  have hS : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.sum_fiber_eq_sum_sigma
    rw [h, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P0, hP0⟩ := hS
  have h_le_6472 : sc.lo ≤ sc.Y := (sc.exists_computable_growth_exponent P0 hP0).1.trans (sc.exists_computable_growth_exponent P0 hP0).2
  have h_le_7539 : 10000 ≤ g.β * measure_eq_2 := by
    have h1 : (100 : ℝ) * 100 ≤ g.β * measure_eq_2 := mul_le_mul h_le_1196 h_loc_3358 (by norm_num) (by linarith)
    linarith
  have h_le_2229 : g.β * measure_eq_2 ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h_le_3143 h_lt_1188.le
  have h_le_3949 : 1 ≤ g.β * sc.T := by linarith
  have h_le_4983 : g.β * measure_eq_2 ≤ sc.Y :=
    h_le_2229.trans ((le_self_pow₀ h_le_3949 (by omega)).trans (h_le_6179.trans h_le_6472))
  have h_le_6454 : 1 ≤ sc.Y := hY
  have h_loc_3706 : Real.log sc.Y ≤ sc.T := by
    have h0 : 0 ≤ Real.log sc.Y := Real.log_nonneg h_le_6454
    have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_parameter
    exact (le_mul_of_one_le_left h0 hn1).trans sc.log_bound_eq
  have h_le_2928 : Real.log (g.β * measure_eq_2) ≤ sc.T :=
    (Real.log_le_log (by linarith) h_le_4983).trans h_loc_3706
  have lift_compatibility_1 : (g.β * measure_eq_2) ^ 3 ≤ (K.Γ : ℝ) := K.scaled_beta_cube_le_gamma
  have integral_extension_eq : (K.Γ : ℝ) ≤ (g.β * measure_eq_2) ^ 4 := K.gamma_le_fourth_pow
  have h_le_4239 : g.β ^ 3 * measure_eq_2 ^ 3 ≤ (K.Γ : ℝ) := by rw [← mul_pow]; exact lift_compatibility_1
  have h_le_5604 : 10000 ≤ (K.Γ : ℝ) :=
    h_le_7539.trans ((le_self_pow₀ (by linarith) (by norm_num)).trans lift_compatibility_1)
  have h_lt_1250 : 0 < (K.Γ : ℝ) := by linarith
  have h_lt_1355 : 0 < K.Γ := by exact_mod_cast h_lt_1250
  have h_lt_195 := sc.tau_pos
  have h_loc_15369 : 1 ≤ sc.τ * g.β := by
    have h1 := mul_le_mul_of_nonneg_right h_mem_1684 h_lt_1188.le
    rwa [inv_mul_cancel₀ h_lt_1188.ne'] at h1
  have h_loc_15519 : g.β ^ 2 * measure_eq_2 ^ 3 ≤ sc.τ * (K.Γ : ℝ) := by
    calc g.β ^ 2 * measure_eq_2 ^ 3 ≤ (sc.τ * g.β) * (g.β ^ 2 * measure_eq_2 ^ 3) :=
          le_mul_of_one_le_left (by positivity) h_loc_15369
      _ = sc.τ * (g.β ^ 3 * measure_eq_2 ^ 3) := by ring
      _ ≤ sc.τ * (K.Γ : ℝ) := mul_le_mul_of_nonneg_left h_le_4239 h_lt_195.le
  have h_le_8472 : 4 ≤ measure_eq_2 ^ 27 := by
    calc (4 : ℝ) ≤ measure_eq_2 := by linarith
      _ ≤ measure_eq_2 ^ 27 := le_self_pow₀ (by linarith) (by norm_num)
  have h_le_7790 : 4 * measure_eq_2 ^ 3 ≤ g.β := by
    calc 4 * measure_eq_2 ^ 3 ≤ measure_eq_2 ^ 27 * measure_eq_2 ^ 3 := by gcongr
      _ = measure_eq_2 ^ 30 := by ring
      _ ≤ g.β := h_le_5166
  have h_lt_1081 : g.β ≤ g.β ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have h_loc_15676 : 4 * measure_eq_2 ^ 6 ≤ sc.τ * (K.Γ : ℝ) := by
    calc 4 * measure_eq_2 ^ 6 = (4 * measure_eq_2 ^ 3) * measure_eq_2 ^ 3 := by ring
      _ ≤ g.β * measure_eq_2 ^ 3 := by gcongr
      _ ≤ g.β ^ 2 * measure_eq_2 ^ 3 := by gcongr
      _ ≤ sc.τ * (K.Γ : ℝ) := h_loc_15519
  have h_le_7788 : 100 ≤ w.extension_set_of_finset := w.radial_contraction.hundred
  have h_loc_24026 : (Fintype.card w.D : ℝ) ≤ w.extension_set_of_finset := w.radial_contraction.finite_conjugates_of_integral_tuple
  have h_loc_21733 : w.extension_set_of_finset < (place_index p : ℝ) := K.lt_place_index
  have exists_normalized_moment_derivative : 1 ≤ Fintype.card w.D := w.basis_card_pos
  have hP1 : (1 : ℝ) ≤ (place_index p : ℝ) := by linarith
  have h_le_7061 : (place_index p : ℝ) ≤ measure_eq_2 := (le_self_pow₀ hP1 (by omega)).trans K.sum_compl_coordinates_pow_nonneg
  have h_loc_6340 : w.extension_set_of_finset ≤ measure_eq_2 := by linarith
  have h_loc_24193 : (Fintype.card w.D : ℝ) ≤ measure_eq_2 := by linarith
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  generalize h_loc_4851 : sc.Y ^ sc.n * (g.β * sc.T) ^ (cF : ℝ) = A at h_mem_1609
  have hA1 : 1 ≤ A := by
    rw [← h_loc_4851]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_le_6454) (Real.one_le_rpow h_le_3949 (Nat.cast_nonneg _))
  have h_loc_3288 : (K.Γ : ℝ) ^ 4 ≤ N := (le_mul_of_one_le_left (by positivity) hA1).trans h_mem_1609
  have continuous_matrix_eq : (1 : ℝ) ≤ (K.Γ : ℝ) := by linarith
  have h_loc_807 : (K.Γ : ℝ) ^ 2 ≤ (K.Γ : ℝ) ^ 4 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
  have h_lt_422 : (K.Γ : ℝ) ^ 3 ≤ (K.Γ : ℝ) ^ 4 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
  have h_loc_2835 : (2 : ℝ) ≤ (K.Γ : ℝ) ^ 2 := by
    have h1 : (K.Γ : ℝ) ≤ (K.Γ : ℝ) ^ 2 := le_self_pow₀ continuous_matrix_eq (by norm_num)
    linarith
  have h_le_1119 : (0 : ℝ) < N := by positivity
  obtain ⟨eva_104, hq3⟩ : ∃ q : ℕ, q = N / K.Γ ^ 3 := ⟨_, rfl⟩
  obtain ⟨definable_exists_finite_coefficient_data, hq4⟩ : ∃ q : ℕ, q = N / K.Γ ^ 4 := ⟨_, rfl⟩
  have spe_100 : (K.Γ : ℝ) ^ 3 * eva_104 + ((N % K.Γ ^ 3 : ℕ) : ℝ) = N := by
    rw [hq3]; exact_mod_cast Nat.div_add_mod N (K.Γ ^ 3)
  have ad_cube_apply_eq_ad_apply : ((N % K.Γ ^ 3 : ℕ) : ℝ) < (K.Γ : ℝ) ^ 3 := by
    exact_mod_cast Nat.mod_lt N (pow_pos h_lt_1355 3)
  have finite_prime_condition_of_max_valuation_diff : (K.Γ : ℝ) ^ 4 * definable_exists_finite_coefficient_data + ((N % K.Γ ^ 4 : ℕ) : ℝ) = N := by
    rw [hq4]; exact_mod_cast Nat.div_add_mod N (K.Γ ^ 4)
  have number_field_polynomial_data_2 : ((N % K.Γ ^ 4 : ℕ) : ℝ) < (K.Γ : ℝ) ^ 4 := by
    exact_mod_cast Nat.mod_lt N (pow_pos h_lt_1355 4)
  have add_le_mul_add_div : (0 : ℝ) ≤ ((N % K.Γ ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have mul_pow_add_sq_le : (0 : ℝ) ≤ ((N % K.Γ ^ 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_loc_21345 : (1 : ℝ) ≤ definable_exists_finite_coefficient_data := by
    have h1 : (0 : ℝ) < definable_exists_finite_coefficient_data := by
      by_contra h
      have h0 : (definable_exists_finite_coefficient_data : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
      rw [h0] at finite_prime_condition_of_max_valuation_diff
      linarith
    have h2 : 0 < definable_exists_finite_coefficient_data := by exact_mod_cast h1
    exact_mod_cast h2
  have h_loc_15806 : ((K.Γ ^ 2 * (eva_104 + 1) : ℕ) : ℝ) = (K.Γ : ℝ) ^ 2 * (eva_104 + 1) := by push_cast; ring
  have hρr : ((K.Γ ^ 2 * definable_exists_finite_coefficient_data : ℕ) : ℝ) = (K.Γ : ℝ) ^ 2 * definable_exists_finite_coefficient_data := by push_cast; ring
  have h_loc_11108 : (0 : ℝ) < (K.Γ : ℝ) ^ 2 * (eva_104 + 1) := by positivity
  have h_loc_5639 : (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (eva_104 + 1)) = (K.Γ : ℝ) ^ 3 * eva_104 + (K.Γ : ℝ) ^ 3 := by ring
  have h_lt_299 : (N : ℝ) < (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (eva_104 + 1)) := by
    rw [h_loc_5639]; linarith
  have h_le_3549 : (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (eva_104 + 1)) ≤ N + (K.Γ : ℝ) ^ 3 := by
    rw [h_loc_5639]; linarith
  have h_loc_20183 : (K.Γ : ℝ) ^ 3 ≤ ((K.Γ : ℝ) - 1) * N := by
    calc (K.Γ : ℝ) ^ 3 ≤ (K.Γ : ℝ) ^ 3 * (((K.Γ : ℝ) - 1) * (K.Γ : ℝ)) :=
          le_mul_of_one_le_right (by positivity)
            (by have h1 := mul_le_mul (by linarith : (1 : ℝ) ≤ (K.Γ : ℝ) - 1) continuous_matrix_eq (by norm_num) (by linarith)
                linarith)
      _ = ((K.Γ : ℝ) - 1) * (K.Γ : ℝ) ^ 4 := by ring
      _ ≤ ((K.Γ : ℝ) - 1) * N := mul_le_mul_of_nonneg_left h_loc_3288 (by linarith)
  have h_loc_14251 : (K.Γ : ℝ) ^ 2 * (eva_104 + 1) ≤ N := by
    refine le_of_mul_le_mul_left ?_ h_lt_1250
    have h1 : ((K.Γ : ℝ) - 1) * N = (K.Γ : ℝ) * N - N := by ring
    linarith
  have h_le_3600 : (K.Γ : ℝ) ^ 2 * definable_exists_finite_coefficient_data * (K.Γ : ℝ) < (K.Γ : ℝ) ^ 2 * (eva_104 + 1) := by
    refine lt_of_mul_lt_mul_left ?_ h_lt_1250.le
    have h1 : (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * definable_exists_finite_coefficient_data * (K.Γ : ℝ)) = (K.Γ : ℝ) ^ 4 * definable_exists_finite_coefficient_data := by ring
    rw [h1]; linarith
  have h_loc_9114 : (0 : ℝ) ≤ definable_exists_finite_coefficient_data := Nat.cast_nonneg _
  have h_le_7320 : (K.Γ : ℝ) ^ 2 * definable_exists_finite_coefficient_data ≤ N := by
    have h1 := mul_le_mul_of_nonneg_right h_loc_807 h_loc_9114
    linarith
  have h_le_5217 : A ≤ (K.Γ : ℝ) ^ 2 * definable_exists_finite_coefficient_data := by
    have h1 : A < definable_exists_finite_coefficient_data + 1 := by
      by_contra h
      have h2 : (definable_exists_finite_coefficient_data : ℝ) + 1 ≤ A := not_lt.1 h
      have h3 := mul_le_mul_of_nonneg_right h2 (pow_pos h_lt_1250 4).le
      have h4 : ((definable_exists_finite_coefficient_data : ℝ) + 1) * (K.Γ : ℝ) ^ 4 = (K.Γ : ℝ) ^ 4 * definable_exists_finite_coefficient_data + (K.Γ : ℝ) ^ 4 := by ring
      linarith
    have h5 := mul_le_mul_of_nonneg_right h_loc_2835 h_loc_9114
    linarith
  have h_le_4721 : A ≤ (K.Γ : ℝ) ^ 2 * (eva_104 + 1) := by
    have h_ne_zero_861 : (0 : ℝ) ≤ A := by linarith
    have h1 : (K.Γ : ℝ) ^ 3 * (A * (K.Γ : ℝ)) < (K.Γ : ℝ) ^ 3 * ((eva_104 : ℝ) + 1) := by
      have h2 : (K.Γ : ℝ) ^ 3 * (A * (K.Γ : ℝ)) = A * (K.Γ : ℝ) ^ 4 := by ring
      have h3 : (K.Γ : ℝ) ^ 3 * ((eva_104 : ℝ) + 1) = (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (eva_104 + 1)) := by ring
      rw [h2, h3]; linarith
    have h4 : A * (K.Γ : ℝ) < (eva_104 : ℝ) + 1 := lt_of_mul_lt_mul_left h1 (by positivity)
    have h5 : A ≤ A * (K.Γ : ℝ) := le_mul_of_one_le_right h_ne_zero_861 continuous_matrix_eq
    have abv_100 : (eva_104 : ℝ) + 1 ≤ (K.Γ : ℝ) ^ 2 * (eva_104 + 1) := le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  have h_loc_13852 : ((N / K.Γ ^ 2 : ℕ) : ℝ) = N / (K.Γ : ℝ) ^ 2 := by
    rw [Nat.cast_div hdvd (by positivity)]; push_cast; ring
  have h_mem_1729 : (K.Γ : ℝ) ^ 2 * (N / (K.Γ : ℝ) ^ 2) = N := by field_simp
  have h_le_8100 : ∀ M : ℕ, 0 < M → A ≤ (M : ℝ) → M ≤ N → K.finite_scale_condition M := by
    intro M hM h_mem_1466 hMN
    unfold UltrascaleBallData.finite_scale_condition
    refine ⟨hM.ne', ?_, ?_⟩
    · rw [h_diff_28, hn, adj_101, h_loc_4851]; exact h_mem_1466
    · have hMr : (0 : ℝ) < M := by exact_mod_cast hM
      have h_loc_8085 : (M : ℝ) ≤ N := by exact_mod_cast hMN
      calc (Fintype.card w.D : ℝ) * Real.log M ≤ Fintype.card w.D * Real.log N :=
            mul_le_mul_of_nonneg_left (Real.log_le_log hMr h_loc_8085) has_matrix_derivative_at_ratio
        _ ≤ measure_eq_2 := h_arg_6676
  have h_le_3009 : K.Γ ^ 2 * (eva_104 + 1) ≤ N := by
    have h1 : ((K.Γ ^ 2 * (eva_104 + 1) : ℕ) : ℝ) ≤ N := by rw [h_loc_15806]; exact h_loc_14251
    exact_mod_cast h1
  have h_le_8125 : K.Γ ^ 2 * definable_exists_finite_coefficient_data ≤ N := by
    have h1 : ((K.Γ ^ 2 * definable_exists_finite_coefficient_data : ℕ) : ℝ) ≤ N := by rw [hρr]; exact h_le_7320
    exact_mod_cast h1
  have hs0 : 0 < N / K.Γ ^ 2 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero lie_103) hdvd) (pow_pos h_lt_1355 2)
  refine ⟨K.Γ ^ 2 * (eva_104 + 1), K.Γ ^ 2 * definable_exists_finite_coefficient_data, hdvd, dvd_mul_right _ _, dvd_mul_right _ _, ?_, hs0, ?_, h_le_3009,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (1 : ℝ) < K.Γ by linarith)
  · rw [Nat.mul_div_cancel_left _ (pow_pos h_lt_1355 2)]; omega
  · refine h_le_8100 _ (Nat.mul_pos (pow_pos h_lt_1355 2) (Nat.succ_pos _)) ?_ h_le_3009
    rw [h_loc_15806]; exact h_le_4721
  · refine h_le_8100 _ ?_ ?_ h_le_8125
    · have h1 : (0 : ℝ) < ((K.Γ ^ 2 * definable_exists_finite_coefficient_data : ℕ) : ℝ) := by rw [hρr]; positivity
      exact_mod_cast h1
    · rw [hρr]; exact h_le_5217
  · refine h_le_8100 _ hs0 ?_ (Nat.div_le_self _ _)
    rw [h_loc_13852]
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left h_loc_807 (by linarith : (0 : ℝ) ≤ A)
    linarith
  · have h1 : ((N / K.Γ ^ 2 : ℕ) : ℝ) * (K.Γ : ℝ) ≤ 2 * ((K.Γ ^ 2 * (eva_104 + 1) : ℕ) : ℝ) := by
      rw [h_loc_13852, h_loc_15806]
      have h2 : (N : ℝ) / (K.Γ : ℝ) ^ 2 * (K.Γ : ℝ) = N / (K.Γ : ℝ) := by field_simp
      rw [h2, div_le_iff₀ h_lt_1250]
      have h3 : 2 * ((K.Γ : ℝ) ^ 2 * (eva_104 + 1)) * (K.Γ : ℝ) =
          (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (eva_104 + 1)) + (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (eva_104 + 1)) := by ring
      have h4 : 0 < (K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (eva_104 + 1)) := by positivity
      linarith
    exact_mod_cast h1
  · have h1 : ((K.Γ ^ 2 * definable_exists_finite_coefficient_data : ℕ) : ℝ) * (K.Γ : ℝ) ≤ 2 * ((K.Γ ^ 2 * (eva_104 + 1) : ℕ) : ℝ) := by
      rw [hρr, h_loc_15806]; linarith
    exact_mod_cast h1
  · rw [h_loc_15806, div_le_iff₀ h_le_1119]
    have h_loc_9582 : 8 * (Fintype.card w.D : ℝ) ≤ sc.τ * (K.Γ : ℝ) := by
      have hlo_156 : (2 : ℝ) ≤ measure_eq_2 ^ 5 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
      have h_loc_102 : 8 * measure_eq_2 ≤ 4 * measure_eq_2 ^ 6 := by
        have h_loc_5274 := mul_le_mul_of_nonneg_left hlo_156 (by linarith : (0 : ℝ) ≤ measure_eq_2)
        have h12 : measure_eq_2 * measure_eq_2 ^ 5 = measure_eq_2 ^ 6 := by ring
        linarith
      linarith
    refine le_of_mul_le_mul_left ?_ h_lt_1250
    calc (K.Γ : ℝ) * ((Fintype.card w.D : ℝ) * ((K.Γ : ℝ) ^ 2 * (eva_104 + 1)))
        = (Fintype.card w.D : ℝ) * ((K.Γ : ℝ) * ((K.Γ : ℝ) ^ 2 * (eva_104 + 1))) := by ring
      _ ≤ (Fintype.card w.D : ℝ) * (2 * N) :=
          mul_le_mul_of_nonneg_left (by linarith) has_matrix_derivative_at_ratio
      _ = (8 * (Fintype.card w.D : ℝ)) * N / 4 := by ring
      _ ≤ (sc.τ * (K.Γ : ℝ)) * N / 4 := by gcongr
      _ = (K.Γ : ℝ) * (sc.τ / 4 * N) := by ring
  · rw [hρr, h_loc_15806, div_le_iff₀ h_loc_11108]
    have hnum : (Fintype.card w.D : ℝ) * (w.extension_set_of_finset * ((w.extension_set_of_finset * (place_index p : ℕ)) *
        (w.extension_set_of_finset * Fintype.card w.D * ((K.Γ : ℝ) ^ 2 * definable_exists_finite_coefficient_data)))) =
        ((Fintype.card w.D : ℝ) * Fintype.card w.D * w.extension_set_of_finset ^ 3 * (place_index p : ℕ)) * ((K.Γ : ℝ) ^ 2 * definable_exists_finite_coefficient_data) := by
      ring
    have h_loc_16179 : (Fintype.card w.D : ℝ) * Fintype.card w.D * w.extension_set_of_finset ^ 3 * (place_index p : ℕ) ≤ measure_eq_2 ^ 6 := by
      have h_diff_20 : (Fintype.card w.D : ℝ) * Fintype.card w.D ≤ measure_eq_2 * measure_eq_2 :=
        mul_le_mul h_loc_24193 h_loc_24193 has_matrix_derivative_at_ratio (by linarith)
      have hc3 : w.extension_set_of_finset ^ 3 ≤ measure_eq_2 ^ 3 := pow_le_pow_left₀ (by linarith) h_loc_6340 3
      calc (Fintype.card w.D : ℝ) * Fintype.card w.D * w.extension_set_of_finset ^ 3 * (place_index p : ℕ)
          ≤ measure_eq_2 * measure_eq_2 * measure_eq_2 ^ 3 * measure_eq_2 :=
            mul_le_mul (mul_le_mul h_diff_20 hc3 (by positivity) (by positivity)) h_le_7061 (by positivity)
              (by positivity)
        _ = measure_eq_2 ^ 6 := by ring
    rw [hnum]
    have h_lt_505 : (0 : ℝ) ≤ (K.Γ : ℝ) ^ 2 * definable_exists_finite_coefficient_data := by positivity
    refine le_of_mul_le_mul_left ?_ h_lt_1250
    calc (K.Γ : ℝ) * (((Fintype.card w.D : ℝ) * Fintype.card w.D * w.extension_set_of_finset ^ 3 * (place_index p : ℕ)) *
          ((K.Γ : ℝ) ^ 2 * definable_exists_finite_coefficient_data))
        ≤ (K.Γ : ℝ) * (measure_eq_2 ^ 6 * ((K.Γ : ℝ) ^ 2 * definable_exists_finite_coefficient_data)) := by gcongr
      _ = measure_eq_2 ^ 6 * ((K.Γ : ℝ) ^ 2 * definable_exists_finite_coefficient_data * (K.Γ : ℝ)) := by ring
      _ ≤ measure_eq_2 ^ 6 * ((K.Γ : ℝ) ^ 2 * (eva_104 + 1)) := by gcongr
      _ = (4 * measure_eq_2 ^ 6) * ((K.Γ : ℝ) ^ 2 * (eva_104 + 1)) / 4 := by ring
      _ ≤ (sc.τ * (K.Γ : ℝ)) * ((K.Γ : ℝ) ^ 2 * (eva_104 + 1)) / 4 := by gcongr
      _ = (K.Γ : ℝ) * (sc.τ / 4 * ((K.Γ : ℝ) ^ 2 * (eva_104 + 1))) := by ring
  · rw [house_nat_cast_2]
    push_cast
    have h1 : 1 + (K.Γ : ℝ) ^ 2 ≤ (g.β * measure_eq_2) ^ 12 := by
      calc 1 + (K.Γ : ℝ) ^ 2 ≤ (K.Γ : ℝ) ^ 3 := by
            have h2 := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ (K.Γ : ℝ)) (by positivity : (0 : ℝ) ≤ (K.Γ : ℝ) ^ 2)
            have h3 : (K.Γ : ℝ) * (K.Γ : ℝ) ^ 2 = (K.Γ : ℝ) ^ 3 := by ring
            linarith
        _ ≤ ((g.β * measure_eq_2) ^ 4) ^ 3 := pow_le_pow_left₀ h_lt_1250.le integral_extension_eq 3
        _ = (g.β * measure_eq_2) ^ 12 := by ring
    calc Real.log (1 + (K.Γ : ℝ) ^ 2) ≤ Real.log ((g.β * measure_eq_2) ^ 12) := Real.log_le_log (by positivity) h1
      _ = 12 * Real.log (g.β * measure_eq_2) := by rw [Real.log_pow]; norm_num
      _ ≤ 12 * sc.T := by linarith
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = sc.T ^ 2 := by ring
  · have h1 : 1 + w.extension_set_of_finset * (place_index p : ℕ) ≤ (g.β * measure_eq_2) ^ 2 := by
      have h2 : w.extension_set_of_finset * (place_index p : ℕ) ≤ measure_eq_2 * measure_eq_2 := mul_le_mul h_loc_6340 h_le_7061 (by linarith) (by linarith)
      have h3 : (2 : ℝ) * (measure_eq_2 * measure_eq_2) ≤ (g.β * measure_eq_2) ^ 2 := by
        have h4 : (g.β * measure_eq_2) ^ 2 = (g.β * g.β) * (measure_eq_2 * measure_eq_2) := by ring
        rw [h4]
        have abv_100 : (2 : ℝ) ≤ g.β * g.β := by
          have h7 := mul_le_mul h_le_1196 h_le_1196 (by norm_num) (by linarith)
          linarith
        exact mul_le_mul_of_nonneg_right abv_100 (by positivity)
      have h5 : (1 : ℝ) ≤ measure_eq_2 * measure_eq_2 := by
        have h7 := mul_le_mul h_loc_3358 h_loc_3358 (by norm_num) (by linarith)
        linarith
      linarith
    calc Real.log (1 + w.extension_set_of_finset * (place_index p : ℕ)) ≤ Real.log ((g.β * measure_eq_2) ^ 2) :=
          Real.log_le_log (by have h2 : 0 ≤ w.extension_set_of_finset * (place_index p : ℕ) := mul_nonneg (by linarith) (by linarith); linarith) h1
      _ = 2 * Real.log (g.β * measure_eq_2) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * sc.T := by linarith
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = sc.T ^ 2 := by ring

end com_125.Field.Quantitative_1.subspace_bound_condition.GaloisAction_12
