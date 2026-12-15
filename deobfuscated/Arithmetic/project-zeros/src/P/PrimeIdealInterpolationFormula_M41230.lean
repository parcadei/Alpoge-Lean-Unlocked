module
public import P.RationalUltrascale_M24752
public import P.NegMulErrorBound_M48366
public import P.SumEqZeroOfMomentsEqZero_M24467

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Full_1.PrimeGrowthEstimates.FiniteRealBounds

open com_125

theorem prime_ideal_interpolation_formula {A C₀ extend_local_section C c m κ : ℕ} (hC : C = 2 * (A + C₀ + extend_local_section + 10)) (hc : 3 ^ 8 * (A + C₀ + 10) ≤ c)
    {sc : RationalUltrascale} {Θ ε : ℝ} (hΘ : 100 ≤ Θ) (theta_pow_le_scale_1 : Θ ^ c ≤ sc.T) (hε : ε = Θ ^ (-(C : ℝ))) (hm : (m : ℝ) ≤ Θ)
    (hκ : 1 ≤ κ) :
    ((C₀ : ℝ) * ((extend_local_section : ℝ) * (m : ℝ) ^ 3 * √ε + prime_power_residue_family_condition.neg_mul_error_bound sc 5 + prime_power_residue_family_condition.neg_mul_error_bound sc 5 + prime_power_residue_family_condition.neg_mul_error_bound sc 7) *
        √(Fintype.card (ExtendedRiemannHypothesis_1.SignedPairingIdentities.residue_family Unit κ m) : ℝ) + 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 6) / √(κ : ℝ) ≤ Θ ^ (-(A : ℝ)) := by
  subst hC
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_loc_24386 : (0 : ℝ) < Θ ^ A := pow_pos h_le_3767 _
  have h_le_6454 : (1 : ℝ) ≤ Θ ^ C₀ := one_le_pow₀ h_le_5806
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le (pow_pos h_le_3767 _) theta_pow_le_scale_1
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ h_le_5806) theta_pow_le_scale_1
  have log_height_nat_cast_le_finrank_mul : ∀ x : ℕ, (x : ℝ) ≤ Θ ^ x := by
    intro x
    induction x with
    | zero => simp
    | succ k ih =>
      have h1 : (1 : ℝ) ≤ Θ ^ k := one_le_pow₀ h_le_5806
      have h2 : 100 * Θ ^ k ≤ Θ ^ k * Θ := by nlinarith
      push_cast
      rw [pow_succ]
      nlinarith
  have hA : Θ ^ (-(A : ℝ)) = (Θ ^ A)⁻¹ := by rw [Real.rpow_neg h_le_3767.le, Real.rpow_natCast]
  have hs : √ε = (Θ ^ A * Θ ^ C₀ * Θ ^ extend_local_section * Θ ^ 10)⁻¹ := by
    rw [hε, Real.sqrt_eq_rpow, ← Real.rpow_mul h_le_3767.le]
    rw [show (-(((2 * (A + C₀ + extend_local_section + 10) : ℕ) : ℝ)) * (1 / 2 : ℝ)) = -(((A + C₀ + extend_local_section + 10 : ℕ)) : ℝ) by
      push_cast; ring]
    rw [Real.rpow_neg h_le_3767.le, Real.rpow_natCast]
    congr 1
    ring
  have hs0 : 0 ≤ √ε := Real.sqrt_nonneg _
  have hlo_101 : ∀ j ≤ 7, prime_power_residue_family_condition.neg_mul_error_bound sc j ≤ (Θ ^ A * Θ ^ C₀ * Θ ^ 10)⁻¹ := by
    intro j hj
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    have hc' : (3 : ℝ) ^ 8 * ((A : ℝ) + C₀ + 10) ≤ c := by exact_mod_cast hc
    have h_ne_zero_861 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    have analytic_geometry : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg _
    have h_loc_3245 : (0 : ℝ) ≤ (1 / 3) ^ 7 := by positivity
    calc sc.T ^ (-((1 / 3 : ℝ) ^ j)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 7)) := by
          apply Real.rpow_le_rpow_of_exponent_le pol_110
          have : (1 / 3 : ℝ) ^ 7 ≤ (1 / 3) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
          linarith
      _ ≤ (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 7)) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos h_le_3767 _) theta_pow_le_scale_1 (by linarith)
      _ = Θ ^ ((c : ℝ) * (-((1 / 3 : ℝ) ^ 7))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_3767.le]
      _ ≤ Θ ^ (-(((A + C₀ + 10 : ℕ)) : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le h_le_5806
          push_cast
          norm_num at hc' ⊢
          linarith
      _ = (Θ ^ A * Θ ^ C₀ * Θ ^ 10)⁻¹ := by
          rw [Real.rpow_neg h_le_3767.le, Real.rpow_natCast]
          congr 1
          ring
  have h_loc_1940 : ∀ j, 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc j := fun j => Real.rpow_nonneg adj_101.le _
  have hcard : (Fintype.card (ExtendedRiemannHypothesis_1.SignedPairingIdentities.residue_family Unit κ m) : ℝ) = (κ : ℝ) * ((m : ℝ) + 1) := by
    simp [ExtendedRiemannHypothesis_1.SignedPairingIdentities.residue_family, Fintype.card_prod]
  have hK1 : (1 : ℝ) ≤ √(κ : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hκ
  have hK0 : (0 : ℝ) < √(κ : ℝ) := by linarith
  have hlo_118 : (0 : ℝ) ≤ √((m : ℝ) + 1) := Real.sqrt_nonneg _
  have hR : √((m : ℝ) + 1) ≤ Θ := by
    rw [Real.sqrt_le_left h_le_3767.le]
    nlinarith
  rw [hcard, Real.sqrt_mul (Nat.cast_nonneg _), hA]
  set K := √(κ : ℝ) with h_loc_10744
  set R := √((m : ℝ) + 1) with h_loc_18331
  set integral_polynomial_hypothesis_of_aux_conditions := prime_power_residue_family_condition.neg_mul_error_bound sc 5
  set eval_zero_combination_eq_sq := prime_power_residue_family_condition.neg_mul_error_bound sc 6
  set h_loc_14860 := prime_power_residue_family_condition.neg_mul_error_bound sc 7
  set E := (Θ ^ A * Θ ^ C₀ * Θ ^ 10)⁻¹ with h_loc_18443
  have h_le_2983 : integral_polynomial_hypothesis_of_aux_conditions ≤ E := hlo_101 5 (by norm_num)
  have h_le_3914 : eval_zero_combination_eq_sq ≤ E := hlo_101 6 (by norm_num)
  have h_loc_18332 : h_loc_14860 ≤ E := hlo_101 7 (by norm_num)
  have he : integral_polynomial_hypothesis_of_aux_conditions + integral_polynomial_hypothesis_of_aux_conditions + h_loc_14860 ≤ 3 * E := by linarith
  have h_le_2425 : 0 ≤ eval_zero_combination_eq_sq := h_loc_1940 6
  have h_ne_zero_1026 : 0 ≤ E := by positivity
  have h_loc_16522 : (C₀ : ℝ) * extend_local_section * (m : ℝ) ^ 3 * √ε * R ≤ Θ ^ C₀ * Θ ^ extend_local_section * Θ ^ 3 * √ε * Θ := by
    have h3 : (m : ℝ) ^ 3 ≤ Θ ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm 3
    have := log_height_nat_cast_le_finrank_mul C₀
    have := log_height_nat_cast_le_finrank_mul extend_local_section
    gcongr
  have h_loc_18419 : Θ ^ C₀ * Θ ^ extend_local_section * Θ ^ 3 * √ε * Θ = (Θ ^ A * Θ ^ 6)⁻¹ := by
    rw [hs]
    field_simp
  have h_lt_1111 : (C₀ : ℝ) * (integral_polynomial_hypothesis_of_aux_conditions + integral_polynomial_hypothesis_of_aux_conditions + h_loc_14860) * R ≤ Θ ^ C₀ * (3 * E) * Θ := by
    have hC := log_height_nat_cast_le_finrank_mul C₀
    have h5 : 0 ≤ integral_polynomial_hypothesis_of_aux_conditions := h_loc_1940 5
    have h7 : 0 ≤ h_loc_14860 := h_loc_1940 7
    have hb : 0 ≤ Θ ^ C₀ * (3 * E) := mul_nonneg (by positivity) (by linarith)
    exact mul_le_mul (mul_le_mul hC he (by linarith) (by positivity)) hR hlo_118 hb
  have hsum : (C₀ : ℝ) * (extend_local_section * (m : ℝ) ^ 3 * √ε + integral_polynomial_hypothesis_of_aux_conditions + integral_polynomial_hypothesis_of_aux_conditions + h_loc_14860) * R + 2 * eval_zero_combination_eq_sq ≤ (Θ ^ A)⁻¹ := by
    have hsplit : (C₀ : ℝ) * (extend_local_section * (m : ℝ) ^ 3 * √ε + integral_polynomial_hypothesis_of_aux_conditions + integral_polynomial_hypothesis_of_aux_conditions + h_loc_14860) * R =
        (C₀ : ℝ) * extend_local_section * (m : ℝ) ^ 3 * √ε * R + (C₀ : ℝ) * (integral_polynomial_hypothesis_of_aux_conditions + integral_polynomial_hypothesis_of_aux_conditions + h_loc_14860) * R := by ring
    have hlo_156 : Θ ^ 4 + 3 * Θ + 2 ≤ Θ ^ 10 := by
      have h4 : Θ ≤ Θ ^ 4 := by
        calc Θ = Θ ^ 1 := (pow_one Θ).symm
          _ ≤ Θ ^ 4 := pow_le_pow_right₀ h_le_5806 (by norm_num)
      have abv_100 : 100 ≤ Θ ^ 6 := by
        calc (100 : ℝ) ≤ Θ := hΘ
          _ = Θ ^ 1 := (pow_one Θ).symm
          _ ≤ Θ ^ 6 := pow_le_pow_right₀ h_le_5806 (by norm_num)
      have large_degree : 100 * Θ ^ 4 ≤ Θ ^ 6 * Θ ^ 4 :=
        mul_le_mul_of_nonneg_right abv_100 (by positivity)
      have : Θ ^ 10 = Θ ^ 6 * Θ ^ 4 := by ring
      nlinarith
    have hfin : (Θ ^ A * Θ ^ 6)⁻¹ + Θ ^ C₀ * (3 * E) * Θ + 2 * E ≤ (Θ ^ A)⁻¹ := by
      have h_mem_1528 : (0 : ℝ) < Θ ^ C₀ := by positivity
      calc (Θ ^ A * Θ ^ 6)⁻¹ + Θ ^ C₀ * (3 * E) * Θ + 2 * E
          = (Θ ^ 4 * Θ ^ C₀ + 3 * Θ * Θ ^ C₀ + 2) / (Θ ^ A * Θ ^ C₀ * Θ ^ 10) := by
            rw [h_loc_18443]
            field_simp
        _ ≤ (Θ ^ C₀ * Θ ^ 10) / (Θ ^ A * Θ ^ C₀ * Θ ^ 10) := by
            gcongr
            nlinarith [mul_le_mul_of_nonneg_left hlo_156 h_mem_1528.le]
        _ = (Θ ^ A)⁻¹ := by
            field_simp
    rw [hsplit]
    linarith
  rw [div_le_iff₀ hK0]
  have hlo_102 : (C₀ : ℝ) * (extend_local_section * (m : ℝ) ^ 3 * √ε + integral_polynomial_hypothesis_of_aux_conditions + integral_polynomial_hypothesis_of_aux_conditions + h_loc_14860) * (K * R) + 2 * eval_zero_combination_eq_sq ≤
      ((C₀ : ℝ) * (extend_local_section * (m : ℝ) ^ 3 * √ε + integral_polynomial_hypothesis_of_aux_conditions + integral_polynomial_hypothesis_of_aux_conditions + h_loc_14860) * R + 2 * eval_zero_combination_eq_sq) * K := by
    nlinarith [mul_nonneg h_le_2425 (sub_nonneg.2 hK1)]
  calc _ ≤ _ := hlo_102
    _ ≤ (Θ ^ A)⁻¹ * K := mul_le_mul_of_nonneg_right hsum hK0.le

end ExtendedRiemannHypothesis_1.Full_1.PrimeGrowthEstimates.FiniteRealBounds

end
