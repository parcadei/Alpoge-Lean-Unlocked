module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import P.ExistsIterateCloseToConstant_M47972

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.NonnegativeLogarithm_1

open com_125


theorem exists_power_between_bounds {q₀ : ℕ} (hq₀ : 2 ≤ q₀) {A : ℝ} (hA : 1 ≤ A) :
    ∃ k : ℕ, A ≤ (q₀ : ℝ) ^ k ∧ (q₀ : ℝ) ^ k ≤ q₀ * A := by
  classical
  have tangent_size_one_of_height_axioms : (1 : ℝ) < q₀ := by exact_mod_cast hq₀
  have hex : ∃ k : ℕ, A ≤ (q₀ : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt A tangent_size_one_of_height_axioms
    exact ⟨k, hk.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero]
    nlinarith
  · obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hlt : ¬ A ≤ (q₀ : ℝ) ^ j := Nat.find_min hex (by omega)
    rw [hj, pow_succ]
    have tan_101 : (0 : ℝ) ≤ q₀ := by positivity
    nlinarith [not_le.mp hlt]

theorem bin_entropy_le_sqrt {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) :
    Real.binEntropy p ≤ 4 * Real.sqrt p := by
  rcases h0.eq_or_lt with hp | hp
  · subst hp; simp
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 hp
  have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt h0
  have hs1 : Real.sqrt p ≤ 1 := by
    have := Real.sqrt_le_sqrt (show p ≤ 1 by linarith)
    rwa [Real.sqrt_one] at this
  have commuting_matrix_polynomial_relation : p ≤ Real.sqrt p := by nlinarith
  have key : Real.binEntropy p = p * Real.log p⁻¹ + (1 - p) * Real.log (1 - p)⁻¹ := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    simp only [Real.log_inv]
    ring
  rw [key]
  have hA : p * Real.log p⁻¹ ≤ 2 * Real.sqrt p := by
    have hl : Real.log p⁻¹ = 2 * Real.log (Real.sqrt p)⁻¹ := by
      rw [Real.log_inv, Real.log_inv, Real.log_sqrt h0]; ring
    have hle := Real.log_le_sub_one_of_pos (inv_pos.2 hs)
    rw [hl]
    have h1 : p * (2 * Real.log (Real.sqrt p)⁻¹) ≤ p * (2 * ((Real.sqrt p)⁻¹ - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) h0
    have h3 : p * (Real.sqrt p)⁻¹ = Real.sqrt p := by
      field_simp
      nlinarith [hsq]
    nlinarith
  have hB : (1 - p) * Real.log (1 - p)⁻¹ ≤ p := by
    have h_ne_197 : 0 < 1 - p := by linarith
    have hle := Real.log_le_sub_one_of_pos (inv_pos.2 h_ne_197)
    have h4 : (1 - p) * Real.log (1 - p)⁻¹ ≤ (1 - p) * ((1 - p)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left hle h_ne_197.le
    have h3 : (1 - p) * ((1 - p)⁻¹ - 1) = p := by field_simp; ring
    linarith
  linarith


theorem scale_error_absorption_1 {T T' e' p : ℝ} {c₁ cF : ℕ} (hT : 100 ≤ T) (hT' : T' = T ^ (2 * c₁ + 10))
    (lie_bracket_eq_zero_of_ne : e' = (T' ^ (cF + 3))⁻¹) (hp0 : 0 ≤ p) (hp : p ≤ (T ^ (4 * (4 * c₁ + 16)))⁻¹) :
    2 * T ^ (c₁ + 2) * (1 / T' + 1000 * e' * T' + 50 * e' * Real.sqrt T' +
        2 * (2 * Real.sqrt T') * Real.sqrt (Real.binEntropy p)) + 2 * T / (2 * T ^ (c₁ + 2)) +
      50 * e' * (1 + T ^ (c₁ + 2)) * Real.sqrt (2 * T) ≤ (T ^ c₁)⁻¹ := by
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have harnack_imaginary_part : 1 ≤ T ^ c₁ := one_le_pow₀ pol_110
  set D := T ^ c₁ * T with hD
  have hD0 : 0 < D := by positivity
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le harnack_imaginary_part pol_110
  have hΛ : T ^ (c₁ + 2) = D * T := by rw [hD, pow_add]; ring
  have h_loc_8788 : T' = D ^ 2 * T ^ 8 := by rw [hT', hD]; ring
  have h_le_1485 : T ^ (4 * (4 * c₁ + 16)) = (D ^ 4 * T ^ 12) ^ 4 := by rw [hD]; ring
  have ha : (T ^ c₁)⁻¹ = T / D := by rw [hD]; field_simp
  have h_loc_20097 : 1 ≤ T ^ 8 := one_le_pow₀ pol_110
  have h_le_6995 : 1 ≤ T' := by rw [h_loc_8788]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD1) h_loc_20097
  have hlo_132 : 0 < T' := by linarith
  have h_le_4504 : e' ≤ (T' ^ 3)⁻¹ := by
    rw [lie_bracket_eq_zero_of_ne]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h_le_6995 (by omega))
  have he'0 : 0 ≤ e' := by rw [lie_bracket_eq_zero_of_ne]; positivity
  have hs : Real.sqrt T' ≤ T' := by
    rw [Real.sqrt_le_iff]; exact ⟨hlo_132.le, by nlinarith⟩
  have hr : Real.sqrt (2 * T) ≤ 2 * T := by
    rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
  set X := D ^ 4 * T ^ 12 with hX
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD1) (one_le_pow₀ pol_110)
  have h_loc_24386 : 0 < X := by linarith
  have hpX : p ≤ (X ^ 4)⁻¹ := by rw [← h_le_1485]; exact hp
  have h_loc_21295 : p ≤ 1 / 2 := by
    refine hpX.trans ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (le_trans hT (le_trans (le_self_pow₀ pol_110
      (by omega : (12 : ℕ) ≠ 0)) (le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hD1))
      (le_self_pow₀ hX1 (by omega : (4 : ℕ) ≠ 0))))))
  have h_loc_10850 := bin_entropy_le_sqrt hp0 h_loc_21295
  have commuting_matrix_polynomial_relation : Real.sqrt p ≤ (X ^ 2)⁻¹ := by
    calc Real.sqrt p ≤ Real.sqrt ((X ^ 4)⁻¹) := Real.sqrt_le_sqrt hpX
      _ = (X ^ 2)⁻¹ := by
        rw [Real.sqrt_inv, show X ^ 4 = (X ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hh : Real.sqrt (Real.binEntropy p) ≤ 2 * X⁻¹ := by
    have h4 : Real.binEntropy p ≤ 4 * (X ^ 2)⁻¹ := h_loc_10850.trans (by linarith)
    calc Real.sqrt (Real.binEntropy p) ≤ Real.sqrt (4 * (X ^ 2)⁻¹) := Real.sqrt_le_sqrt h4
      _ = 2 * X⁻¹ := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_inv, Real.sqrt_sq h_loc_24386.le,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have log_height_linear_family : 0 ≤ Real.sqrt (Real.binEntropy p) := Real.sqrt_nonneg _
  have hs0 : 0 ≤ Real.sqrt T' := Real.sqrt_nonneg _
  have hr0 : 0 ≤ Real.sqrt (2 * T) := Real.sqrt_nonneg _
  have h_le_1057 : 2 ≤ T ^ 7 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ pol_110 (by omega)))
  have combined_bound_eq : 16 ≤ T ^ 3 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ pol_110 (by omega)))
  have polynomial_relation_iff : 10000 ≤ T ^ 2 := by nlinarith
  have h_loc_7889 : 2000 ≤ T ^ 15 := le_trans (by linarith) (le_trans polynomial_relation_iff (pow_le_pow_right₀ pol_110 (by norm_num)))
  have h_le_3140 : 200 ≤ T ^ 22 := le_trans (by linarith) (le_trans polynomial_relation_iff (pow_le_pow_right₀ pol_110 (by norm_num)))
  have matrix_geometry_eq : D ≤ D ^ 3 := le_self_pow₀ hD1 (by norm_num)
  have matrix_submodule_geometry : D ≤ D ^ 5 := le_self_pow₀ hD1 (by norm_num)
  have h_loc_10976 : 1 ≤ D * T := one_le_mul_of_one_le_of_one_le hD1 pol_110
  have is_term_binary_apply : 2 * (D * T) * (1 / T') ≤ 1 / D := by
    have e1 : 2 * (D * T) * (1 / T') = 2 / (D * T ^ 7) := by rw [h_loc_8788]; field_simp; try ring
    rw [e1, div_le_div_iff₀ (by positivity) hD0]
    have := mul_le_mul_of_nonneg_left h_le_1057 hD0.le
    linarith
  have span_pow_le_derivation_filtration : 2 * (D * T) * (1000 * e' * T') ≤ 1 / D := by
    have m1 : 2 * (D * T) * (1000 * e' * T') ≤ 2 * (D * T) * (1000 * (T' ^ 3)⁻¹ * T') := by gcongr
    have e1 : 2 * (D * T) * (1000 * (T' ^ 3)⁻¹ * T') = 2000 / (D ^ 3 * T ^ 15) := by
      rw [h_loc_8788]; field_simp; try ring
    have h2 : 2000 / (D ^ 3 * T ^ 15) ≤ 1 / D := by
      rw [div_le_div_iff₀ (by positivity) hD0]
      have := mul_le_mul matrix_geometry_eq h_loc_7889 (by norm_num) (by positivity)
      linarith
    linarith
  have residue_difference_mem : 2 * (D * T) * (50 * e' * Real.sqrt T') ≤ 1 / D := by
    have m1 : 2 * (D * T) * (50 * e' * Real.sqrt T') ≤ 2 * (D * T) * (50 * (T' ^ 3)⁻¹ * T') := by gcongr
    have e1 : 2 * (D * T) * (50 * (T' ^ 3)⁻¹ * T') = 100 / (D ^ 3 * T ^ 15) := by
      rw [h_loc_8788]; field_simp; try ring
    have h2 : 100 / (D ^ 3 * T ^ 15) ≤ 1 / D := by
      rw [div_le_div_iff₀ (by positivity) hD0]
      have := mul_le_mul matrix_geometry_eq h_loc_7889 (by norm_num) (by positivity)
      linarith
    linarith
  have eigenspace_inf_finrank_bound : 2 * (D * T) * (2 * (2 * Real.sqrt T') * Real.sqrt (Real.binEntropy p)) ≤ 1 / D := by
    have m1 : 2 * (D * T) * (2 * (2 * Real.sqrt T') * Real.sqrt (Real.binEntropy p)) ≤
        2 * (D * T) * (2 * (2 * T') * (2 * X⁻¹)) := by gcongr
    have e1 : 2 * (D * T) * (2 * (2 * T') * (2 * X⁻¹)) = 16 / (D * T ^ 3) := by
      rw [h_loc_8788, hX]; field_simp; try ring
    have h2 : 16 / (D * T ^ 3) ≤ 1 / D := by
      rw [div_le_div_iff₀ (by positivity) hD0]
      have := mul_le_mul_of_nonneg_left combined_bound_eq hD0.le
      linarith
    linarith
  have transform_complex_function : 2 * T / (2 * (D * T)) = 1 / D := by field_simp
  have polynomial_atlas_data : 50 * e' * (1 + D * T) * Real.sqrt (2 * T) ≤ 1 / D := by
    have h1 : 1 + D * T ≤ 2 * (D * T) := by linarith
    have m1 : 50 * e' * (1 + D * T) * Real.sqrt (2 * T) ≤ 50 * (T' ^ 3)⁻¹ * (2 * (D * T)) * (2 * T) := by
      gcongr
    have e1 : 50 * (T' ^ 3)⁻¹ * (2 * (D * T)) * (2 * T) = 200 / (D ^ 5 * T ^ 22) := by
      rw [h_loc_8788]; field_simp; try ring
    have h2 : 200 / (D ^ 5 * T ^ 22) ≤ 1 / D := by
      rw [div_le_div_iff₀ (by positivity) hD0]
      have := mul_le_mul matrix_submodule_geometry h_le_3140 (by norm_num) (by positivity)
      linarith
    linarith
  rw [hΛ, ha]
  have hsum : 6 / D ≤ T / D := div_le_div_of_nonneg_right (by linarith) hD0.le
  have expand : 2 * (D * T) * (1 / T' + 1000 * e' * T' + 50 * e' * Real.sqrt T' +
      2 * (2 * Real.sqrt T') * Real.sqrt (Real.binEntropy p)) =
      2 * (D * T) * (1 / T') + 2 * (D * T) * (1000 * e' * T') + 2 * (D * T) * (50 * e' * Real.sqrt T') +
      2 * (D * T) * (2 * (2 * Real.sqrt T') * Real.sqrt (Real.binEntropy p)) := by ring
  have log_height_ratio_le : 1 / D + 1 / D + 1 / D + 1 / D + 1 / D + 1 / D = 6 / D := by ring
  rw [expand]
  linarith [is_term_binary_apply, span_pow_le_derivation_filtration, residue_difference_mem, eigenspace_inf_finrank_bound, transform_complex_function, polynomial_atlas_data]

theorem approximation_error_le_inv_pow {T e x : ℝ} {c₁ : ℕ} (hT : 100 ≤ T) (he0 : 0 ≤ e)
    (he : e ≤ (T ^ (4 * (c₁ + 5)))⁻¹) (hx0 : 0 ≤ x) (hx : x ≤ (T ^ (4 * (c₁ + 5)))⁻¹) :
    (T ^ (c₁ + 1))⁻¹ + Real.sqrt T * (20 * e + 20 * exists_uniform_approximation_exponent x T) ≤ (T ^ c₁)⁻¹ := by
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  set a := T ^ c₁ with ha
  have harnack_imaginary_part : 1 ≤ a := one_le_pow₀ pol_110
  have ha0 : 0 < a := by linarith
  set Y := a * T ^ 5 with hY
  have continuous_matrix_eq_2 : 1 ≤ T ^ 5 := one_le_pow₀ pol_110
  have h_le_6454 : 1 ≤ Y := one_le_mul_of_one_le_of_one_le harnack_imaginary_part continuous_matrix_eq_2
  have h_mem_1528 : 0 < Y := by linarith
  have h_loc_12477 : T ≤ Y := le_trans (le_self_pow₀ pol_110 (by norm_num)) (le_mul_of_one_le_left (by positivity) harnack_imaginary_part)
  have hTK : T ^ (4 * (c₁ + 5)) = Y ^ 4 := by rw [hY, ha]; ring
  rw [hTK] at he hx
  have h_lt_904 : 2 ≤ Y ^ 4 := le_trans (by norm_num) (le_trans hT (le_trans h_loc_12477 (le_self_pow₀ h_le_6454 (by norm_num))))
  have hx12 : x ≤ 1 / 2 := hx.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) h_lt_904)
  have h_loc_10850 := bin_entropy_le_sqrt hx0 hx12
  have hsx : Real.sqrt x ≤ (Y ^ 2)⁻¹ := by
    calc Real.sqrt x ≤ Real.sqrt ((Y ^ 4)⁻¹) := Real.sqrt_le_sqrt hx
      _ = (Y ^ 2)⁻¹ := by
        rw [Real.sqrt_inv, show Y ^ 4 = (Y ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h_loc_6446 : x * T ≤ (Y ^ 2)⁻¹ := by
    have h1 : x * T ≤ (Y ^ 4)⁻¹ * Y := mul_le_mul hx h_loc_12477 adj_101.le (by positivity)
    have h2 : (Y ^ 4)⁻¹ * Y ≤ (Y ^ 2)⁻¹ := by
      rw [show (Y ^ 4)⁻¹ * Y = ((Y ^ 2)⁻¹) * (Y / Y ^ 2) by field_simp; try ring]
      have : Y / Y ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      have h0 : 0 ≤ (Y ^ 2)⁻¹ := by positivity
      nlinarith
    linarith
  have hf : exists_uniform_approximation_exponent x T ≤ 3 * Y⁻¹ := by
    unfold exists_uniform_approximation_exponent
    have h5 : Real.binEntropy x + x * T ≤ (3 * Y⁻¹) ^ 2 := by
      have : (3 * Y⁻¹) ^ 2 = 9 * (Y ^ 2)⁻¹ := by field_simp; try ring
      have h_le_5311 : 0 ≤ (Y ^ 2)⁻¹ := by positivity
      rw [this]; linarith
    calc Real.sqrt (Real.binEntropy x + x * T) ≤ Real.sqrt ((3 * Y⁻¹) ^ 2) := Real.sqrt_le_sqrt h5
      _ = 3 * Y⁻¹ := Real.sqrt_sq (by positivity)
  have h_loc_23350 : e ≤ Y⁻¹ := he.trans (inv_anti₀ h_mem_1528 (le_self_pow₀ h_le_6454 (by norm_num)))
  have h_loc_23778 : Real.sqrt T ≤ T := by rw [Real.sqrt_le_iff]; exact ⟨adj_101.le, by nlinarith⟩
  have combine_arithmetic_bounds : 20 * e + 20 * exists_uniform_approximation_exponent x T ≤ 80 * Y⁻¹ := by linarith
  have h_loc_2407 : 0 ≤ 20 * e + 20 * exists_uniform_approximation_exponent x T := by
    have : 0 ≤ exists_uniform_approximation_exponent x T := Real.sqrt_nonneg _
    linarith
  have m1 : Real.sqrt T * (20 * e + 20 * exists_uniform_approximation_exponent x T) ≤ T * (80 * Y⁻¹) :=
    mul_le_mul h_loc_23778 combine_arithmetic_bounds h_loc_2407 adj_101.le
  have e1 : T * (80 * Y⁻¹) = 80 / (a * T ^ 4) := by rw [hY]; field_simp; try ring
  have e2 : (T ^ (c₁ + 1))⁻¹ = 1 / (a * T) := by rw [ha, pow_succ]; field_simp
  have spe_100 : (T ^ c₁)⁻¹ = 1 / a := by rw [ha, one_div]
  rw [e2, spe_100]
  have integral_base_eq : 100 * T ≤ T ^ 4 := by
    have : T ≤ T ^ 3 := le_self_pow₀ pol_110 (by norm_num)
    nlinarith
  have shifted_commutator_sandwich_eq_zero : 80 / (a * T ^ 4) ≤ 1 / (a * T) * (4 / 5) := by
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  have mul_106 : 1 / (a * T) ≤ 1 / a * (1 / 100) := by
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 0 ≤ 1 / a := by positivity
  nlinarith

end ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.NonnegativeLogarithm_1
