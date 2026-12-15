module
public import P.MemBallIntervalIff_M72078
public import P.InverseScaleErrorBounds_M05341

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.FiniteLogWeights.NonnegativeLog_1

open com_125

theorem exists_nat_log_between (A : ℝ) (hA : 0 ≤ A) : ∃ Q : ℕ, 0 < Q ∧ A ≤ Real.log Q ∧ Real.log Q ≤ A + 1 := by
  have he : 1 ≤ Real.exp A := Real.one_le_exp hA
  refine ⟨⌈Real.exp A⌉₊, Nat.ceil_pos.2 (by linarith), ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le (by have := Nat.le_ceil (Real.exp A); linarith)]
    exact Nat.le_ceil _
  · have h1 : (⌈Real.exp A⌉₊ : ℝ) ≤ Real.exp A * Real.exp 1 := by
      have h2 := (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Real.exp A)).le
      have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    rw [Real.log_le_iff_le_exp (by have := Nat.le_ceil (Real.exp A); linarith), Real.exp_add]
    exact h1

theorem scaled_lex_error_estimate {T Λ S s : ℝ} (hT : 1 ≤ T) (hx : 100 ≤ T ^ (1 / 1000 : ℝ)) (hs0 : 0 ≤ s)
    (hs : s ≤ T ^ (1 / 1000 : ℝ)) (hΛ : Λ ≤ T ^ (1 / 100 : ℝ)) (hS : S ≤ T ^ (1 / 1000 : ℝ)) :
    5 * (Λ * int_to_lex_product ((T ^ 9)⁻¹) S) + 5 * T ^ (-((1 / 3 : ℝ) ^ 3)) + 10 * (T ^ (-((1 / 3 : ℝ) ^ 3)) * s) +
      2 * ((1 + 5) * T ^ (-((1 / 3 : ℝ) ^ 2)) * s) + 2 * (2 / T * s) ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by
  have adj_101 : 0 < T := by linarith
  have spe_100 : T ^ (-((1 / 3 : ℝ) ^ 3)) = T ^ (-(1 / 27 : ℝ)) := by norm_num
  have e2 : T ^ (-((1 / 3 : ℝ) ^ 2)) = T ^ (-(1 / 9 : ℝ)) := by norm_num
  have field_condition_of_matrix_valuation : T ^ (-((1 / 3 : ℝ) ^ 9)) = T ^ (-(1 / 19683 : ℝ)) := by norm_num
  rw [spe_100, e2, field_condition_of_matrix_valuation]
  have hx0 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg adj_101.le _
  have specialize_rename_eq_aeval : 0 ≤ T ^ (-(1 / 27 : ℝ)) := Real.rpow_nonneg adj_101.le _
  have double_block_equiv_1 : T ^ (-(1 / 9 : ℝ)) ≤ T ^ (-(1 / 27 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hinv : 2 / T ≤ 2 * T ^ (-(1 / 27 : ℝ)) := by
    have : T ^ (-1 : ℝ) ≤ T ^ (-(1 / 27 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    rw [Real.rpow_neg_one] at this
    rw [div_eq_mul_inv]
    linarith
  have h_le_889 : (T ^ 9)⁻¹ = T ^ (-9 : ℝ) := by
    rw [Real.rpow_neg adj_101.le]
    norm_num
  have hk : int_to_lex_product ((T ^ 9)⁻¹) S ≤ 2 * T ^ (-3 : ℝ) := by
    unfold int_to_lex_product
    rw [h_le_889]
    have ha : (T ^ (-9 : ℝ)) ^ ((3 : ℝ) / 4) ≤ T ^ (-6 : ℝ) := by
      rw [← Real.rpow_mul adj_101.le]
      exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    have hb : T ^ (-9 : ℝ) * S ≤ T ^ (-6 : ℝ) := by
      calc T ^ (-9 : ℝ) * S ≤ T ^ (-9 : ℝ) * T ^ (1 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg adj_101.le _)
        _ = T ^ ((-9 : ℝ) + 1 / 1000) := (Real.rpow_add adj_101 _ _).symm
        _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    have hsq : (2 * T ^ (-3 : ℝ)) ^ 2 = 4 * T ^ (-6 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (T ^ (-3 : ℝ)) 2, ← Real.rpow_mul adj_101.le]
      norm_num
    have h2n : 0 ≤ 2 * T ^ (-3 : ℝ) := mul_nonneg (by norm_num) (Real.rpow_nonneg adj_101.le _)
    calc Real.sqrt (3 * (T ^ (-9 : ℝ)) ^ ((3 : ℝ) / 4) + T ^ (-9 : ℝ) * S)
        ≤ Real.sqrt ((2 * T ^ (-3 : ℝ)) ^ 2) := Real.sqrt_le_sqrt (by rw [hsq]; linarith)
      _ = 2 * T ^ (-3 : ℝ) := Real.sqrt_sq h2n
  have matrix_comparison_of_local_data : 0 ≤ int_to_lex_product ((T ^ 9)⁻¹) S := Real.sqrt_nonneg _
  have t1 : Λ * int_to_lex_product ((T ^ 9)⁻¹) S ≤ T ^ (1 / 100 : ℝ) * (2 * T ^ (-3 : ℝ)) :=
    mul_le_mul hΛ hk matrix_comparison_of_local_data (Real.rpow_nonneg adj_101.le _)
  have h_loc_9356 : 20 * (T ^ (1 / 100 : ℝ) * (2 * T ^ (-3 : ℝ))) ≤ T ^ (-(1 / 19683 : ℝ)) := by
    have hp : T ^ (1 / 100 : ℝ) * T ^ (-3 : ℝ) * T ^ (1 / 1000 : ℝ) = T ^ ((1 / 100 : ℝ) + -3 + 1 / 1000) := by
      rw [Real.rpow_add adj_101, Real.rpow_add adj_101]
    have hq : T ^ ((1 / 100 : ℝ) + -3 + 1 / 1000) ≤ T ^ (-(1 / 19683 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    have hpos : 0 ≤ T ^ (1 / 100 : ℝ) * T ^ (-3 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg adj_101.le _) (Real.rpow_nonneg adj_101.le _)
    nlinarith
  have polynomial_criterion_of_valuation_reduction : 62 * (T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ)) ≤ T ^ (-(1 / 19683 : ℝ)) := by
    have hp : T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ) * T ^ (1 / 1000 : ℝ) =
        T ^ (-(1 / 27 : ℝ) + 1 / 1000 + 1 / 1000) := by
      rw [Real.rpow_add adj_101, Real.rpow_add adj_101]
    have hq : T ^ (-(1 / 27 : ℝ) + 1 / 1000 + 1 / 1000) ≤ T ^ (-(1 / 19683 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    have hpos : 0 ≤ T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ) := mul_nonneg specialize_rename_eq_aeval hx0
    nlinarith
  have t2 : T ^ (-(1 / 27 : ℝ)) * s ≤ T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hs specialize_rename_eq_aeval
  have matrix_submodule_bound_combined : (1 + 5) * T ^ (-(1 / 9 : ℝ)) * s ≤ 6 * (T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ)) := by
    have := mul_le_mul double_block_equiv_1 hs hs0 specialize_rename_eq_aeval
    nlinarith
  have integral_base_of_positive_level : 2 / T * s ≤ 2 * (T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ)) := by
    have := mul_le_mul hinv hs hs0 (mul_nonneg (by norm_num) specialize_rename_eq_aeval)
    nlinarith
  have valuation_of_lie_reduction_1 : T ^ (-(1 / 27 : ℝ)) ≤ T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 1000 : ℝ) := by
    nlinarith
  linarith

end ExtendedRiemannHypothesis_1.Base.FiniteLogWeights.NonnegativeLog_1

namespace ExtendedRiemannHypothesis_1.Base.FiniteLogWeights.NonnegativeLog_1

open com_125 Ari_102 MetricCone ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition ExtendedRiemannHypothesis_1.Base

theorem le_rpow_inv_of_pow_le {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) {N : ℕ} (hN : N ≠ 0) (h : a ^ N ≤ T) :
    a ≤ T ^ (1 / (N : ℝ)) := by
  rw [← pow_le_pow_iff_left₀ ha (Real.rpow_nonneg hT _) hN, ← Real.rpow_natCast (T ^ (1 / (N : ℝ))),
    ← Real.rpow_mul hT, one_div_mul_cancel (Nat.cast_ne_zero.2 hN), Real.rpow_one]
  exact h

theorem five_mul_min_one_fifth (s : ℝ≥0) : 5 * min s (1 / 5) = min 1 (5 * s) := by
  have h5 : (5 : ℝ≥0) * (1 / 5) = 1 := mul_one_div_cancel (by norm_num)
  rcases le_total s (1 / 5) with hs | hs
  · have : 5 * s ≤ 1 := by
      calc 5 * s ≤ 5 * (1 / 5) := by gcongr
        _ = 1 := h5
    rw [min_eq_left hs, min_eq_right this]
  · have : 1 ≤ 5 * s := by
      calc (1 : ℝ≥0) = 5 * (1 / 5) := h5.symm
        _ ≤ 5 * s := by gcongr
    rw [min_eq_right hs, h5, min_eq_left this]

theorem affine_relation_system_of_scale (kl linear_approximation_filter m i : ℕ) : (indexed_root_enumeration_certificate kl linear_approximation_filter m i).AffineRelationSystem m (-(kl : ℤ)) linear_approximation_filter := by
  refine ⟨fun k j j' h_loc_15441 => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · unfold indexed_root_enumeration_certificate
    dsimp only
    split_ifs <;> first | exact le_rfl | exact zero_le | omega | gcongr
  · unfold indexed_root_enumeration_certificate
    split_ifs
    · exact div_le_one_of_le₀ (by exact_mod_cast (show m - i - j ≤ 5 * m by omega)) zero_le
    · exact le_rfl
    · exact zero_le
    · exact zero_le
  · have h0 : m - i - j = 0 := by omega
    have h1 : ¬ j < m := by omega
    simp [indexed_root_enumeration_certificate, h0, h1]
  · unfold indexed_root_enumeration_certificate at eva_108
    split_ifs at eva_108
    all_goals first | omega | exact absurd rfl eva_108

end ExtendedRiemannHypothesis_1.Base.FiniteLogWeights.NonnegativeLog_1
