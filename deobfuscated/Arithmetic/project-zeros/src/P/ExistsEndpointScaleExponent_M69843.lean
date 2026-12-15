module

public import P.CubicSplittingHeightData_M17872
public import P.LocalExponentSumSubCorrection_M52190
public import P.SeparatedScaleBounds_M23067
public import P.RationalMatrixAlgebraConditions_M91135
public import P.ScaleErrorLe_M83524
public import P.EndpointOrderOne_M07368
public import P.HeightLeOfSumBounds_M70014
public import P.ProfileScaleBound_M43979
public import P.ResidueConditionMono_M52460
public import P.CubicHeightEstimate_M12678
public import P.ExistsUniformWeightPowerBound_M38826
public import P.SevenLeScale_M02033

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

set_option maxHeartbeats 800000 in
theorem exists_endpoint_scale_exponent_1 (hS : com_125.galois_field_measure_condition) : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : endpoint_order_condition Pl h_arg_11590 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ} {R'' : ℕ}
    (hH : CubicSplittingHeightData sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    RationalMatrixAlgebraConditions c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) → (m : ℝ) ≤ Θ →
    finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → ParametricSpecializationBounds a ν Hn wi →
    (t : ℝ) * sc.G ^ 5 + 2 ≤ R'' → (R'' : ℝ) ≤ sc.G ^ 7 →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (q α) ∧ zc + c * Real.log sc.T ≤ Real.log (e.skew_adjoint_of_hermitian_contraction a q α) ∧
      Real.log (q α) ≤ z ∧ Real.log (e.skew_adjoint_of_hermitian_contraction a q α) ≤ z) →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.skew_adjoint_of_hermitian_contraction a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ Fintype.card σ →
    ∀ (ζ : ∀ α, ResidueCellEstimate w sc (q α) (root_window_weight h η (root_certificate_family A f) α))
      (ζ' : ∀ α, ResidueCellEstimate w sc (e.skew_adjoint_of_hermitian_contraction a q α) (root_window_weight h η (endpoint_root_certificate e h η lam A f) α)),
    (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) → (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ' α)) →
      SquareCornerBounds (e.inv_100 hH.inj wi t R'' hH.val_111 (Inv_100.wei_100 fun α => (ζ α).toInv_100)) (Inv_100.wei_100 fun α => (ζ' α).toInv_100)
        (Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) + o₁ sc) := by
  obtain ⟨c₁, hA⟩ := FiniteMeasure_1.exists_endpoint_scale_exponent_2 hS
  obtain ⟨c₂, hN⟩ := FiniteMeasure_1.exists_endpoint_measure_constant hS
  refine ⟨c₁ + 8 * c₂ + 1000, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_arg_11590 _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R'' hH hE h_loc_10696 h_loc_10017
    hSup h_loc_11712 hR1 h_le_389 hfl h_loc_5860 hlo h_mem_2319 h_loc_16115 h_arg_11681 h_le_6445 hUT hM1 ζ ζ' hζ hζ'
  have hT := hE.exists_small_power_specialization
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_3903 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have down : ∀ c' : ℕ, c' ≤ c₁ + 8 * c₂ + 1000 →
      RationalMatrixAlgebraConditions c' Θ sc h η (Fintype.card σ) ∧ sc.T ^ c' ≤ (t : ℝ) ∧
      (∀ α, zc + c' * Real.log sc.T ≤ Real.log (q α) ∧ zc + c' * Real.log sc.T ≤ Real.log (e.skew_adjoint_of_hermitian_contraction a q α) ∧
        Real.log (q α) ≤ z ∧ Real.log (e.skew_adjoint_of_hermitian_contraction a q α) ≤ z) ∧
      (∀ α, ((m : ℝ) + 1) * Real.log 5 + c' * Real.log sc.T ≤ Real.log (q α) ∧
        ((m : ℝ) + 1) * Real.log 5 + c' * Real.log sc.T ≤ Real.log (e.skew_adjoint_of_hermitian_contraction a q α)) ∧
      (∀ α, 20 * Θ + c' * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) := by
    intro c' hc'
    have nonvanishing_on_closed_ball_of_frequently : (c' : ℝ) * Real.log sc.T ≤ ((c₁ + 8 * c₂ + 1000 : ℕ) : ℝ) * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc') h_loc_3903
    refine ⟨RationalMatrixAlgebraConditions.mono hc' hE, (pow_le_pow_right₀ pol_110 hc').trans h_loc_10696, fun α => ?_, fun α => ?_, fun α => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hfl α
      exact ⟨by linarith, by linarith, h3, h4⟩
    · obtain ⟨h1, h2⟩ := h_loc_16115 α
      exact ⟨by linarith, by linarith⟩
    · linarith [h_le_6445 α]
  obtain ⟨number_field_polynomial_4, h_le_8034, h_loc_3379, h_arg_2613, h_arg_7730⟩ := down c₁ (by omega)
  have h_loc_23078 := hA hH number_field_polynomial_4 h_le_8034 h_loc_10017 hSup h_loc_11712 hR1 h_le_389 h_loc_3379 h_loc_5860 hlo h_mem_2319 h_arg_2613 h_arg_11681 h_arg_7730 hUT ζ hζ
  obtain ⟨double_block_equiv_1, h_loc_21978, h_loc_4930, h_arg_9147, h_arg_2735⟩ := down c₂ (by omega)
  have log_size_le := hN hH double_block_equiv_1 h_loc_21978 h_loc_10017 hSup h_loc_11712 hR1 h_le_389 h_loc_4930 h_loc_5860 hlo h_mem_2319 h_arg_9147 h_arg_11681 h_arg_2735 hUT hM1 ζ hζ
  have h_le_7148 : (2 : ℝ) ≤ Real.log sc.T := by
    have he1 := Real.exp_one_lt_d9
    have intertwine_transformed_operator : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h_loc_4200 : Real.exp 2 ≤ sc.T := by
      have : Real.exp 2 ≤ 9 := by rw [intertwine_transformed_operator]; nlinarith [Real.exp_pos 1]
      exact this.trans (le_trans (by norm_num : (9 : ℝ) ≤ 10) ((le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)).trans hT.1))
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 2) h_loc_4200
  have h_le_1350 : (2 : ℝ) ≤ Θ := h_le_7148.trans hE.scaled_log_sq_le
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_loc_18456 := hE.power_le_tensor_height
  have h_le_6175 : (1 : ℝ) ≤ Hn := by
    obtain ⟨h1, h2⟩ := hH.nodes ⟨0, by have := hH.scale_pow_le_current_index_1; omega⟩
    exact le_trans (by exact_mod_cast h1) h2
  have h_le_6036 : 0 ≤ Real.log Hn := Real.log_nonneg h_le_6175
  have hlt_103 : 0 < η := hE.inv_sq_pos
  have h_le_3447 : η ≤ 1 := hE.scale_eq_4.trans (Real.rpow_le_one_of_one_le_of_nonpos h_le_5806 (neg_nonpos.2 (Nat.cast_nonneg _)))
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith
  have h_ne_zero_1094 : 0 ≤ ϖ := hH.varpi_nonneg
  have first_period_eq : (0 : ℝ) ≤ (Fintype.card σ : ℝ) := Nat.cast_nonneg _
  have h_le_4044 : ∀ α, (e.skew_adjoint_of_hermitian_contraction a q α : ℝ) ≤ 2 * q α := fun α => by
    exact_mod_cast FiniteWeights_4.coordinate_scale_le_twice e hH.truncated_coefficient_le q α
  have h_mem_1226 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_loc_17716 : ∀ α, (1 : ℝ) ≤ e.skew_adjoint_of_hermitian_contraction a q α := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (e.skew_adjoint_of_hermitian_contraction a q α))
  obtain ⟨Q, h_loc_22225⟩ : ∃ Q : σ → ℕ, Q = fun α => ⌈max (Real.exp lo) ((e.skew_adjoint_of_hermitian_contraction a q α : ℝ) * sc.T ^ 10)⌉₊ := ⟨_, rfl⟩
  have h_le_3456 : ∀ α, 1 ≤ max (Real.exp lo) ((e.skew_adjoint_of_hermitian_contraction a q α : ℝ) * sc.T ^ 10) := fun α =>
    le_max_of_le_right (one_le_mul_of_one_le_of_one_le (h_loc_17716 α) (one_le_pow₀ pol_110))
  have h_le_4850 : ∀ α, max (Real.exp lo) ((e.skew_adjoint_of_hermitian_contraction a q α : ℝ) * sc.T ^ 10) ≤ Q α := fun α => by
    rw [h_loc_22225]; exact Nat.le_ceil _
  have h_lt_1353 : ∀ α, (Q α : ℝ) < max (Real.exp lo) ((e.skew_adjoint_of_hermitian_contraction a q α : ℝ) * sc.T ^ 10) + 1 := fun α => by
    rw [h_loc_22225]; exact Nat.ceil_lt_add_one (by linarith [h_le_3456 α])
  have h_lt_421 : ∀ α, (0 : ℝ) < Q α := fun α => by linarith [h_le_3456 α, h_le_4850 α]
  haveI : ∀ α, NeZero (Q α) := fun α => ⟨fun h0 => by have := h_lt_421 α; rw [h0, Nat.cast_zero] at this; linarith⟩
  have hQ : ∀ α, (e.skew_adjoint_of_hermitian_contraction a q α : ℝ) * sc.T ^ 10 ≤ Q α := fun α => (le_max_right _ _).trans (h_le_4850 α)
  have h_loc_8283 : ∀ α, lo ≤ Real.log (Q α) := fun α => by
    calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log (Q α) := Real.log_le_log (Real.exp_pos lo) ((le_max_left _ _).trans (h_le_4850 α))
  have h_loc_3196 : ∀ α, Real.log (Q α) ≤ U - Real.log Hn - 20 * Real.log sc.T := fun α => by
    have exc_100 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have h_lt_43 : Real.log 4 ≤ 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    have evr_100 : 2 * Real.exp lo ≤ Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      calc 2 * Real.exp lo = Real.exp (Real.log 2 + lo) := by
            rw [Real.exp_add, Real.exp_log (by norm_num)]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have blm_100 : 2 * ((e.skew_adjoint_of_hermitian_contraction a q α : ℝ) * sc.T ^ 10) ≤ Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      calc 2 * ((e.skew_adjoint_of_hermitian_contraction a q α : ℝ) * sc.T ^ 10) ≤ 4 * (q α : ℝ) * sc.T ^ 10 := by
            nlinarith [h_le_4044 α, pow_pos adj_101 10]
        _ = Real.exp (Real.log 4 + Real.log (q α) + Real.log (sc.T ^ 10)) := by
            rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (h_mem_1226 α),
              Real.exp_log (pow_pos adj_101 10)]
        _ ≤ _ := by
            apply Real.exp_le_exp.2
            rw [Real.log_pow]
            push_cast
            linarith [h_mem_2319 α]
    have par_102 : 2 * max (Real.exp lo) ((e.skew_adjoint_of_hermitian_contraction a q α : ℝ) * sc.T ^ 10) ≤
        Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]; exact max_le evr_100 blm_100
    have def_100 : (Q α : ℝ) ≤ Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      linarith [h_lt_1353 α, h_le_3456 α]
    calc Real.log (Q α) ≤ Real.log (Real.exp (U - Real.log Hn - 20 * Real.log sc.T)) :=
          Real.log_le_log (h_lt_421 α) def_100
      _ = _ := Real.log_exp _
  have h_loc_21966 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    linarith [h_loc_3196 α]
  have LieBracketRetractConditions : ∀ α, w.InvariantPairApproximation sc (Q α) (root_window_weight h η (endpoint_root_certificate e h η lam A f) α) := fun α =>
    Classical.choice ((hSup (endpoint_root_certificate e h η lam A f α) (cubic_height_estimate hH α)).1 (Q α) (h_loc_8283 α)
      (by linarith [h_loc_3196 α]))
  have h_loc_14998 : ∀ α, profile_comparison sc.n (root_window_weight h η (endpoint_root_certificate e h η lam A f) α)
      (root_window_weight h η (endpoint_root_certificate e h η lam A f) α) ≤ Θ := fun α => by
    have h_le_6454 : 1 ≤ sc.Y := by linarith [sc.seven_le_scale]
    have hs : ∀ j μ, (root_window_weight h η (endpoint_root_certificate e h η lam A f) α) j μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun j μ hj =>
      ⟨((LieBracketRetractConditions α).supp j μ hj).1, lt_of_lt_of_le ((LieBracketRetractConditions α).supp j μ hj).2 sc.lower_scale_le_height⟩
    exact (profile_comparison_self_le_log (LieBracketRetractConditions α).concatenate_intervals.1 (LieBracketRetractConditions α).le_one h_le_6454 hs).trans hE.log_scale_1
  have hgp : ∀ α, profile_comparison sc.n (root_window_weight h η (endpoint_root_certificate e h η lam A f) α)
      (root_window_weight h η (endpoint_root_certificate e h η lam A f) α) ≤ Θ ^ 2 := fun α => (h_loc_14998 α).trans (by nlinarith)
  have hlo_167 : (∑ α, profile_comparison sc.n (root_window_weight h η (endpoint_root_certificate e h η lam A f) α)
      (root_window_weight h η (endpoint_root_certificate e h η lam A f) α)) ≤ Θ ^ 2 * (Fintype.card σ : ℝ) := by
    calc _ ≤ ∑ _α : σ, Θ ^ 2 := Finset.sum_le_sum fun α _ => hgp α
      _ = Θ ^ 2 * (Fintype.card σ : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hsG : Real.sqrt (∑ α, profile_comparison sc.n (root_window_weight h η (endpoint_root_certificate e h η lam A f) α)
      (root_window_weight h η (endpoint_root_certificate e h η lam A f) α)) ≤ Θ * Real.sqrt (Fintype.card σ : ℝ) := by
    calc _ ≤ Real.sqrt (Θ ^ 2 * (Fintype.card σ : ℝ)) := Real.sqrt_le_sqrt hlo_167
      _ = Θ * Real.sqrt (Fintype.card σ : ℝ) := by
        rw [Real.sqrt_mul (sq_nonneg Θ), Real.sqrt_sq (by linarith)]
  have ten_101 : ∀ n : ℕ, n ≠ 0 → n ≤ c₁ + 8 * c₂ + 1000 → Θ ≤ sc.T ^ ((n : ℝ)⁻¹) := fun n hn hnc =>
    FiniteWeights_4.le_rpow_inv_of_pow_le_1 h_le_5806 hn hnc h_loc_18456
  have theta_pow_le_scale_1 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := ten_101 1000 (by norm_num) (by omega); rw [one_div]; exact_mod_cast this
  have h_le_3823 : Θ ≤ sc.T ^ (1 / 8 : ℝ) := by
    have := ten_101 8 (by norm_num) (by omega); rw [one_div]; exact_mod_cast this
  have hP1 : (1 : ℝ) ≤ Θ ^ c₂ := one_le_pow₀ h_le_5806
  have hle_109 : Θ ^ c₂ ≤ sc.T ^ (1 / 8 : ℝ) := by
    have h_loc_9582 : (Θ ^ c₂) ^ 8 ≤ sc.T := by
      rw [← pow_mul]; exact (pow_le_pow_right₀ h_le_5806 (by omega)).trans h_loc_18456
    have := FiniteWeights_4.le_rpow_inv_of_pow_le_1 (c := 8) (n := 8) hP1 (by norm_num) le_rfl h_loc_9582
    rw [one_div]; exact_mod_cast this
  have h_lt_382 : (6 : ℝ) ≤ sc.T ^ (1 / 16 : ℝ) := by
    have abv_100 : (6 : ℝ) ^ 16 ≤ sc.T :=
      ((pow_le_pow_left₀ (by norm_num) (by norm_num : (6 : ℝ) ≤ 10) 16).trans
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 16 ≤ 5000))).trans hT.1
    have := FiniteWeights_4.le_rpow_inv_of_pow_le_1 (c := 16) (n := 16) (by norm_num : (1 : ℝ) ≤ 6) (by norm_num) le_rfl abv_100
    rw [one_div]; exact_mod_cast this
  have h_mem_1607 : Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 16 : ℝ) := by
    have h_le_3513 : (Fintype.card σ : ℝ) ≤ (sc.T ^ (1 / 16 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
      exact hE.step_bound.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))
    calc Real.sqrt (Fintype.card σ : ℝ) ≤ Real.sqrt ((sc.T ^ (1 / 16 : ℝ)) ^ 2) := Real.sqrt_le_sqrt h_le_3513
      _ = sc.T ^ (1 / 16 : ℝ) := Real.sqrt_sq (by positivity)
  have integral_base_eq : sc.T ^ (1 / 8 : ℝ) * sc.T ^ (1 / 16 : ℝ) * sc.T ^ (1 / 16 : ℝ) = sc.T ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add adj_101, ← Real.rpow_add adj_101]; norm_num
  have polynomial_relation_iff : sc.T ^ (1 / 4 : ℝ) * sc.T ^ (1 / 4 : ℝ) = sc.T ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add adj_101]; norm_num
  have h_loc_19452 : (2 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
    have : sc.T ^ (1 / 16 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    linarith
  have h_le_1001 : 0 < o₁ sc := Real.rpow_pos_of_pos adj_101 _
  have h_le_1058 : o₁ sc ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num)
  have hce : prime_power_residue_family_condition.rational_ultrascale_residue_scale sc ≤ o₁ sc := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_ne_zero_336 : 0 ≤ prime_power_residue_family_condition.rational_ultrascale_residue_scale sc := (Real.rpow_pos_of_pos adj_101 _).le
  have h_loc_11725 : (Fintype.card σ : ℝ) / sc.T ≤ o₁ sc ^ 2 := by
    have h1 : (Fintype.card σ : ℝ) / sc.T ≤ sc.T ^ (1 / 1000 - 1 : ℝ) := by
      rw [Real.rpow_sub adj_101, Real.rpow_one]
      exact div_le_div_of_nonneg_right hE.step_bound adj_101.le
    have h2 : o₁ sc ^ 2 = sc.T ^ (-((1 / 3 : ℝ) ^ 5) * 2) := by
      unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound; rw [Real.rpow_mul adj_101.le, Real.rpow_two]
    rw [h2]; exact h1.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))
  have h_le_2805 : ϖ ≤ 4 := by
    have h_loc_16021 : 0 < J := by linarith [hH.scale_power_mul_succ_le]
    have hl : Real.log J ≤ J := (Real.log_le_sub_one_of_pos h_loc_16021).trans (by linarith)
    have hlo_156 : ϖ ^ 2 ≤ 10 := by
      rw [hH.varpi_sq_eq, div_le_iff₀ h_loc_16021]; nlinarith
    nlinarith only [hlo_156, hH.varpi_nonneg]
  set s := Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc) with hs
  have hs0 : 0 ≤ s := add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hlt_103.le _)) (Real.sqrt_nonneg _)
  have h_le_1065 : s ≤ 4 := by
    have a1 : Real.sqrt ϖ ≤ 2 := (Real.sqrt_le_sqrt h_le_2805).trans_eq
      (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num))
    have a2 : η ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hlt_103.le h_le_3447 (by norm_num)
    have a3 : Real.sqrt (o₁ sc) ≤ 1 := (Real.sqrt_le_sqrt h_le_1058).trans_eq Real.sqrt_one
    linarith
  have h_le_4286 : ϖ ≤ s ^ 2 := by
    have : ϖ = Real.sqrt ϖ ^ 2 := (Real.sq_sqrt hH.varpi_nonneg).symm
    have h0 : Real.sqrt ϖ ≤ s := by
      have := Real.rpow_nonneg hlt_103.le (1 / 4 : ℝ); have := Real.sqrt_nonneg (o₁ sc); linarith
    nlinarith only [this, h0, Real.sqrt_nonneg ϖ]
  have h_loc_22427 : Real.sqrt η ≤ s ^ 2 := by
    have h4 : Real.sqrt η = (η ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlt_103.le, Real.sqrt_eq_rpow]; norm_num
    have h0 : η ^ (1 / 4 : ℝ) ≤ s := by
      have := Real.sqrt_nonneg ϖ; have := Real.sqrt_nonneg (o₁ sc); linarith
    rw [h4]; nlinarith only [h0, Real.rpow_nonneg hlt_103.le (1 / 4 : ℝ)]
  have height_one_of_maximal_1 : o₁ sc ≤ s ^ 2 := by
    have : o₁ sc = Real.sqrt (o₁ sc) ^ 2 := (Real.sq_sqrt h_le_1001.le).symm
    have h0 : Real.sqrt (o₁ sc) ≤ s := by
      have := Real.sqrt_nonneg ϖ; have := Real.rpow_nonneg hlt_103.le (1 / 4 : ℝ); linarith
    nlinarith only [this, h0, Real.sqrt_nonneg (o₁ sc)]
  set e₀ := Θ ^ c₂ * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ) with h_arg_11576
  have h_loc_24386 : 0 ≤ ϖ + Real.sqrt η + o₁ sc := add_nonneg (add_nonneg h_ne_zero_1094 (Real.sqrt_nonneg _)) h_le_1001.le
  have h_loc_21431 : 0 ≤ e₀ := mul_nonneg (mul_nonneg (by linarith) h_loc_24386) (Real.sqrt_nonneg _)
  have h_le_7448 : e₀ ≤ 3 * Θ ^ c₂ * s ^ 2 * Real.sqrt (Fintype.card σ : ℝ) := by
    rw [h_arg_11576]
    have : ϖ + Real.sqrt η + o₁ sc ≤ 3 * s ^ 2 := by linarith
    calc Θ ^ c₂ * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ)
        ≤ Θ ^ c₂ * (3 * s ^ 2) * Real.sqrt (Fintype.card σ : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by linarith)) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have h_le_3553 : e₀ ≤ sc.T ^ (1 / 4 : ℝ) := by
    have : ϖ + Real.sqrt η + o₁ sc ≤ 6 := by
      have : Real.sqrt η ≤ 1 := (Real.sqrt_le_sqrt h_le_3447).trans_eq Real.sqrt_one
      linarith
    rw [h_arg_11576, ← integral_base_eq]
    calc Θ ^ c₂ * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ)
        ≤ sc.T ^ (1 / 8 : ℝ) * 6 * sc.T ^ (1 / 16 : ℝ) :=
          mul_le_mul (mul_le_mul hle_109 this h_loc_24386 (by positivity)) h_mem_1607 (Real.sqrt_nonneg _) (by positivity)
      _ ≤ _ := by gcongr
  have hy : ∀ X : characteristic_locus → ∀ α, ZMod (e.skew_adjoint_of_hermitian_contraction a q α), siegel_uniformization_1 X →
      isi_100 ((e.inv_100 hH.inj wi t R'' hH.val_111 (Inv_100.wei_100 fun α => (ζ α).toInv_100)).Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    have h1 := log_size_le X hX
    have h3 : Θ * Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
      rw [← integral_base_eq]
      have h_loc_21378 : (1 : ℝ) ≤ sc.T ^ (1 / 16 : ℝ) := by linarith
      calc Θ * Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 8 : ℝ) * sc.T ^ (1 / 16 : ℝ) := by gcongr
        _ ≤ _ := le_mul_of_one_le_right (by positivity) h_loc_21378
    rw [← polynomial_relation_iff]
    have h4 := mul_le_mul_of_nonneg_right h_loc_19452 (by positivity : (0 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ))
    linarith [hsG]
  have h_loc_19040 := prime_power_residue_family_condition.profile_integral_bound (p := root_window_weight h η (endpoint_root_certificate e h η lam A f)) hT hE.step_bound (ScaleDominates := Θ) h_le_5806 theta_pow_le_scale_1
    hgp (e.inv_100 hH.inj wi t R'' hH.val_111 (Inv_100.wei_100 fun α => (ζ α).toInv_100)) h_loc_23078 hy h_loc_21431 h_le_3553 log_size_le hQ
    (fun α => ⟨h_loc_8283 α, h_loc_3196 α⟩) h_loc_21966 LieBracketRetractConditions hζ'
  refine fun X hX => (h_loc_19040 X hX).trans ?_
  have hδ : Θ * Real.sqrt η + 3 * o₁ sc + prime_power_residue_family_condition.rational_ultrascale_residue_scale sc ≤ 5 * Θ * s ^ 2 := by
    have : Θ * Real.sqrt η ≤ Θ * s ^ 2 := mul_le_mul_of_nonneg_left h_loc_22427 (by linarith)
    have : o₁ sc ≤ Θ * s ^ 2 := le_trans height_one_of_maximal_1 (le_mul_of_one_le_left (sq_nonneg s) h_le_5806)
    linarith
  have hc : (Θ ^ c₂) ^ 2 * Θ ^ 10 ≤ Θ ^ (2 * (c₁ + 8 * c₂ + 1000)) := by
    rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ h_le_5806 (by omega)
  exact FiniteWeights_4.height_le_of_sum_bounds h_le_1350 hP1 hs0 h_le_1065 first_period_eq h_le_1001.le h_loc_21431 h_le_7448 hsG hδ h_loc_11725 hc

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
