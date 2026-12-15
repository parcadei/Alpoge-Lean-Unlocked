module

public import P.CubicSplittingHeightData_M17872
public import P.LocalExponentSumSubCorrection_M52190
public import P.RationalMatrixAlgebraConditions_M91135
public import P.SeparatedScaleBounds_M23067
public import P.SquareCornerBoundsTrans_M18459
public import P.NegMulErrorFourLeFive_M16643
public import P.AdmissibleTruncatedSub_M58539
public import P.CubicHeightEstimate_M12678
public import P.ResidueConditionMono_M52460

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

section Aux

variable {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]

theorem h_arg_10172.modulus_comparable_double {e : endpoint_order_condition Pl h_arg_11590 σ} {q : σ → ℕ} (hq : ∀ α, ∃ j : ℕ, q α = 2 ^ j) (α : σ)
    (eva_108 : e.skew_adjoint_of_hermitian_contraction 2 q α ≠ 0) :
    (∃ j : ℕ, e.skew_adjoint_of_hermitian_contraction 2 q α = 2 ^ j) ∧ e.skew_adjoint_of_hermitian_contraction 2 q α ≤ 2 * q α ∧ q α ≤ 2 * e.skew_adjoint_of_hermitian_contraction 2 q α := by
  obtain ⟨j, hj⟩ := hq α
  unfold endpoint_order_condition.skew_adjoint_of_hermitian_contraction at eva_108 ⊢
  rcases hs : e.symm α with ⟨π, i⟩ | x
  · simp only [hs] at eva_108 ⊢
    split_ifs at eva_108 ⊢ with hi
    · exact ⟨⟨j + 1, by rw [hj, pow_succ, mul_comm]⟩, le_rfl, by omega⟩
    · rcases j with _ | j
      · simp [hj] at eva_108
      · refine ⟨⟨j, by rw [hj, pow_succ, Nat.mul_div_cancel _ two_pos]⟩, by omega, ?_⟩
        rw [hj, pow_succ, Nat.mul_div_cancel _ two_pos]
        exact le_of_eq (mul_comm _ _)
  · simp only [hs] at eva_108 ⊢
    exact ⟨⟨j, hj⟩, by omega, by omega⟩

end Aux

def galois_measure_property (hS : com_125.galois_field_measure_condition) : Prop :=
  ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : endpoint_order_condition Pl h_arg_11590 σ} {f : σ → ℤ → ℕ} {A θ : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction 2 q α)] {D R o ε S S₁ hle_112 : ℝ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : CubicSplittingHeightData sc h η m k₀ k₁ e f A q 2 ν Hn J ϖ lam t),
    RationalMatrixAlgebraConditions c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → 2 * h / lam ≤ θ → θ ≤ 1 / 8 →
    0 ≤ zc → (∀ α, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) →
    (∀ α, Real.log (e.skew_adjoint_of_hermitian_contraction 2 q α) ≤ z) →
    1 ≤ z → (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (m : ℝ) ≤ Θ → z ≤ Θ → R / Real.sqrt (Fintype.card σ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    FiniteIndexData.SeparatedScaleBounds S S₁ hle_112 → hle_112 ≤ (sc.T)⁻¹ → R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → 0 ≤ D →
    D + endpoint_scale_bound sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 200 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 10 → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (∀ α, Real.log (q α) + Real.log Hn + 70 * Real.log sc.T ≤ U) → lo + (c + 60) * Real.log sc.T + Real.log Hn ≤ U → zc ≤ lo →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 → Real.log S₁ ≤ Θ →
    1 ≤ Fintype.card σ → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.skew_adjoint_of_hermitian_contraction 2 q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    ∀ s : RationalBoxApproximation w sc h η (root_certificate_family A f) q D R o ε,
      ∃ (wi : ℤ) (R' : ℕ) (q'' : σ → ℕ) (_ : ∀ α, NeZero (q'' α)), ParametricSpecializationBounds 2 ν Hn wi ∧
        ∃ s' : RationalBoxApproximation w sc h η (root_certificate_family (A - 2 * θ) f) (e.skew_adjoint_of_hermitian_contraction 2 q)
            (D + endpoint_scale_bound sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 200 * S₁ ^ 6 * Real.log S)
            (R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o + 100 * hle_112 + 30 / t)
            (ε + Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc),
          s'.y = square_corner_bounds_lift (A - 2 * θ) q'' (global_bound_of_projective_image θ (e.inv_100 hH.inj wi t R' hH.val_111 s.y)) ∧
          ∀ δ : ℝ, prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (root_certificate_family A f)) s.y lo U δ →
            prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (root_certificate_family (A - 2 * θ) f)) s'.y lo
              (U - Real.log Hn - 50 * Real.log sc.T) (δ + 100 * o + 5 * o₁ sc + 100 / t + Θ * Real.sqrt η)

theorem pair_step_of_loc (hS : com_125.galois_field_measure_condition) : galois_measure_property hS := by
  obtain ⟨cS, hSt⟩ := finite_endpoint_reduction hS
  obtain ⟨tot_100, h_loc_2340⟩ := exists_uniform_residue_exponent_1
  obtain ⟨scaled_observable_family, h_arg_12020⟩ := enumeration_certificate_error_bound
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = cS + tot_100 + scaled_observable_family + 30 := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_arg_11590 _ _ _ _ e f A θ q _ _ D R o ε S S₁ hle_112 k ν Hn J ϖ lam t hH
    hE h_loc_10696 hSup hθ h_loc_8042 bounded_integral_weighted_coeff hfl hqz h_arg_5893 hz h_loc_10208 h_loc_10017 h_arg_13508 h_loc_5105 h_arg_11523 h_loc_4634 hδr h_le_7346 h_le_1106 hD h_mem_2232 h_le_1001 ho hε0 congruent_one_pow
    h_arg_524 hlo h_loc_6987 hUT hG h_arg_8680 hσ h_loc_9783 h_loc_16115 h_arg_11681 h_le_8758 s
  have h_mem_621 : cS ≤ c := by omega
  have hT := hE.exists_small_power_specialization.1
  have hlo_156 : (10 : ℝ) ≤ sc.T := (le_self_pow₀ (by norm_num) (by norm_num)).trans hT
  clear hT
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_18580 : (0 : ℝ) < sc.T := by linarith
  have h_lt_325 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have hL2 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  have exc_100 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_loc_15926 : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_lt_325
  have h_le_5806 : 1 ≤ Θ := hz.trans h_arg_13508
  have h_loc_18206 : (cS : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h_mem_621) h_lt_325
  have h_loc_5617 : (1 : ℝ) ≤ Hn := by
    have hk : 0 < k := by have := hH.scale_pow_le_current_index_1; omega
    obtain ⟨h1, h2⟩ := hH.nodes ⟨0, hk⟩
    have h_loc_21736 : (1 : ℝ) ≤ (ν ⟨0, hk⟩ : ℝ) := by exact_mod_cast h1
    linarith
  have h_le_26 : 0 ≤ Real.log Hn := Real.log_nonneg h_loc_5617
  have hS1 : (1 : ℝ) ≤ S := by linarith [h_loc_4634.bound_refl]
  have h_loc_12881 : (1 : ℝ) ≤ S₁ := by linarith [h_loc_4634.power_lower_bound]
  have h_mem_1551 : 0 ≤ Real.log S := Real.log_nonneg hS1
  have h_le_7489 : 0 ≤ Real.log S₁ := Real.log_nonneg h_loc_12881
  have analytic_condition_12 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) h_mem_1551
  have hsq : 0 ≤ Real.sqrt (Fintype.card σ * z) * Real.log S₁ := mul_nonneg (Real.sqrt_nonneg _) h_le_7489
  have prime_bound_le : 0 ≤ hle_112 := (one_div_pos.mpr (by linarith)).le.trans h_loc_4634.inv_scale_le
  have h_loc_15749 : 10 / (t : ℝ) ≤ 30 / t := div_le_div_of_nonneg_right (by norm_num) (NNReal.coe_nonneg t)
  have log_height_linear_family : 0 ≤ h := le_trans (NNReal.coe_nonneg t) hH.le_of_maximal_lie_bound
  have h_le_6593 : 0 ≤ lam := by linarith [hH.scale_product_le_lambda]
  have hlc : endpoint_scale_bound sc h η m k₀ k₁ e f A 2 k cS Θ lam ε ϖ t ≤ endpoint_scale_bound sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t :=
    weighted_estimate_mono h_mem_621 h_le_5806 h_le_6593 hε0 hH.varpi_nonneg log_height_linear_family
  have h_loc_18456 : Θ ^ cS ≤ Θ ^ c := pow_le_pow_right₀ h_le_5806 h_mem_621
  have h_loc_5332 : (tot_100 : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show tot_100 ≤ c by omega)) h_lt_325
  have h_loc_13011 : (scaled_observable_family : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show scaled_observable_family ≤ c by omega)) h_lt_325
  have h_loc_17688 : Θ ^ cS * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) ≤
      Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) :=
    mul_le_mul_of_nonneg_right h_loc_18456
      (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hH.inv_sq_pos.le _)) (Real.sqrt_nonneg _))
  have hab := small_error_le_tolerance hE.exists_small_power_specialization hδr
  have h_mem_1226 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_loc_17716 : ∀ α, (0 : ℝ) < e.skew_adjoint_of_hermitian_contraction 2 q α := fun α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (e.skew_adjoint_of_hermitian_contraction 2 q α))
  have hqa : ∀ α, Real.log (e.skew_adjoint_of_hermitian_contraction 2 q α) ≤ Real.log (q α) + Real.log 2 ∧
      Real.log (q α) ≤ Real.log (e.skew_adjoint_of_hermitian_contraction 2 q α) + Real.log 2 := by
    intro α
    obtain ⟨-, h1, h2⟩ := h_arg_10172.modulus_comparable_double hH.primrec_two_pow_1 α (NeZero.ne (e.skew_adjoint_of_hermitian_contraction 2 q α))
    have h_loc_21736 : ((e.skew_adjoint_of_hermitian_contraction 2 q α : ℕ) : ℝ) ≤ 2 * q α := by exact_mod_cast h1
    have h2' : ((q α : ℕ) : ℝ) ≤ 2 * e.skew_adjoint_of_hermitian_contraction 2 q α := by exact_mod_cast h2
    have a1 := Real.log_le_log (h_loc_17716 α) h_loc_21736
    have a2 := Real.log_le_log (h_mem_1226 α) h2'
    rw [Real.log_mul (by norm_num) (h_mem_1226 α).ne'] at a1
    rw [Real.log_mul (by norm_num) (h_loc_17716 α).ne'] at a2
    constructor <;> linarith
  have h_loc_11972 : ∀ n : ℕ, n + 20 ≤ c → ∀ α, ∃ d : ℕ, d ∣ e.skew_adjoint_of_hermitian_contraction 2 q α ∧ NeZero d ∧
      (d : ℝ) * sc.T ^ n ≤ e.skew_adjoint_of_hermitian_contraction 2 q α ∧ (e.skew_adjoint_of_hermitian_contraction 2 q α : ℝ) ≤ 2 * sc.T ^ n * d ∧ zc ≤ Real.log d := by
    intro n hn α
    have hnc : ((n : ℝ) + 20) * Real.log sc.T ≤ c * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h_lt_325
    have h5 : 0 ≤ ((m : ℝ) + 1) * Real.log 5 := mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    have hY : (1 : ℝ) ≤ sc.T ^ n := one_le_pow₀ pol_110
    have h_loc_5409 : sc.T ^ n ≤ (e.skew_adjoint_of_hermitian_contraction 2 q α : ℝ) := by
      rw [← Real.log_le_log_iff (pow_pos h_loc_18580 n) (h_loc_17716 α), Real.log_pow]
      linarith [(h_loc_16115 α).2]
    obtain ⟨p2, -, -⟩ := h_arg_10172.modulus_comparable_double hH.primrec_two_pow_1 α (NeZero.ne (e.skew_adjoint_of_hermitian_contraction 2 q α))
    obtain ⟨d, hd, ⟨i, hi⟩, h1, h2⟩ := exists_dyadic_divisor p2 hY h_loc_5409
    have h_loc_9470 : (0 : ℝ) < d := by rw [hi]; positivity
    refine ⟨d, hd, ⟨by rw [hi]; positivity⟩, by rw [mul_comm]; exact h1, h2, ?_⟩
    have a := Real.log_le_log (h_loc_17716 α) h2
    rw [Real.log_mul (mul_pos two_pos (pow_pos h_loc_18580 n)).ne' h_loc_9470.ne',
      Real.log_mul two_ne_zero (pow_pos h_loc_18580 n).ne', Real.log_pow] at a
    linarith [(hqa α).2, hfl α]
  choose eva_104 h_arg_3625 h_ne_zero_273 h_arg_14648 h_arg_5164 h_arg_6097 using h_loc_11972 tot_100 (by omega)
  choose definable_formula_exists_arrays h_loc_24649 h_ne_zero_423 h_le_5244 h_arg_14731 h_arg_1978 using h_loc_11972 4 (by omega)
  have h_loc_17106 : RationalMatrixAlgebraConditions cS Θ sc h η (Fintype.card σ) := RationalMatrixAlgebraConditions.mono h_mem_621 hE
  have h_le_1822 : sc.T ^ cS ≤ (t : ℝ) := (pow_le_pow_right₀ pol_110 h_mem_621).trans h_loc_10696
  have h_loc_17749 : ∀ α, zc + (cS : ℝ) * Real.log sc.T + Real.log 2 ≤ Real.log (q α) := fun α => by
    linarith [hfl α]
  have h_le_8192 : R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ / 2 := by linarith
  have h_le_330 : D + endpoint_scale_bound sc h η m k₀ k₁ e f A 2 k cS Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S ≤
      S / 10 ^ 10 := by linarith
  have h_le_7200 : lo + 60 * Real.log sc.T + Real.log Hn ≤ U := by linarith
  have h_le_657 : ∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U := fun α => by linarith [h_arg_524 α]
  have h_le_8578 : R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 := by linarith
  have h_loc_12693 : (k : ℝ) * Θ ^ cS * ϖ ≤ 1 := by
    have : (k : ℝ) * Θ ^ cS * ϖ ≤ (k : ℝ) * Θ ^ c * ϖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_loc_18456 (by positivity)) hH.varpi_nonneg
    linarith
  have h_loc_2415 : ∀ α, ((m : ℝ) + 1) * Real.log 5 + cS * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + cS * Real.log sc.T ≤ Real.log (e.skew_adjoint_of_hermitian_contraction 2 q α) :=
    fun α => ⟨by linarith [(h_loc_16115 α).1], by linarith [(h_loc_16115 α).2]⟩
  have h_le_7117 : ∀ α, 20 * Θ + cS * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn := fun α => by
    linarith [h_le_8758 α]
  obtain ⟨wi, R', h_loc_11712, -, -, s₁, hy1, hA1⟩ := hSt hH h_loc_17106 h_le_1822 hSup h_loc_17749 h_arg_5893 hqz hz h_loc_10208 h_loc_10017 h_arg_13508 h_loc_5105
    h_arg_11523 h_loc_4634 hδr h_le_8192 h_le_1106 hD h_le_330 h_le_1001 ho hε0 congruent_one_pow h_le_657 h_le_7200 hUT h_le_8578 h_arg_8680 hσ h_loc_12693 h_loc_2415 h_arg_11681 h_le_7117 s
  have hUle : U - Real.log Hn - 20 * Real.log sc.T + 30 * Real.log sc.T ≤ U + 30 * Real.log sc.T := by
    linarith
  obtain ⟨s₂, hy2, hA2⟩ := h_loc_2340 (U := U - Real.log Hn - 20 * Real.log sc.T) (P := endpoint_root_certificate e h η lam A f)
    θ eva_104 hE.exists_small_power_specialization (RationalMatrixAlgebraConditions.mono (by omega) hE).linear_count_le_log_cube (finite_ball_condition.mono hUle hSup) (cubic_height_estimate hH)
    (fun α => by linarith [(hqa α).2, hfl α]) h_arg_5893 hz h_loc_10208 h_loc_4634 (by linarith) h_le_1106 (by linarith)
    (fun α => by linarith [(hqa α).1, h_arg_524 α]) (by linarith) h_loc_6987 (by linarith)
    (by have h_loc_9582 : (θ : ℝ) ≤ 1 / 8 := by exact_mod_cast h_loc_8042
        exact_mod_cast (show (θ : ℝ) ≤ 1      by linarith))
    (fun α => ⟨h_arg_3625 α, h_arg_14648 α, h_arg_6097 α⟩) hσ bounded_integral_weighted_coeff s₁
  have h_le_3989 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.le_auxiliary_bound
  have h_le_2273 : (θ : ℝ) ≤ 1 / 8 := by exact_mod_cast h_loc_8042
  have h_le_5578 : 2 * θ ≤ A := by
    have h_le_4404 : ((2 * θ : ℝ≥0) : ℝ) ≤ (A : ℝ) := by push_cast; linarith
    exact_mod_cast h_le_4404
  have h_loc_21124 : (sc.T)⁻¹ ≤ 1 / 4 := by
    calc (sc.T)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 1 / 4 := by norm_num
  have h_le_7890 : (sc.T)⁻¹ ≤ ((A - 2 * θ : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_sub h_le_5578]; push_cast; linarith
  have h_le_7800 : A - 2 * θ ≤ 1 := tsub_le_self.trans hH.generated_subring_le
  have h_le_7523 : ∀ α, (2 * sc.T ^ 4 * definable_formula_exists_arrays α : ℝ) ≤ 2 * sc.T ^ 10 * definable_formula_exists_arrays α := fun α =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num))
      (by norm_num)) (Nat.cast_nonneg _)
  obtain ⟨s₃, h_loc_18248, complex_derivative_eq⟩ := h_arg_12020 (U := U - Real.log Hn - 20 * Real.log sc.T - 10 * Real.log sc.T)
    (P := scale_root_certificates θ (endpoint_root_certificate e h η lam A f)) (A - 2 * θ) definable_formula_exists_arrays
    hE.exists_small_power_specialization (RationalMatrixAlgebraConditions.mono (by omega) hE).linear_count_le_log_cube (finite_ball_condition.mono (by linarith) hSup)
    (fun α => affine_relations_scale θ (cubic_height_estimate hH) α)
    (fun α => by linarith [(hqa α).2, hfl α]) h_arg_5893 hz h_loc_10208 h_loc_4634 (by linarith) h_le_1106 (by linarith)
    (fun α => by linarith [(hqa α).1, h_arg_524 α]) (by linarith) h_loc_6987 (by linarith)
    h_le_7890 h_le_7800 h_loc_24649 (fun α => ⟨h_le_5244 α, (h_arg_14731 α).trans (h_le_7523 α)⟩) h_arg_1978 hσ (by linarith) s₂
  have h_loc_9550 := cubic_splitting_height_estimate_1 hH hθ h_le_5578
  obtain ⟨s₄, h_le_1393⟩ := RationalBoxApproximation.exists_box_approximation_of_eq h_loc_9550 s₃
  obtain ⟨s₅, h_loc_5651⟩ := RationalBoxApproximation.mono
    (D' := D + endpoint_scale_bound sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 200 * S₁ ^ 6 * Real.log S)
    (R' := R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o' := o + 100 * hle_112 + 30 / t)
    (ε' := ε + Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc)
    (by linarith) (by linarith) (by linarith) (by linarith) s₄
  refine ⟨wi, R', definable_formula_exists_arrays, h_ne_zero_423, h_loc_11712, s₅, ?_, ?_⟩
  · rw [h_loc_5651, h_le_1393, h_loc_18248, hy2, hy1]
  · intro δ hδ
    have a3 := complex_derivative_eq _ (hA2 _ (hA1 δ hδ))
    rw [h_loc_5651, h_le_1393]
    generalize s₃.y = Y at a3 ⊢
    rw [h_loc_9550] at a3
    exact residue_condition_mono (by linarith) (by linarith) a3

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
