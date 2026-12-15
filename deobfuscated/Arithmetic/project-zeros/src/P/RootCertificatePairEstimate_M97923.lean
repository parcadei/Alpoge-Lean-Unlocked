module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.CubicSplittingHeightData_M71756
public import P.SquareCornerBoundsMap_M16091
public import P.InverseScaleErrorBounds_M05341
public import P.UltrascaleProfileEstimate_M07908
public import P.FiniteBallEstimate_M71805

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2.FiniteIndexSet_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

theorem root_certificate_pair_estimate (hH : galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (σ : Type) [Fintype σ]
      (q q₁ q₁' q₂ q₃ : ℕ) (a b : σ → RootEnumerationCertificate) (m r : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em : ℝ),
    CubicSplittingHeightData ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em →
    ∀ (α : σ) (Q : ℕ) [NeZero Q], (q₃ : ℝ) ≤ Q → (Q : ℝ) ≤ q → Nonempty (w.InvariantPairApproximation sc Q ((b α).concatenate_intervals h η)) := by
  refine ⟨0, fun ce _ => ?_⟩
  obtain ⟨cF, hF⟩ := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.ultrascale_profile_estimate hH ce
  refine ⟨cF + 3, fun c hc => ?_⟩
  intro Θ B x w sc h η σ _ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em hy α Q _ h_loc_21546 hQq
  have hS := hy.exists_normal_closure_valuations
  have hst := hy.step
  have pol_110 : 1 ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : 0 < sc.T := by linarith
  have hη : 0 < η := hst.coeff_gap_sub_one
  have complex_coordinates : η ≤ 1 / 50 := by linarith [hst.error_le_inv_two_pow]
  have hh : 0 < h := lt_of_lt_of_le (pow_pos adj_101 c) hS.scale_pow_le_2
  have h_loc_16353 : 1 ≤ h := le_trans (one_le_pow₀ pol_110) hS.scale_pow_le_2
  have h_loc_7722 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_loc_16353 pol_110
  have hΘ : 100 ≤ Θ := hst.ge
  have h_loc_3391 : Θ ^ 3 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega : 3 ≤ c)) hst.pow_le
  have h_loc_14487 : Θ ^ 3 = Θ * (Θ * Θ) := by ring
  have h_le_7972 : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ (by linarith)
  have h_le_7863 : 100 * (Θ * Θ) ≤ Θ * (Θ * Θ) := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have theta_pow_le_scale_1 : Θ ≤ sc.T := by nlinarith
  have matrix_comparison_of_local_data : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hy.initial_index_nonpos
  set k₁ : ℤ := ⌈Real.log 2 / η⌉ with hk₁
  have hb := hy.affine_relations_2 α
  obtain ⟨hsr, h_le_3549, h_mem_1067, -⟩ := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.finite_ball_estimate (b α) hb hh hη complex_coordinates
  set g := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.interval_ball_data hh hη complex_coordinates k₀ k₁ with hg
  have hβ : g.β = h * Real.exp (k₀ * η) := rfl
  have number_field_polynomial_4 : Real.exp (k₀ * η) ≤ 1 := by
    calc Real.exp (k₀ * η) ≤ Real.exp 0 := Real.exp_le_exp.2 (mul_nonpos_of_nonpos_of_nonneg matrix_comparison_of_local_data hη.le)
      _ = 1 := Real.exp_zero
  have h_loc_15010 : 1 ≤ Real.exp (k₀ * η) * Θ := by
    have e1 : Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) = 1 := by
      rw [← Real.exp_add]; simp
    calc (1 : ℝ) = Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) := e1.symm
      _ ≤ Real.exp (k₀ * η) * Θ := mul_le_mul_of_nonneg_left hy.exp_le_pow_mul_exp (Real.exp_pos _).le
  have h_lt_1188 : 0 < g.β := g.beta_condition
  have h_le_8096 : g.β ≤ h := by
    rw [hβ]
    calc h * Real.exp (k₀ * η) ≤ h * 1 := mul_le_mul_of_nonneg_left number_field_polynomial_4 hh.le
      _ = h := mul_one h
  have h_le_4283 : h ≤ g.β * Θ := by
    rw [hβ]
    calc h = h * 1 := (mul_one h).symm
      _ ≤ h * (Real.exp (k₀ * η) * Θ) := mul_le_mul_of_nonneg_left h_loc_15010 hh.le
      _ = h * Real.exp (k₀ * η) * Θ := by ring
  have h_le_7974 : h ≤ sc.T * g.β := by
    calc h ≤ g.β * Θ := h_le_4283
      _ ≤ g.β * sc.T := mul_le_mul_of_nonneg_left theta_pow_le_scale_1 h_lt_1188.le
      _ = sc.T * g.β := mul_comm _ _
  have h_mem_2083 : g.β * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right h_le_8096 adj_101.le
  have h_le_6439 : (g.β * sc.T) ^ cF ≤ (h * sc.T) ^ c :=
    (pow_le_pow_left₀ (by positivity) h_mem_2083 cF).trans (pow_le_pow_right₀ h_loc_7722 (by omega))
  have h_le_6859 : 0 ≤ k₁ := Int.ceil_nonneg (div_nonneg (Real.log_nonneg one_le_two) hη.le)
  have h_le_515 : 0 ≤ k₁ - k₀ := by have := hy.initial_index_nonpos; omega
  have hKr : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by
    have h1 := Int.toNat_of_nonneg h_le_515
    exact_mod_cast h1
  have h_loc_18053 : (k₁ : ℝ) < Real.log 2 / η + 1 := Int.ceil_lt_add_one _
  have exc_100 := Real.log_two_lt_d9
  have h_loc_11107 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_loc_20008 : (k₁ : ℝ) ≤ Θ + 1 := by
    have height_ratio_le : Real.log 2 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      have : Real.log 2 ≤ 1 := by linarith
      nlinarith [inv_pos.2 hη]
    linarith [hst.eta]
  have h_loc_8564 : (k₁ : ℝ) * η ≤ 1 := by
    have h1 := mul_lt_mul_of_pos_right h_loc_18053 hη
    have e : (Real.log 2 / η + 1) * η = Real.log 2 + η := by field_simp
    linarith [hst.error_le_inv_two_pow]
  have h_loc_21423 : -((k₀ : ℝ) * η) ≤ Θ := by
    linarith [Real.add_one_le_exp (-((k₀ : ℝ) * η)), hy.exp_le_pow_mul_exp]
  have h_loc_10656 : -(k₀ : ℝ) ≤ Θ * Θ := by
    have e : -(k₀ : ℝ) = -((k₀ : ℝ) * η) * η⁻¹ := by
      rw [neg_mul, mul_assoc, mul_inv_cancel₀ hη.ne', mul_one]
    rw [e]
    calc -((k₀ : ℝ) * η) * η⁻¹ ≤ Θ * η⁻¹ := mul_le_mul_of_nonneg_right h_loc_21423 (inv_pos.2 hη).le
      _ ≤ Θ * Θ := mul_le_mul_of_nonneg_left hst.eta (by linarith)
  have h_le_363 : ((g.K : ℕ) : ℝ) ≤ sc.T := by
    show (((k₁ - k₀).toNat : ℕ) : ℝ) ≤ sc.T
    rw [hKr]
    linarith
  have h_le_6030 : Real.exp ((g.K : ℕ) * g.η) ≤ sc.T := by
    show Real.exp ((((k₁ - k₀).toNat : ℕ) : ℝ) * η) ≤ sc.T
    rw [hKr, sub_mul, sub_eq_add_neg, Real.exp_add]
    have h1 : Real.exp ((k₁ : ℝ) * η) ≤ 3 := by
      calc Real.exp ((k₁ : ℝ) * η) ≤ Real.exp 1 := Real.exp_le_exp.2 h_loc_8564
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp ((k₁ : ℝ) * η) * Real.exp (-((k₀ : ℝ) * η)) ≤ 3 * Θ :=
          mul_le_mul h1 hy.exp_le_pow_mul_exp (Real.exp_pos _).le (by norm_num)
      _ ≤ sc.T := by linarith
  have h_loc_22088 : sc.T ^ cF ≤ g.β := by
    have h1 : sc.T ^ cF * Θ ≤ g.β * Θ := by
      calc sc.T ^ cF * Θ ≤ sc.T ^ cF * sc.T := mul_le_mul_of_nonneg_left theta_pow_le_scale_1 (by positivity)
        _ = sc.T ^ (cF + 1) := (pow_succ _ _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 (by omega)
        _ ≤ h := hS.scale_pow_le_2
        _ ≤ g.β * Θ := h_le_4283
    exact le_of_mul_le_mul_right h1 (by linarith)
  have hW : AdmissibleScale cF sc g sc.T := by
    refine ⟨h_le_363, h_le_6030, h_loc_22088, h_le_6439.trans hS.lower_scale_ge, h_le_6439.trans hS.bound_trans_eq, hS.valuation_identity, ?_, hS.scale_bounds_1⟩
    intro P hP
    obtain ⟨hl, hr⟩ := hS.thin P hP
    refine ⟨hl, hr.trans ?_⟩
    have : (sc.T ^ c)⁻¹ ≤ (sc.T ^ cF)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega))
    gcongr
  have hτ : g.β⁻¹ ≤ sc.τ := by
    refine le_trans ?_ hS.scale_mul_inv_le_tau
    rw [inv_eq_one_div, div_le_iff₀ h_lt_1188]
    calc (1 : ℝ) = h⁻¹ * h := (inv_mul_cancel₀ hh.ne').symm
      _ ≤ h⁻¹ * (sc.T * g.β) := mul_le_mul_of_nonneg_left h_le_7974 (inv_pos.2 hh).le
      _ = sc.T * h⁻¹ * g.β := by ring
  have hm : r ≤ sc.n := by exact_mod_cast hy.r_le
  have h_loc_7690 : nonnegative_function_family_bound sc.n ((b α).concatenate_intervals h η) :=
    ⟨hsr.1, hsr.2.1, hsr.2.2.1, fun j hj => hsr.2.2.2 j (hm.trans hj)⟩
  have hY : 0 ≤ sc.Y ^ sc.n := by
    obtain ⟨IntegralFieldRealization, h_le_7967⟩ :=
      Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
    have h_le_6472 : sc.lo ≤ sc.Y := ((sc.exists_computable_growth_exponent IntegralFieldRealization h_le_7967).1).trans (sc.exists_computable_growth_exponent IntegralFieldRealization h_le_7967).2
    have hle_130 : 0 ≤ sc.lo := le_trans (by positivity) hS.lower_scale_ge
    exact pow_nonneg (hle_130.trans h_le_6472) _
  have h_loc_13687 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q :=
    (mul_le_mul_of_nonneg_left h_le_6439 hY).trans (hy.scale_product_le_third_modulus.trans h_loc_21546)
  have h_ne_zero_368 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  have h_loc_2990 : Real.log Q ≤ sc.T :=
    ((Real.log_le_log h_ne_zero_368 hQq).trans hy.measure_eq_1).trans theta_pow_le_scale_1
  exact hF w sc g hW (h_le_6439.trans hS.bound_eq_trans) hS.eval_fderiv_eq_sum hτ ((b α).concatenate_intervals h η) Q h_loc_7690 h_mem_1067 h_le_3549 h_loc_13687 h_loc_2990

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2.FiniteIndexSet_1
