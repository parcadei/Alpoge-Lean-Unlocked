module
public import P.ExistsNonnegUniformBound_M14122
public import P.ExistsUniformPrimeThresholds_M88318
public import P.LogTermsLeFractionalPowers_M92873

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.FiniteEntropy_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

namespace PrimeIdealMeasure_1

theorem scale_separation_of_power_bounds {c c' ce : ℕ} {B x h : ℝ} {s : RationalUltrascale} (hs : RationalScaleBounds c B x s h) (hx : 1 ≤ x) (hcc : c' ≤ c)
    (hh : 1 ≤ h) (h0 : 0 < (s.T ^ ce)⁻¹) (h1 : (s.T ^ ce)⁻¹ ≤ 1 / s.T)
    (h2 : s.τ ≤ ((s.T ^ ce)⁻¹ / s.T) ^ 4) (h3 : (s.G / (s.T ^ ce)⁻¹) ^ 20 ≤ s.ω.Λ)
    (h_loc_24018 : s.T * h⁻¹ ≤ s.τ) :
    UltrascalePowerBounds ce c' B x (s.residue_derivation_of_scale_bounds (s.T ^ ce)⁻¹ h0 h1 h2 h3) h := by
  have pol_110 : (1 : ℝ) ≤ s.T := by linarith [s.hundred_le_thirtieth_power]
  have continuous_matrix_eq : (1 : ℝ) ≤ s.G := by linarith [s.hundred_le_thirtieth_power, s.cubic_splitting_bound]
  have h_loc_16353 : (1 : ℝ) ≤ h * s.T := one_le_mul_of_one_le_of_one_le hh pol_110
  have hme_102 : s.T ^ c' ≤ s.T ^ c := pow_le_pow_right₀ pol_110 hcc
  have h_loc_18580 : 0 < s.T ^ c' := by positivity
  exact
    { hundred_le_thirtieth_power := (pow_le_pow_right₀ hx hcc).trans hs.hundred_le_thirtieth_power
      scale_error_le_fourth_pow := hs.scale_error_le_fourth_pow
      prime_estimate_identity := hs.prime_estimate_identity
      scale_pow_le_2 := hme_102.trans hs.scale_pow_le_2
      lower_scale_ge := (pow_le_pow_right₀ h_loc_16353 hcc).trans hs.lower_scale_ge
      bound_trans_eq := (pow_le_pow_right₀ h_loc_16353 hcc).trans hs.bound_trans_eq
      valuation_identity := hs.valuation_identity
      thin := fun P hP => by
        obtain ⟨ha, hb⟩ := hs.thin P hP
        refine ⟨ha, hb.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
        have hinv := inv_anti₀ h_loc_18580 hme_102
        show (1 : ℝ) + (s.T ^ c)⁻¹ ≤ 1 + (s.T ^ c')⁻¹
        linarith
      scale_bounds_1 := hs.scale_bounds_1
      log_scale_le_3 := hs.log_scale_le_3
      bound_eq_trans := (pow_le_pow_right₀ h_loc_16353 hcc).trans hs.bound_eq_trans
      growth_pow_le_lambda := (pow_le_pow_right₀ continuous_matrix_eq hcc).trans hs.growth_pow_le_lambda
      eval_fderiv_eq_sum := rfl
      scale_mul_inv_le_tau := h_loc_24018 }

end PrimeIdealMeasure_1

theorem exists_galois_complexity_constant (hH : galois_field_measure_condition) : ∃ h_arg_12463 : ℕ, ∀ ce : ℕ, h_arg_12463 ≤ ce → ∃ cS c₁ : ℕ,
    ∀ (continuous_dbar_norm_sq_sum block_matrix_complexity_bound K : ℕ), block_matrix_complexity_bound ≤ ce → ∀ (ϑ h₀ a scaled_different_family : ℝ), 0 < ϑ → (K * block_matrix_complexity_bound + 1 : ℝ) ≤ h₀ →
    ∀ differential_coefficient_eval : ℕ, c₁ * (ce + continuous_dbar_norm_sq_sum + block_matrix_complexity_bound + cS + K + ⌈a⌉₊ + ⌈scaled_different_family⌉₊ + ⌈h₀⌉₊ + 1) ≤ differential_coefficient_eval →
    ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h : ℝ), ResidueDerivationData differential_coefficient_eval B x sc h → ∀ k₀ : ℤ, 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
    ∃ sc' : RationalUltrascale, sc'.n = n ∧ sc'.T = sc.T ∧ sc'.Y = sc.Y ∧ sc'.e = (sc.T ^ ce)⁻¹ ∧ prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc' ∧
      (∀ c : ℕ, c ≤ continuous_dbar_norm_sq_sum → UltrascalePowerBounds ce c B x sc' (h * Real.exp (-(k₀ * η)))) ∧
      x ^ differential_coefficient_eval ≤ sc.T ∧ 0 < Real.log sc.Y ∧ Real.log sc.T ≤ Real.log sc.Y ∧ Real.log sc.Y ≤ B * Real.log x ∧
      (∀ c : ℕ, c ≤ block_matrix_complexity_bound → ∀ Θ : ℝ, (n : ℝ) ^ 4 ≤ Θ → Θ ≤ x ^ K → ∀ M : ℕ, (M : ℝ) ≤ x ^ scaled_different_family →
        RationalMatrixAlgebraConditions c Θ sc' (h * Real.exp (-(k₀ * η))) η M) ∧
      ultrascale_measure_condition w sc' (h * Real.exp (-(k₀ * η))) η cS ∧
      ∀ (q : ℕ) [NeZero q] (p : ℕ → ℝ → ℝ≥0), nonnegative_function_family_bound n p → ∀ J : w.InvariantPairApproximation sc q p,
        ∃ J' : w.InvariantPairApproximation sc' q p, J'.Y = J.Y := by
  obtain ⟨h_arg_9433, hS⟩ := ultrascale_power_bounds_imp_estimate hH
  refine ⟨max h_arg_9433 20, fun ce hce => ?_⟩
  have h_le_5881 : h_arg_9433 ≤ ce := le_trans (le_max_left _ _) hce
  have h_le_1902 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  obtain ⟨cS, h_mem_621⟩ := hS ce h_le_5881
  refine ⟨cS, 2000, fun continuous_dbar_norm_sq_sum block_matrix_complexity_bound K h_loc_15537 ϑ h₀ a scaled_different_family theta_pos_1 hh₀ differential_coefficient_eval h_loc_16318 B => ?_⟩
  obtain ⟨h_loc_19482, h_loc_5316⟩ : ∃ t : ℝ, t = min ϑ (1 / 20) := ⟨_, rfl⟩
  have h_lt_1317 : 0 < h_loc_19482 := by rw [h_loc_5316]; exact lt_min theta_pos_1 (by norm_num)
  have h_le_8526 : h_loc_19482 ≤ ϑ := by rw [h_loc_5316]; exact min_le_left _ _
  have h_le_3832 : h_loc_19482 ≤ 1 / 20 := by rw [h_loc_5316]; exact min_le_right _ _
  have ev : ∀ᶠ x : ℝ in Filter.atTop, (10 : ℝ) ^ 5000 ≤ x ∧ (|B| + 1) * Real.log x ≤ x ^ h_loc_19482 := by
    refine (Filter.eventually_ge_atTop _).and ?_
    have hB : 0 < |B| + 1 := by positivity
    have ho := (isLittleO_log_rpow_atTop h_lt_1317).def (c := 1 / (|B| + 1)) (by positivity)
    filter_upwards [ho, Filter.eventually_ge_atTop 1] with x hx hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    calc (|B| + 1) * Real.log x ≤ (|B| + 1) * (1 / (|B| + 1) * x ^ h_loc_19482) := by gcongr
      _ = x ^ h_loc_19482 := by field_simp
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨x₀, fun x hx η h_le_3447 h_loc_13417 n hn1 hn2 w sc h hs k₀ hk₀ h_arg_4797 => ?_⟩
  obtain ⟨h_arg_6662, h_arg_11781⟩ := hx₀ x hx
  have h_loc_14821 : ∀ _u : Unit, (10 : ℝ) ^ 5000 ≤ x := fun _ => h_arg_6662
  have h_le_23 : 50 ≤ x := le_trans (le_trans (by norm_num : (50 : ℝ) ≤ 10 ^ 2)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) h_arg_6662
  clear h_arg_6662
  have hx1 : 1 ≤ x := le_trans (by norm_num) h_le_23
  have hxpos : 0 < x := lt_of_lt_of_le one_pos hx1
  obtain ⟨c0, rfl⟩ : ∃ c0, differential_coefficient_eval = c0 + 1 := ⟨differential_coefficient_eval - 1, by omega⟩
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_18580 : 0 < sc.T := by linarith
  have h_loc_6446 : x ^ (c0 + 1) ≤ sc.T := hs.hundred_le_thirtieth_power
  have h_loc_19410 : ∀ j : ℕ, j ≤ c0 + 1 → x ^ j ≤ sc.T := fun j hj => (pow_le_pow_right₀ hx1 hj).trans h_loc_6446
  have h_le_7899 : x ≤ sc.T := by simpa using h_loc_19410 1 (by omega)
  have hxr : ∀ r : ℝ, r ≤ ((c0 + 1 : ℕ) : ℝ) / 1000 → x ^ r ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro r hr
    have h1 : (x ^ (c0 + 1)) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h_loc_6446 (by norm_num)
    have h2 : (x ^ (c0 + 1)) ^ (1 / 1000 : ℝ) = x ^ (((c0 + 1 : ℕ) : ℝ) / 1000) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; ring_nf
    have h3 : x ^ r ≤ x ^ (((c0 + 1 : ℕ) : ℝ) / 1000) := Real.rpow_le_rpow_of_exponent_le hx1 hr
    linarith
  have hh : sc.T ^ (c0 + 1) ≤ h := hs.scale_pow_le_2
  have h_loc_16353 : sc.T ≤ h := le_trans (le_self_pow₀ pol_110 (by omega)) hh
  have h_le_3732 : 1 ≤ h := le_trans pol_110 h_loc_16353
  have hlt_103 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) h_le_3447
  have h_le_5039 : 0 ≤ (k₀ : ℝ) * η := mul_nonneg (by exact_mod_cast hk₀) hlt_103.le
  have h_loc_1650 : (k₀ : ℝ) * η ≤ 1 := (le_abs_self _).trans h_arg_4797
  have h_le_5400 : Real.exp (-(k₀ * η)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h_le_1085 : 1 / 3 ≤ Real.exp (-(k₀ * η)) := by
    have h1 : Real.exp (-1) ≤ Real.exp (-(k₀ * η)) := Real.exp_le_exp.2 (by linarith)
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : 1 / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) he1.le
    linarith
  have h_le_8533 : h / 3 ≤ h * Real.exp (-(k₀ * η)) := by
    have := mul_le_mul_of_nonneg_left h_le_1085 (le_trans zero_le_one h_le_3732)
    linarith
  have h_le_5900 : h * Real.exp (-(k₀ * η)) ≤ h := by
    have := mul_le_mul_of_nonneg_left h_le_5400 (le_trans zero_le_one h_le_3732)
    linarith
  have h_le_5728 : 1 ≤ h * Real.exp (-(k₀ * η)) := by linarith
  have form_nonneg_of_mem : 1 ≤ n := by
    have h0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hn1
    exact Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at h0)
  have h_loc_6540 : (1 : ℝ) ≤ n := by exact_mod_cast form_nonneg_of_mem
  have hnx : (n : ℝ) < x := lt_of_le_of_lt hn2 (by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by linarith : (1 : ℝ) < x) (by norm_num : (0.95 : ℝ) < 1))
  have hnlt : n < sc.n := by
    rw [hs.n_eq]
    have : (n : ℝ) < ⌈x⌉₊ := lt_of_lt_of_le hnx (Nat.le_ceil x)
    exact_mod_cast this
  have hnle : n ≤ sc.n := hnlt.le
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra eva_108
    rw [Finset.not_nonempty_iff_eq_empty] at eva_108
    have h1 := sc.ω.sum_fiber_eq_sum_sigma
    rw [eva_108, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have h_le_1176 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.seven_le_mem P hP
  have h_le_62 := (sc.exists_computable_growth_exponent P hP).1
  have h_loc_19448 := (sc.exists_computable_growth_exponent P hP).2
  have h_lt_228 : (7 : ℝ) ≤ sc.Y := by linarith
  have h_le_3126 : sc.T ≤ sc.lo := by
    have h1 : sc.T ≤ h * sc.T := le_mul_of_one_le_left (by linarith) h_le_3732
    have h2 : h * sc.T ≤ (h * sc.T) ^ (c0 + 1) :=
      le_self_pow₀ (one_le_mul_of_one_le_of_one_le h_le_3732 pol_110) (by omega)
    linarith [hs.lower_scale_ge]
  have h_le_6189 : 0 < Real.log sc.Y := Real.log_pos (by linarith)
  have h_le_8421 : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log h_loc_18580 (by linarith)
  have h_loc_23286 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_le_7506 : Real.log sc.Y ≤ x ^ h_loc_19482 := by
    have : B * Real.log x ≤ (|B| + 1) * Real.log x :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self B]) h_loc_23286
    linarith [hs.log_scale_le_3]
  have h_le_125 : x ^ h_loc_19482 ≤ n := le_trans (Real.rpow_le_rpow_of_exponent_le hx1 h_le_8526) hn1
  have h_le_603 : Real.log sc.Y ≤ n := le_trans h_le_7506 h_le_125
  have height_comparison_of_auxiliary_hypotheses : (n : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (n : ℝ) * Real.log sc.Y ≤ x ^ (0.95 : ℝ) * x ^ h_loc_19482 :=
      mul_le_mul hn2 h_le_7506 h_le_6189.le (by positivity)
    have h2 : x ^ (0.95 : ℝ) * x ^ h_loc_19482 ≤ x ^ (1 : ℝ) := by
      rw [← Real.rpow_add hxpos]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num at h_le_3832 ⊢; linarith)
    have h_le_1482 : (2000 : ℝ) ≤ ((c0 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2000 ≤ c0 + 1)
    have h3 := hxr 1 (by linarith)
    rw [Real.rpow_one] at h2 h3
    linarith
  have hD := hs.value_direct_sum_ge_log_card hx1 h_le_8533 h_le_5900 n form_nonneg_of_mem hnle
  have h0 : 0 < ((sc.truncate_ultrascale n form_nonneg_of_mem hnle).rescaled_ultrascale_2.T ^ ce)⁻¹ := inv_pos.2 (pow_pos h_loc_18580 _)
  have h1 : ((sc.truncate_ultrascale n form_nonneg_of_mem hnle).rescaled_ultrascale_2.T ^ ce)⁻¹ ≤ 1 / (sc.truncate_ultrascale n form_nonneg_of_mem hnle).rescaled_ultrascale_2.T := by
    show (sc.T ^ ce)⁻¹ ≤ 1 / sc.T
    rw [one_div]; exact inv_anti₀ h_loc_18580 (le_self_pow₀ pol_110 (by omega))
  have hee : sc.e ≤ (sc.T ^ ce)⁻¹ :=
    hs.linear_count_le_log_cube.trans (inv_anti₀ (pow_pos h_loc_18580 _) (pow_le_pow_right₀ pol_110 (by omega)))
  have h2 : (sc.truncate_ultrascale n form_nonneg_of_mem hnle).rescaled_ultrascale_2.τ ≤
      (((sc.truncate_ultrascale n form_nonneg_of_mem hnle).rescaled_ultrascale_2.T ^ ce)⁻¹ / (sc.truncate_ultrascale n form_nonneg_of_mem hnle).rescaled_ultrascale_2.T) ^ 4 := by
    show sc.τ / 2 / 2 ≤ ((sc.T ^ ce)⁻¹ / sc.T) ^ 4
    have hτ := sc.tau_eq_1
    have h_le_4907 := sc.tau_pos
    have h4 : (sc.e / sc.T) ^ 4 ≤ ((sc.T ^ ce)⁻¹ / sc.T) ^ 4 :=
      pow_le_pow_left₀ (div_nonneg sc.ramification_index_pos.le h_loc_18580.le) (div_le_div_of_nonneg_right hee h_loc_18580.le) 4
    linarith
  have h3 : ((sc.truncate_ultrascale n form_nonneg_of_mem hnle).rescaled_ultrascale_2.G / ((sc.truncate_ultrascale n form_nonneg_of_mem hnle).rescaled_ultrascale_2.T ^ ce)⁻¹) ^ 20 ≤
      (sc.truncate_ultrascale n form_nonneg_of_mem hnle).rescaled_ultrascale_2.ω.Λ := by
    show (sc.G / (sc.T ^ ce)⁻¹) ^ 20 ≤ sc.ω.Λ
    have h_loc_5913 : sc.T ≤ sc.G := sc.cubic_splitting_bound
    have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := by linarith
    calc (sc.G / (sc.T ^ ce)⁻¹) ^ 20 = (sc.G * sc.T ^ ce) ^ 20 := by rw [div_inv_eq_mul]
      _ ≤ (sc.G * sc.G ^ ce) ^ 20 := by gcongr
      _ = sc.G ^ (20 * (ce + 1)) := by ring
      _ ≤ sc.G ^ (c0 + 1) := pow_le_pow_right₀ continuous_matrix_eq (by omega)
      _ ≤ sc.ω.Λ := hs.growth_pow_le_lambda
  have hE : ∀ c : ℕ, c ≤ c0 → UltrascalePowerBounds ce c B x ((sc.truncate_ultrascale n form_nonneg_of_mem hnle).rescaled_ultrascale_2.residue_derivation_of_scale_bounds _ h0 h1 h2 h3)
      (h * Real.exp (-(k₀ * η))) := fun c hc => PrimeIdealMeasure_1.scale_separation_of_power_bounds hD hx1 hc h_le_5728 h0 h1 h2 h3 (hs.scale_mul_inv_le_quarter h_le_8533)
  have h_loc_7180 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 ((sc.truncate_ultrascale n form_nonneg_of_mem hnle).rescaled_ultrascale_2.residue_derivation_of_scale_bounds _ h0 h1 h2 h3) := by
    refine ⟨by exact le_trans (h_loc_14821 ()) h_le_7899, height_comparison_of_auxiliary_hypotheses, ?_⟩
    show (sc.T ^ ce)⁻¹ ≤ sc.T ^ (-20 : ℝ)
    rw [Real.rpow_neg h_loc_18580.le]; norm_cast
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 h_le_1902)
  refine ⟨(sc.truncate_ultrascale n form_nonneg_of_mem hnle).rescaled_ultrascale_2.residue_derivation_of_scale_bounds _ h0 h1 h2 h3, rfl, rfl, rfl, rfl, h_loc_7180,
    fun c hc => hE c (by omega), h_loc_6446, h_le_6189, h_le_8421, hs.log_scale_le_3, ?_, ?_, ?_⟩
  · intro c hc Θ h_le_5806 h_le_1350 M hM
    have hlo_107 := hE c (by omega)
    have h_loc_6527 : (n : ℝ) ≤ Θ := le_trans (le_self_pow₀ h_loc_6540 (by norm_num) : (n : ℝ) ≤ (n : ℝ) ^ 4) h_le_5806
    have h_loc_12998 : 0 < Θ := by linarith
    have h_loc_9604 : ((K * block_matrix_complexity_bound : ℕ) : ℝ) + 1 ≤ h₀ := by push_cast; linarith
    have h_le_4194 : K * block_matrix_complexity_bound ≤ ⌈h₀⌉₊ := by
      have : ((K * block_matrix_complexity_bound : ℕ) : ℝ) ≤ ⌈h₀⌉₊ := by linarith [Nat.le_ceil h₀]
      exact_mod_cast this
    have hKc : K * c ≤ K * block_matrix_complexity_bound := Nat.mul_le_mul_left K hc
    have h_le_6387 : K * c ≤ c0 + 1 := by omega
    have h_loc_24841 : ((K * c : ℕ) : ℝ) ≤ h₀ := by
      have : ((K * c : ℕ) : ℝ) ≤ ((K * block_matrix_complexity_bound : ℕ) : ℝ) := by exact_mod_cast hKc
      linarith
    refine
      { exists_small_power_specialization := h_loc_7180
        linear_count_le_log_cube := ?_
        prime_estimate_identity := hlo_107.prime_estimate_identity
        lower_scale_ge := hlo_107.lower_scale_ge
        bound_trans_eq := hlo_107.bound_trans_eq
        valuation_identity := hlo_107.valuation_identity
        thin := hlo_107.thin
        scale_bounds_1 := hlo_107.scale_bounds_1
        bound_eq_trans := hlo_107.bound_eq_trans
        power_le_tensor_height := ?_
        cubic_splitting_bound := hlo_107.scale_pow_le_2
        step_bound := ?_
        inv_sq_pos := hlt_103
        scale_eq_4 := ?_
        scaled_log_sq_le := ?_
        log_scale_bound_1 := ?_
        log_scale_1 := ?_
        log_bound_6 := ?_
        power_bound := hlo_107.growth_pow_le_lambda }
    · show (sc.T ^ ce)⁻¹ ≤ (sc.T ^ c)⁻¹
      exact inv_anti₀ (pow_pos h_loc_18580 _) (pow_le_pow_right₀ pol_110 (by omega))
    · show Θ ^ c ≤ sc.T
      calc Θ ^ c ≤ (x ^ K) ^ c := pow_le_pow_left₀ h_loc_12998.le h_le_1350 c
        _ = x ^ (K * c) := by rw [← pow_mul]
        _ ≤ sc.T := h_loc_19410 _ h_le_6387
    · show (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
      refine le_trans hM (hxr scaled_different_family ?_)
      have h1 : scaled_different_family ≤ ⌈scaled_different_family⌉₊ := Nat.le_ceil scaled_different_family
      have h2 : ((1000 * ⌈scaled_different_family⌉₊ : ℕ) : ℝ) ≤ ((c0 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1000 * ⌈scaled_different_family⌉₊ ≤ c0 + 1)
      push_cast at h2 ⊢
      linarith
    · show η ≤ Θ ^ (-(c : ℝ))
      calc η ≤ x ^ (-h₀) := h_loc_13417
        _ ≤ x ^ (-((K * c : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = (x ^ K) ^ (-(c : ℝ)) := by
          rw [← Real.rpow_natCast x K, ← Real.rpow_mul hxpos.le]; push_cast; ring_nf
        _ ≤ Θ ^ (-(c : ℝ)) := Real.rpow_le_rpow_of_nonpos h_loc_12998 h_le_1350 (by simp)
    · show Real.log sc.T ≤ Θ
      linarith
    · show Real.log sc.Y ≤ Θ
      linarith
    · show (n : ℝ) * Real.log sc.Y ≤ Θ
      have h1 := mul_le_mul_of_nonneg_left h_le_603 (by positivity : (0 : ℝ) ≤ n)
      have h2 : (n : ℝ) * n ≤ (n : ℝ) ^ 4 := by
        calc (n : ℝ) * n = (n : ℝ) ^ 2 := by ring
          _ ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ h_loc_6540 (by norm_num)
      linarith
    · show sc.T ^ (-(1 / 2 : ℝ)) ≤ η
      have ha : a ≤ ⌈a⌉₊ := Nat.le_ceil a
      have polynomial_differentiation : ((2 * ⌈a⌉₊ : ℕ) : ℝ) ≤ ((c0 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * ⌈a⌉₊ ≤ c0 + 1)
      push_cast at polynomial_differentiation
      calc sc.T ^ (-(1 / 2 : ℝ)) ≤ (x ^ (c0 + 1)) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h_loc_6446 (by norm_num)
        _ = x ^ (-(((c0 + 1 : ℕ) : ℝ) / 2)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; ring_nf
        _ ≤ x ^ (-a) := Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
        _ ≤ η := h_le_3447
  · intro m hm lo U hlo hU
    have h_loc_5941 := hE cS (by omega)
    have h_le_8371 : 1 ≤ h₀ := by
      have : (0 : ℝ) ≤ (K : ℝ) * block_matrix_complexity_bound := by positivity
      linarith
    have h_le_900 : η ≤ 1 / 50 := by
      calc η ≤ x ^ (-h₀) := h_loc_13417
        _ ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x⁻¹ := Real.rpow_neg_one x
        _ ≤ 1 / 50 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_le_23
    have h_lt_325 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
    have coefficient_norm_4 : Real.log 1.8 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.8); linarith
    have hw0 : (0 : ℤ) ≤ integer_scale η := Int.ceil_nonneg (div_nonneg h_lt_325.le hlt_103.le)
    have h_loc_20890 : (integer_scale η : ℝ) < Real.log 1.8 / η + 1 := Int.ceil_lt_add_one _
    have h_loc_17195 : (integer_scale η : ℝ) * η ≤ Real.log 1.8 + η := by
      have := mul_le_mul_of_nonneg_right h_loc_20890.le hlt_103.le
      rw [add_mul, div_mul_cancel₀ _ hlt_103.ne', one_mul] at this
      exact this
    have h_loc_3593 : Real.exp ((integer_scale η : ℝ) * η) ≤ 4 := by
      have h2 : η ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      calc Real.exp ((integer_scale η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + Real.log 2) := Real.exp_le_exp.2 (by linarith)
        _ = 1.8 * 2 := by rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
        _ ≤ 4 := by norm_num
    have h_le_5434 : η⁻¹ ≤ x ^ a := by
      have := inv_anti₀ (Real.rpow_pos_of_pos hxpos _) h_le_3447
      rwa [Real.rpow_neg hxpos.le, inv_inv] at this
    have h_mem_1890 : (integer_scale η : ℝ) ≤ sc.T := by
      have h1 : x ^ a ≤ x ^ ⌈a⌉₊ := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil a)
      have h2 : x ^ ⌈a⌉₊ + 1 ≤ x ^ (⌈a⌉₊ + 1) := by
        have hp := one_le_pow₀ (M₀ := ℝ) hx1 (n := ⌈a⌉₊)
        have hp2 : x ^ ⌈a⌉₊ * 2 ≤ x ^ ⌈a⌉₊ * x :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        rw [pow_succ]; linarith
      have h3 := h_loc_19410 (⌈a⌉₊ + 1) (by omega)
      have h4 : Real.log 1.8 / η ≤ η⁻¹ := by
        rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.2 hlt_103.le) coefficient_norm_4
      linarith
    refine h_mem_621 cS le_rfl B x w _ _ η m 0 (integer_scale η) lo U h_loc_5941 h_loc_7180 hlt_103 h_le_900 hw0 ?_ ?_ ?_ ?_ ?_ hm hlo hU
    · simpa using h_loc_3593
    · simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; exact pol_110
    · simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact hD.prime_estimate_identity
    · show Real.exp ((integer_scale η : ℝ) * η) ≤ sc.T
      linarith
    · push_cast; simp only [sub_zero]; exact h_mem_1890
  · intro q _ p hp J
    obtain ⟨complex_sequence_estimate, hJ1⟩ := J.invariant_pair_rescale w n form_nonneg_of_mem hnlt hp (by linarith)
    obtain ⟨mutual_dependence_and_separation_1, hJ2⟩ := FlatUltrafilterModel.InvariantPairApproximation.small_range_specialization w complex_sequence_estimate (sc' := (sc.truncate_ultrascale n form_nonneg_of_mem hnle).rescaled_ultrascale_2.residue_derivation_of_scale_bounds _ h0 h1 h2 h3)
      rfl rfl rfl rfl le_rfl hee le_rfl le_rfl complex_sequence_estimate.hat
    exact ⟨mutual_dependence_and_separation_1, hJ2.trans hJ1⟩

end ExtendedRiemannHypothesis_1.FiniteEntropy_1
