module

public import P.ScaleStepHypotheses_M34784
public import P.EventuallyScaleStepBound_M67811
public import P.UltrascaleModularBounds_M00699
public import P.SiegelUniformizationFstOfProd_M67785
public import P.ResidueConditionMono_M52460

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.FiniteSetMeasure_1

theorem log_nat_cast_two_pow (k : ℕ) : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
  push_cast
  exact Real.log_pow 2 k

theorem mul_pow_le_two_pow {T : ℝ} (hT : 0 < T) {a b n k : ℕ} (hab : a + 2 * n ≤ b)
    (hk : (k : ℝ) * Real.log T ≤ n) : ((2 ^ a : ℕ) : ℝ) * T ^ k ≤ ((2 ^ b : ℕ) : ℝ) := by
  have exc_100 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : T ^ k ≤ (2 : ℝ) ^ (2 * n) := by
    rw [← Real.log_le_log_iff (pow_pos hT k) (by positivity : (0 : ℝ) < 2 ^ (2 * n)), Real.log_pow,
      Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left exc_100 hn]
  push_cast
  calc (2 : ℝ) ^ a * T ^ k ≤ 2 ^ a * 2 ^ (2 * n) := by gcongr
    _ = 2 ^ (a + 2 * n) := (pow_add _ _ _).symm
    _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab

theorem lex_error_le_inv {T Θ t τ : ℝ} (hΘ : 1 ≤ Θ) (theta_pow_le_scale_1 : Θ ^ 4 ≤ T) (exc_101 : 0 ≤ t) (htT : t ≤ T)
    (h_le_4907 : 0 ≤ τ) (hτ : τ ≤ Θ ^ 4 * (T ^ 4)⁻¹) : com_125.int_to_lex_product τ t ≤ 2 * T⁻¹ := by
  have hT : 1 ≤ T := le_trans (one_le_pow₀ hΘ) theta_pow_le_scale_1
  have adj_101 : 0 < T := by linarith
  have h_ne_zero_192 : T ≠ 0 := adj_101.ne'
  have h_le_3767 : 0 < Θ := by linarith
  have ha : 0 < T / Θ := div_pos adj_101 h_le_3767
  have h1 : τ ≤ ((T / Θ) ^ 4)⁻¹ := by
    rw [div_pow, inv_div, div_eq_mul_inv]
    exact hτ
  have neg_three_quarters_lt_im : τ ^ ((3 : ℝ) / 4) ≤ ((T / Θ) ^ 3)⁻¹ := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (((T / Θ) ^ 4)⁻¹) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h_le_4907 h1 (by norm_num)
      _ = ((T / Θ) ^ 3)⁻¹ := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (T / Θ) 4, ← Real.rpow_mul ha.le,
          show ((4 : ℕ) : ℝ) * (3 / 4) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2 : ((T / Θ) ^ 3)⁻¹ ≤ (T ^ 2)⁻¹ := by
    rw [div_pow, inv_div, div_le_iff₀ (by positivity)]
    have e1 : (T ^ 2)⁻¹ * T ^ 3 = T := by
      field_simp
    rw [e1]
    nlinarith [pow_le_pow_right₀ hΘ (show 3 ≤ 4 by norm_num)]
  have h3 : τ * t ≤ (T ^ 2)⁻¹ := by
    calc τ * t ≤ Θ ^ 4 * (T ^ 4)⁻¹ * T := mul_le_mul hτ htT exc_101 (by positivity)
      _ ≤ T * (T ^ 4)⁻¹ * T := by gcongr
      _ = (T ^ 2)⁻¹ := by
        field_simp
  have h4 : 3 * τ ^ ((3 : ℝ) / 4) + τ * t ≤ (2 * T⁻¹) ^ 2 := by
    have e2 : (2 * T⁻¹) ^ 2 = 4 * (T ^ 2)⁻¹ := by
      rw [mul_pow, inv_pow]
      norm_num
    rw [e2]
    linarith
  unfold com_125.int_to_lex_product
  calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * t) ≤ Real.sqrt ((2 * T⁻¹) ^ 2) := Real.sqrt_le_sqrt h4
    _ = 2 * T⁻¹ := Real.sqrt_sq (by positivity)

theorem neg_mul_error_le_nine {sc : com_125.RationalUltrascale} {k : ℕ} (hk : k ≤ 9) : prime_power_residue_family_condition.neg_mul_error_bound sc k ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [sc.hundred_le_thirtieth_power])
  rw [neg_le_neg_iff]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1.FiniteSetMeasure_1

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
set_option maxHeartbeats 800000 in
theorem exists_galois_modulus_exponent (hH : galois_field_measure_condition) : ∃ h_arg_3977 C₀ : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c : ℕ,
    ∀ {B x h_arg_11094 Θ : ℝ} {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ : ℤ} {σ : Type} [Fintype σ]
      [DecidableEq σ] [Nonempty σ] {K P' P : σ → RootEnumerationCertificate} {e ex e₂ e₃ : ℕ} {D R o ε U δ δ₁ : ℝ}
      (θ : ℝ≥0) (u : Inv_100 w (Box fun _ : σ => 2 ^ e)),
    1 ≤ x → ScaleStepHypotheses ce c C₀ B x h_arg_11094 Θ sc h η (2 * Fintype.card σ) → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ h_arg_11094 →
    m ≤ sc.n → (∀ α, (K α).AffineRelationSystem m k₀ (integer_threshold η)) → (∀ α, (P' α).AffineRelationSystem m k₀ (integer_threshold η)) →
    (∀ α, (P α).AffineRelationSystem m k₀ (integer_threshold η)) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → (e : ℝ) * Real.log 2 ≤ h_arg_11094 →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 → 0 ≤ ε → ε ≤ 1 →
    3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 → ex + 2 * sc.n ≤ e → e₂ + 2 * sc.n ≤ e →
    e₃ + 4 * sc.n ≤ ex → e₃ + 4 * sc.n ≤ e₂ → m * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e₃ * Real.log 2 →
    (∀ J : ∀ α, w.InvariantPairApproximation sc (2 ^ e) (root_window_weight h η K α),
      SquareCornerBounds u (Inv_100.wei_100 fun α => (J α).toEquivariantApproximation.toInv_100) (ε * Real.sqrt (Fintype.card σ))) →
    cartier_image_condition u R D o → prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η K) u (3 * sc.n * Real.log sc.Y) U δ →
    (∀ ζ : ∀ α, ResidueCellEstimate w sc (2 ^ e₂) (root_window_weight h η P' α), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
      Le combine_residue_families_1 u (Inv_100.wei_100 fun α => (ζ α).toInv_100) (δ₁ * Real.sqrt (Fintype.card σ))) →
    dist_le_of_observable_family_close u (sc.T ^ (1 / 1000 : ℝ)) 2 (sc.T)⁻¹ →
    Nonempty (RootBoxApproximation w sc h η σ θ K P e ex e₃ (D + h) (Θ ^ 3) (o + sc.T ^ (-(9 / 10 : ℝ))) (ε + η)
      (sc.T ^ (1 / 1000 : ℝ)) 22 (sc.T)⁻¹ (3 * sc.n * Real.log sc.Y) (U - Θ) (2 * δ + η) (2 * δ₁ + η)) := by
  obtain ⟨cs, hsa⟩ := multi_modulus_scale_estimate
  obtain ⟨h_arg_4546, hF⟩ := ultrascale_modular_bounds (cs + 1000)
  obtain ⟨h_arg_11158, h_arg_6236, hsup⟩ := scale_step_index_bound hH
  refine ⟨max h_arg_4546 h_arg_11158, max h_arg_6236 (cs + 1000), fun ce hce => ?_⟩
  obtain ⟨cf, hcf⟩ := hF ce (le_of_max_le_left hce)
  obtain ⟨eventually_one_le_weighted_norm_sq, hcu⟩ := hsup ce (le_of_max_le_right hce)
  refine ⟨cf + eventually_one_le_weighted_norm_sq + (cs + 1000), ?_⟩
  intro B x h_arg_11094 Θ w sc h η m k₀ σ _ _ _ K P' P e ex e₂ e₃ D R o ε U δ δ₁ θ u hx hst hk₀ hX hm hK hP' hP
    h_le_5931 h_loc_6551 hKP h_arg_7491 dedekind_valuation double_le_scaled_pow hlo_118 hR hD0 hD h_le_1001 ho he prime_bound_le hδ h_le_1655 hδ₁ hε0 hε hlo hex he₂ h_arg_10029 h_arg_9874 bounded_integral_weighted_coeff
    h_loc_19040 log_height_rat_cast_le_1 h_loc_18341 height_linear_forms_le orbit_height
  obtain ⟨h_loc_22471, lie_bracket_eq_zero_of_ne, -, -, -, -, h_loc_4634, h_loc_24087, h_arg_612, h_loc_2794⟩ :=
    hcf hx (ScaleStepHypotheses.mono hx (by omega) (le_max_right _ _) le_rfl hst)
  have h_loc_18310 := ScaleStepHypotheses.mono (c' := eventually_one_le_weighted_norm_sq) (C₀' := h_arg_6236) hx (by omega) (le_max_left _ _) le_rfl hst
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_7234 : (100 : ℝ) ≤ Θ := hst.step.ge
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110).trans h_loc_2794
  have log_height_linear_family : (0 : ℝ) < h := by linarith
  have h_lt_325 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have hlh : ((cs + 1000 : ℕ) : ℝ) * Real.log sc.T ≤ Real.log h := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h_loc_2794
  push_cast at hlh
  have h_le_2736 : Real.log (h * sc.T) = Real.log h + Real.log sc.T := Real.log_mul log_height_linear_family.ne' adj_101.ne'
  have h_loc_1131 : 0 ≤ Real.log h := Real.log_nonneg h_le_3732
  have h_le_8114 : Real.log (h * sc.T) ≤ Θ := hst.step.hT
  have h_loc_15935 : (0 : ℝ) ≤ cs := Nat.cast_nonneg cs
  have h_le_5273 : Real.log h + Real.log sc.T ≤ Θ := h_le_2736 ▸ h_le_8114
  have h_lt_858 : 1000 * Real.log sc.T ≤ Θ := by linarith [mul_nonneg h_loc_15935 h_lt_325]
  have four_mul_sq_le_size : ((cs : ℝ) + 1000) * Real.log sc.T ≤ sc.n := by
    have hc := hst.mul_log_height_le_dim
    have h1 : Real.log sc.T ≤ Real.log (h * sc.T) := by rw [h_le_2736]; linarith
    have h2 : 0 ≤ Real.log (h * sc.T) := by linarith
    push_cast at hc
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ cs + 1000),
      mul_nonneg (by positivity : (0 : ℝ) ≤ cf + eventually_one_le_weighted_norm_sq) h2]
  have h_le_4658 : ((10 : ℕ) : ℝ) * Real.log sc.T ≤ sc.n := by push_cast; linarith [mul_nonneg h_loc_15935 h_lt_325]
  have h_loc_8156 : (cs : ℝ) * Real.log sc.T ≤ sc.n := by linarith
  have h_le_4227 : Θ ^ (cs + 1000) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    h_arg_612.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))
  have htT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have exc_101 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg adj_101.le _
  have h_le_3470 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := (pow_le_pow_right₀ h_le_5806 (by omega)).trans h_le_4227
  have h_le_8182 : Θ ^ 4 ≤ sc.T := ((pow_le_pow_right₀ h_le_5806 (by omega)).trans h_le_4227).trans htT
  have h_le_6460 : Θ ^ 3 ≤ sc.T := h_le_3470.trans htT
  have h_le_1350 : 100 * Θ ≤ Θ ^ 2 := by linarith [mul_le_mul_of_nonneg_right h_loc_7234 h_le_3767.le]
  have h_loc_3391 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by linarith [mul_le_mul_of_nonneg_right h_loc_7234 (sq_nonneg Θ)]
  have theta_pow_le_scale_1 : Θ ≤ sc.T := by linarith
  have hlt_103 : 0 < η := hst.step.coeff_gap_sub_one
  have h_le_2539 : Θ⁻¹ ≤ η := (inv_le_comm₀ hlt_103 h_le_3767).mp hst.step.eta
  have h_loc_1940 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := Real.rpow_nonneg adj_101.le _
  have hE : 100 * prime_power_residue_family_condition.neg_mul_error_bound sc 9 ≤ η := by
    have : 100 ≤ Θ ^ (cs + 1000) := h_loc_7234.trans (le_self_pow₀ h_le_5806 (by omega))
    linarith [mul_le_mul_of_nonneg_right this h_loc_1940]
  have h_lt_227 : (0 : ℝ) ≤ (sc.T)⁻¹ := by positivity
  have hTi : 10000 * (sc.T)⁻¹ ≤ η := by
    have : 10000 * (sc.T)⁻¹ ≤ Θ⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ adj_101, inv_mul_eq_div, le_div_iff₀ h_le_3767]
      linarith
    linarith
  have hN1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have h_loc_2619 : 2 * (Fintype.card σ : ℝ) ≤ Θ := by exact_mod_cast hst.step.names
  have h_loc_17068 : (e : ℝ) * Real.log 2 ≤ Θ := he.trans hst.theta_lower_bound
  have exc_100 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_loc_11107 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_le_2620 : (0 : ℝ) ≤ (e : ℝ) * Real.log 2 := by positivity
  have h_loc_24771 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hst.step.log_growth_bound_1
  have h_lt_437 : (θ : ℝ) ≤ 1 := by exact_mod_cast h_loc_6551
  have he'' : sc.e ≤ (sc.T ^ cs)⁻¹ :=
    lie_bracket_eq_zero_of_ne.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega)))
  have h_loc_22368 : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  obtain ⟨h_loc_703, -⟩ := hcu hx h_loc_18310 hk₀ hX hm h_loc_22368
  have h_loc_14114 : 2 * (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2 + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (e : ℝ) * Real.log 2 + 1 ≤ 2 * Θ := by linarith
    linarith [mul_le_mul h_loc_2619 h1 (by positivity) h_le_3767.le]
  have h_lt_1004 : 3 * sc.n * Real.log sc.Y + 30 * Real.log sc.T ≤ U := by linarith
  have h_loc_2826 : ∀ _α : σ, Real.log ((2 ^ e : ℕ) : ℝ) ≤ (e : ℝ) * Real.log 2 + 1 := fun _ => by
    rw [FiniteSetMeasure_1.log_nat_cast_two_pow]; linarith
  have h_loc_21719 : (1 : ℝ) ≤ (e : ℝ) * Real.log 2 + 1 := by linarith
  have h_loc_266 : ∀ _α : σ, Real.log ((2 ^ e : ℕ) : ℝ) + 30 * Real.log sc.T ≤ U := fun _ => by
    rw [FiniteSetMeasure_1.log_nat_cast_two_pow]; linarith
  have h_loc_22986 : ∀ _α : σ, (m : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ Real.log ((2 ^ e₃ : ℕ) : ℝ) :=
    fun _ => by rw [FiniteSetMeasure_1.log_nat_cast_two_pow]; exact bounded_integral_weighted_coeff
  have h_loc_11666 : ∀ _α : σ, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e : ℕ) : ℝ) := fun _ =>
    FiniteSetMeasure_1.mul_pow_le_two_pow adj_101 hex h_le_4658
  have h_loc_2458 : ∀ _α : σ, ((2 ^ e₂ : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e : ℕ) : ℝ) := fun _ =>
    FiniteSetMeasure_1.mul_pow_le_two_pow adj_101 he₂ h_le_4658
  have h_loc_21437 : ∀ _α : σ, ((2 ^ (e₃ + 2 * sc.n) : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ ex : ℕ) : ℝ) := fun _ =>
    FiniteSetMeasure_1.mul_pow_le_two_pow adj_101 (by omega) h_le_4658
  have h_loc_21590 : ∀ _α : σ, ((2 ^ (e₃ + 2 * sc.n) : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e₂ : ℕ) : ℝ) := fun _ =>
    FiniteSetMeasure_1.mul_pow_le_two_pow adj_101 (by omega) h_le_4658
  have h_loc_7931 : ∀ _α : σ, ((2 ^ e₃ : ℕ) : ℝ) * sc.T ^ cs ≤ ((2 ^ (e₃ + 2 * sc.n) : ℕ) : ℝ) := fun _ =>
    FiniteSetMeasure_1.mul_pow_le_two_pow adj_101 le_rfl h_loc_8156
  have hc0 : (0 : ℝ) < (⌈sc.T⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_pos.mpr adj_101
  have h_loc_22253 : ∀ _α : σ, ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := fun _ => by
    push_cast
    gcongr
    exact Nat.le_ceil _
  have h_loc_10902 : ∀ _α : σ, Real.log ((2 ^ e * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun _ => by
    have hc1 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by
      have := Nat.ceil_lt_add_one adj_101.le
      linarith
    have hlc : Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log 2 + Real.log sc.T := by
      rw [← Real.log_mul (by norm_num) adj_101.ne']
      exact Real.log_le_log hc0 hc1
    push_cast
    rw [Real.log_mul (by positivity) (pow_pos hc0 10).ne', Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have h_loc_8741 : ∀ _α : σ, 3 * sc.n * Real.log sc.Y ≤ Real.log ((2 ^ e : ℕ) : ℝ) := fun _ => by
    rw [FiniteSetMeasure_1.log_nat_cast_two_pow]; exact hlo
  have h_loc_20743 : (ex : ℝ) ≤ e := by exact_mod_cast (show ex ≤ e by omega)
  have h_loc_18128 : (ex : ℝ) * Real.log 2 ≤ (e : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right h_loc_20743 exc_100.le
  have lie_103 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hNe : 2 * (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) ≤ Θ * Θ := mul_le_mul h_loc_2619 h_loc_17068 h_le_2620 h_le_3767.le
  have h_loc_9967 : ∑ _α : σ, Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [FiniteSetMeasure_1.log_nat_cast_two_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_nonneg lie_103 h_le_2620]
  have f32 : ∑ _α : σ, Real.log ((2 ^ ex : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [FiniteSetMeasure_1.log_nat_cast_two_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_nonneg lie_103 h_le_2620, mul_le_mul_of_nonneg_left h_loc_18128 lie_103]
  have h_loc_14792 : Real.log ((∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) * ∏ _α : σ, ((2 ^ ex : ℕ) : ℝ)) ≤ Θ ^ 2 := by
    simp only [Finset.prod_const, Finset.card_univ]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, FiniteSetMeasure_1.log_nat_cast_two_pow,
      FiniteSetMeasure_1.log_nat_cast_two_pow]
    linarith [mul_le_mul_of_nonneg_left h_loc_18128 lie_103]
  have hrange : R + 200 * ((θ : ℝ) + 2) * Θ * (1 + Real.log (Θ / (sc.T)⁻¹)) + 20 ≤ Θ ^ 3 := by
    have hlg : Real.log (Θ / (sc.T)⁻¹) = Real.log Θ + Real.log sc.T := by
      rw [div_inv_eq_mul, Real.log_mul h_le_3767.ne' adj_101.ne']
    have h_le_6185 : Real.log Θ ≤ Real.log sc.T := Real.log_le_log h_le_3767 theta_pow_le_scale_1
    have h_le_4500 : 0 ≤ Real.log Θ := Real.log_nonneg h_le_5806
    have h_ne_zero_1249 : (0 : ℝ) ≤ θ := θ.2
    have hA : ((θ : ℝ) + 2) * (1 + Real.log (Θ / (sc.T)⁻¹)) ≤ 3 * (1 + Θ / 500) := by
      rw [hlg]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have hB : 200 * ((θ : ℝ) + 2) * Θ * (1 + Real.log (Θ / (sc.T)⁻¹)) ≤ 200 * Θ * (3 * (1 + Θ / 500)) := by
      calc 200 * ((θ : ℝ) + 2) * Θ * (1 + Real.log (Θ / (sc.T)⁻¹))
          = 200 * Θ * (((θ : ℝ) + 2) * (1 + Real.log (Θ / (sc.T)⁻¹))) := by ring
        _ ≤ 200 * Θ * (3 * (1 + Θ / 500)) := mul_le_mul_of_nonneg_left hA (by positivity)
    linarith
  have h_le_4331 : D ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    have matrix_submodule_eq : (10 : ℝ) ^ 6 ≤ sc.T := by linarith
    have h_le_163 : 10 ^ 4 * Θ ≤ sc.T := by linarith
    have polynomial_relation_iff : 10 ^ 9 * Θ ≤ sc.T ^ 2 := by linarith [mul_le_mul matrix_submodule_eq h_le_163 (by positivity) adj_101.le]
    linarith [mul_le_mul_of_nonneg_left polynomial_relation_iff log_height_linear_family.le]
  have hp2 : ∀ k : ℕ, NeZero (2 ^ k) := fun k => ⟨by positivity⟩
  have h_ne_zero_368 : NeZero (2 ^ e * ⌈sc.T⌉₊ ^ 10) :=
    ⟨Nat.pos_iff_ne_zero.mp (Nat.mul_pos (by positivity) (pow_pos (Nat.ceil_pos.mpr adj_101) _))⟩
  obtain ⟨st, hy, h_ne_zero_1097, h_loc_7700⟩ := hsa (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀)
    (lo := 3 * sc.n * Real.log sc.Y) (U := U) (zc := (m : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n)
    (z := (e : ℝ) * Real.log 2 + 1) (σ := σ) (K := K) (P' := P') (P := P)
    (q := fun _ => 2 ^ e) (qx := fun _ => 2 ^ ex) (q₁ := fun _ => 2 ^ e₂) (q₁' := fun _ => 2 ^ (e₃ + 2 * sc.n))
    (q₃ := fun _ => 2 ^ e₃) (Q := fun _ => 2 ^ e * ⌈sc.T⌉₊ ^ 10) (R := R) (D := D) (o := o) (ε := ε) (δ := δ)
    (δ₁ := δ₁) (S := sc.T ^ (1 / 1000 : ℝ)) (Λ := 2) (e₀ := (sc.T)⁻¹) (BasePointFreeForms := h * sc.T ^ 2) (S₁ := sc.T)
    (hle_112 := (sc.T)⁻¹) (s := Θ) θ u h_loc_22471 he'' h_loc_703 hK hP' hP h_le_5931 h_loc_6551 hKP h_arg_7491 h_loc_14114 h_loc_22368 h_lt_1004 h_loc_2826 h_loc_21719 h_loc_266 h_loc_22986
    h_loc_11666 h_loc_2458 h_loc_21437 h_loc_21590 h_loc_7931 h_loc_22253 h_loc_10902 h_loc_19040 h_loc_8741 log_height_rat_cast_le_1 h_loc_18341 height_linear_forms_le orbit_height h_loc_9967 f32 h_loc_4634 h_le_5806 theta_pow_le_scale_1 h_loc_14792 (hR.trans theta_pow_le_scale_1)
    (hrange.trans h_le_6460) h_le_4331
  have h_loc_17854 : D + 20 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ D + h := by
    have hl : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
      rw [Real.log_mul log_height_linear_family.ne' (by positivity), Real.log_pow]
      push_cast
      linarith
    have hlo_200 : 0 ≤ Real.log (h * sc.T ^ 2) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le h_le_3732 (one_le_pow₀ pol_110))
    have h_loc_9582 : sc.T ^ 8 ≤ h := (pow_le_pow_right₀ pol_110 (by omega)).trans h_loc_2794
    have h7 : 40 * sc.T ^ 7 ≤ sc.T ^ 8 := by
      have := mul_le_mul_of_nonneg_right (show (40 : ℝ) ≤ sc.T by linarith) (pow_pos adj_101 7).le
      linarith [this]
    linarith [mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 20 * sc.T ^ 6),
      mul_le_mul_of_nonneg_left theta_pow_le_scale_1 (by positivity : (0 : ℝ) ≤ 40 * sc.T ^ 6)]
  have h_loc_22284 : o + (20 + 4 * (θ : ℝ)) * (sc.T)⁻¹ ≤ o + sc.T ^ (-(9 / 10 : ℝ)) := by
    have h1 : sc.T ^ (-(9 / 10 : ℝ)) = sc.T ^ (1 / 10 : ℝ) * (sc.T)⁻¹ := by
      rw [show (-(9 / 10 : ℝ)) = 1 / 10 + (-1) by norm_num, Real.rpow_add adj_101, Real.rpow_neg_one]
    have h2 : Θ ≤ sc.T ^ (1 / 10 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le pol_110 (show (1 / 1000 : ℝ) ≤ 1 / 10 by norm_num)
      linarith
    rw [h1]
    linarith [mul_le_mul_of_nonneg_right h2 h_lt_227,
      mul_le_mul_of_nonneg_right (show 20 + 4 * (θ : ℝ) ≤ Θ by linarith) h_lt_227]
  have h_le_6054 : ε + prime_power_residue_family_condition.rational_ultrascale_residue_scale sc ≤ ε + η := by
    have := FiniteSetMeasure_1.neg_mul_error_le_nine (sc := sc) (k := 3) (by norm_num)
    unfold prime_power_residue_family_condition.rational_ultrascale_residue_scale
    linarith
  obtain ⟨st', hy'⟩ := RationalBoxApproximation.mono h_loc_17854 hrange h_loc_22284 h_le_6054 st
  have hr0 : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have hr1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hN1
  refine ⟨⟨st', ?_, ?_, ?_⟩⟩
  · rw [hy', hy]
    exact FiniteIndexData.analytic_matrix_bounds_map_1 _ (FiniteIndexData.analytic_matrix_bounds_mono (prime_power_residue_family_condition.analytic_matrix_bounds_map h_loc_6551 orbit_height h_loc_9967 f32) (by norm_num) le_rfl)
  · intro PolynomialSubstitution_20 _ h_mem_811 h_le_6758 J
    rw [hy']
    refine FiniteIndexData.family_le_mono (h_ne_zero_1097 PolynomialSubstitution_20 h_mem_811 (fun i => ⟨(h_le_6758 i).1, (h_le_6758 i).2.trans (by linarith)⟩) J) ?_
    rw [Fintype.card_sum]
    push_cast
    have hs : Real.sqrt ((Fintype.card σ : ℝ) + Fintype.card σ) ≤ 3 / 2 * Real.sqrt (Fintype.card σ) := by
      rw [show (3 / 2 : ℝ) * Real.sqrt (Fintype.card σ) = Real.sqrt ((3 / 2) ^ 2 * Fintype.card σ) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have h4 := FiniteSetMeasure_1.neg_mul_error_le_nine (sc := sc) (k := 4) (by norm_num)
    have hlo_139 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := Real.rpow_nonneg adj_101.le _
    calc (δ + prime_power_residue_family_condition.neg_mul_error_bound sc 4) * Real.sqrt ((Fintype.card σ : ℝ) + Fintype.card σ)
        ≤ (δ + prime_power_residue_family_condition.neg_mul_error_bound sc 4) * (3 / 2 * Real.sqrt (Fintype.card σ)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ (2 * δ + η) * Real.sqrt (Fintype.card σ) := by
          linarith [mul_le_mul_of_nonneg_right
            (show 3 / 2 * δ + 3 / 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 4 ≤ 2 * δ + η by linarith) hr0]
  · intro h_arg_11155 hζ
    rw [hy']
    refine FiniteIndexData.family_le_mono (h_loc_7700 h_arg_11155 hζ) ?_
    have h_loc_12019 : (Fintype.card σ : ℝ) ≤ Θ ^ 4 := by
      linarith [mul_le_mul_of_nonneg_right h_le_5806 (by positivity : (0 : ℝ) ≤ Θ ^ 3)]
    have integral_base_eq : (0 : ℝ) < sc.T ^ 4 := by positivity
    have val_151 : int_to_lex_product ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ 2 * (sc.T)⁻¹ := by
      refine FiniteSetMeasure_1.lex_error_le_inv h_le_5806 h_le_8182 exc_101 htT (by positivity) ?_
      calc (sc.T ^ 9)⁻¹ ≤ (sc.T ^ 4)⁻¹ := inv_anti₀ integral_base_eq (pow_le_pow_right₀ pol_110 (by norm_num))
        _ ≤ Θ ^ 4 * (sc.T ^ 4)⁻¹ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ h_le_5806)
    have valuation_condition_of_analytic_hypotheses : int_to_lex_product ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ 2 * (sc.T)⁻¹ :=
      FiniteSetMeasure_1.lex_error_le_inv h_le_5806 h_le_8182 exc_101 htT (by positivity)
        (mul_le_mul_of_nonneg_right h_loc_12019 (by positivity))
    have h3 := FiniteSetMeasure_1.neg_mul_error_le_nine (sc := sc) (k := 3) (by norm_num)
    have h2 := FiniteSetMeasure_1.neg_mul_error_le_nine (sc := sc) (k := 2) (by norm_num)
    have h_le_6153 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := Real.rpow_nonneg adj_101.le _
    linarith [mul_le_mul_of_nonneg_right h3 hr0, mul_le_mul_of_nonneg_right h2 hr0,
      mul_le_mul_of_nonneg_left hr1 h_loc_1940, mul_le_mul_of_nonneg_left hr1 h_lt_227,
      mul_le_mul_of_nonneg_right (show 55 * (sc.T)⁻¹ + 8 * prime_power_residue_family_condition.neg_mul_error_bound sc 9 ≤ η by linarith) hr0]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.specialization_growth_condition_1
