module

public import P.ResidueDerivationData_M92805
public import P.AffineRelationSystem_M78906
public import P.ArithmeticPlaceHypotheses_M66326
public import P.ExistsConstantOfGaloisMeasure_M24888
public import P.FiniteUnionLeSum_M19182
public import P.LocalExponentSumSubCorrection_M52190
public import P.ExistsUniformUltrafilterParameters_M60906
public import P.ExistsRadialContraction_M94723

@[expose] public section

namespace ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition.NumberFieldGalois_3

open com_125 com_125.Field.Quantitative_1

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

namespace NumberFieldGalois_4

theorem eventually_mul_log_le (B : ℝ) : ∀ᶠ x : ℝ in Filter.atTop, 2 * |B| * Real.log x ≤ x := by
  have h2 : (0 : ℝ) < 2 * |B| + 1 := by positivity
  have h := Real.isLittleO_log_id_atTop.bound (c := 1 / (2 * |B| + 1)) (by positivity)
  filter_upwards [h, Filter.eventually_ge_atTop 1] with x hx hx1
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
  simp only [Real.norm_eq_abs, id, abs_of_nonneg hl, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)] at hx
  have h3 : (2 * |B| + 1) * Real.log x ≤ x := by
    calc (2 * |B| + 1) * Real.log x ≤ (2 * |B| + 1) * (1 / (2 * |B| + 1) * x) :=
          mul_le_mul_of_nonneg_left hx h2.le
      _ = x := by field_simp
  nlinarith

theorem span_insert_one_pow_mono {T : ℝ} (hT : 1 ≤ T) {i j : ℕ} (h : i ≤ j) : T ^ i ≤ T ^ j := pow_le_pow_right₀ hT h

theorem local_component_eq_to_real (T : ℝ) (c : ℕ) : ((T ^ c)⁻¹ / T) ^ 4 = (T ^ ((c + 1) * 4))⁻¹ := by
  rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]

theorem translated_value_mul_pow_le {T x v : ℝ} (hT : 1 ≤ T) (h_loc_6446 : x ≤ T) (a : ℕ) (wed_100 : v ≤ T ^ a * x) :
    v * T ≤ T ^ (a + 2) := by
  have h1 : T ^ a * x ≤ T ^ a * T := mul_le_mul_of_nonneg_left h_loc_6446 (by positivity)
  calc v * T ≤ T ^ a * T * T := mul_le_mul_of_nonneg_right (wed_100.trans h1) (by linarith)
    _ = T ^ (a + 2) := by ring

end NumberFieldGalois_4

theorem eventually_exists_galois_ultrascale (w₀ : FlatUltrafilterModel L) (c c' : ℕ) (hc : 2 ≤ c) :
    ∃ B : ℝ, ∀ᶠ x : ℝ in Filter.atTop, ∃ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (h : ℝ),
      w.toMaskedCoefficientBounds = w₀.toMaskedCoefficientBounds ∧ sc.T = x ^ c ∧ sc.e = (sc.T ^ c)⁻¹ ∧ sc.τ = (sc.e / sc.T) ^ 4 ∧
      1 ≤ h ∧ h ≤ x ^ B ∧ (∀ h' : ℝ, h ≤ h' → h' ≤ h * x → GaloisScaleEstimate w c B x sc h') ∧
      ∀ g : FiniteSetWithZeroAndFinset, h ≤ g.β → g.β ≤ h * x → (g.K : ℝ) ≤ sc.T → Real.exp (g.K * g.η) ≤ sc.T →
        w.finite_ball_scale_bound c' sc g sc.T ∧ (g.β * sc.T) ^ c' ≤ sc.G ∧ g.β⁻¹ ≤ sc.τ := by
  classical
  obtain ⟨d, hd⟩ : ∃ n : ℕ, n = Module.finrank ℚ L := ⟨_, rfl⟩
  have exists_normalized_moment_derivative : 1 ≤ d := hd ▸ Module.finrank_pos
  obtain ⟨a, ha⟩ : ∃ n : ℕ, n = 5 * c + c' + 4 := ⟨_, rfl⟩
  obtain ⟨cm, commute_adjoin_of_commute_pow⟩ : ∃ n : ℕ, n = c + c' := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ n : ℕ, n = (a + 2) * cm := ⟨_, rfl⟩
  obtain ⟨matrix_height_and_paired_bounds, h_le_2899⟩ : ∃ n : ℕ, n = (W + c) * 20 + W * c := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ n : ℕ, n = matrix_height_and_paired_bounds + cm * (d + 1) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ n : ℕ, n = c * (E + 3 * d * cm) + 1 := ⟨_, rfl⟩
  have polynomial_condition_6 : 1 ≤ W := by
    have : 0 < (a + 2) * cm := Nat.mul_pos (by omega) (by omega)
    omega
  have h_le_6587 : (W + c) * 20 ≤ matrix_height_and_paired_bounds := by rw [h_le_2899]; exact le_add_right le_rfl
  have h_cont_42 : W * c ≤ matrix_height_and_paired_bounds := by rw [h_le_2899]; exact le_add_left le_rfl
  have h_le_3977 : W ≤ matrix_height_and_paired_bounds := (by omega : W ≤ (W + c) * 20).trans h_le_6587
  have hLE : matrix_height_and_paired_bounds ≤ E := by rw [hE]; exact le_add_right le_rfl
  have h_le_11 : W ≤ E := h_le_3977.trans hLE
  have complex_derivative_eq : c * cm * (3 * d) ≤ A := by rw [hA]; nlinarith [Nat.zero_le (c * E)]
  obtain ⟨B', C, analytic_geometry, h_loc_5707⟩ := exists_uniform_ultrafilter_parameters L (A := (A : ℝ)) (by exact_mod_cast (by omega : 0 < A))
  obtain ⟨h_arg_14397, h_arg_13711, h_arg_13653, h_loc_23921⟩ := w₀.toMaskedCoefficientBounds.exists_radial_contraction C
  let w₁ : FlatUltrafilterModel L := { w₀ with extension_set_of_finset := h_arg_14397, m0 := h_arg_13711, radial_contraction := h_loc_23921 }
  have hw₁ : C ≤ w₁.extension_set_of_finset := h_arg_13653
  obtain ⟨differential_growth_estimate, hBt⟩ : ∃ r : ℝ, r = |B'| + 1 + ((c * a : ℕ) : ℝ) := ⟨_, rfl⟩
  have h_ne_zero_825 : 0 ≤ differential_growth_estimate := by rw [hBt]; positivity
  refine ⟨differential_growth_estimate, ?_⟩
  filter_upwards [h_loc_5707 w₁ hw₁, NumberFieldGalois_4.eventually_mul_log_le differential_growth_estimate, Filter.eventually_ge_atTop (max 100 C),
    Real.tendsto_log_atTop.eventually_ge_atTop (max (w₁.extension_set_of_finset ^ 10) (Real.log 2))] with x hx exh_100 h_arg_6662 h_loc_23286
  have h_loc_2944 : (100 : ℝ) ≤ x := (le_max_left _ _).trans h_arg_6662
  have hxC : C ≤ x := (le_max_right _ _).trans h_arg_6662
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have h_le_2120 : w₁.extension_set_of_finset ^ 10 ≤ Real.log x := (le_max_left _ _).trans h_loc_23286
  have exc_100 : Real.log 2 ≤ Real.log x := (le_max_right _ _).trans h_loc_23286
  have hlo_200 : 0 ≤ Real.log x := Real.log_nonneg hx1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = x ^ c := ⟨_, rfl⟩
  have h_loc_6446 : x ≤ T := by rw [hT]; exact le_self_pow₀ hx1 (by omega)
  have pol_110 : 1 ≤ T := hx1.trans h_loc_6446
  have adj_101 : 0 < T := by linarith
  have h_loc_22210 : 100 ≤ T := h_loc_2944.trans h_loc_6446
  have h_le_4861 : x ^ 2 ≤ T := by rw [hT]; exact pow_le_pow_right₀ hx1 hc
  obtain ⟨ζ, hζ⟩ : ∃ z : ℝ, z = (T ^ cm)⁻¹ := ⟨_, rfl⟩
  have hζ1 : ζ ≤ 1 := by rw [hζ]; exact inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)
  have prime_measure_eq_1 : 0 ≤ ζ := by rw [hζ]; exact inv_nonneg.2 (pow_pos adj_101 _).le
  have h_loc_24126 : x ^ (-((A : ℝ) / (3 * (Module.finrank ℚ L : ℝ)))) ≤ ζ := by
    rw [← hd]
    have has_matrix_derivative_at_ratio : (0 : ℝ) < 3 * d := by positivity
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : ((c * cm : ℕ) : ℝ) ≤ (A : ℝ) / (3 * d) := by
      rw [le_div_iff₀ has_matrix_derivative_at_ratio]; exact_mod_cast complex_derivative_eq
    calc x ^ (-((A : ℝ) / (3 * d))) ≤ x ^ (-((c * cm : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg parabolic_lie_automorphism_exp_of_nilpotent_ad)
      _ = ζ := by rw [Real.rpow_neg hx0.le, Real.rpow_natCast, hζ, hT, pow_mul]
  obtain ⟨w', ω, Y, hH, extension_size_le, -, h_loc_24559, h_arg_6086, h_arg_7241, h_loc_12752, hΛ⟩ := hx ζ h_loc_24126 hζ1
  rw [Real.rpow_natCast] at h_loc_24559
  rw [← hd] at hΛ
  have hxA : x ^ A = T ^ (E + 3 * d * cm) * x := by rw [hA, hT, ← pow_mul, pow_succ]
  have h_ne_zero_976 : T ^ E ≤ T ^ (E + 3 * d * cm) := NumberFieldGalois_4.span_insert_one_pow_mono pol_110 (by omega)
  have hYE : T ^ E ≤ (Y : ℝ) :=
    calc T ^ E ≤ T ^ (E + 3 * d * cm) * x := h_ne_zero_976.trans (le_mul_of_one_le_right (pow_pos adj_101 _).le hx1)
      _ = x ^ A := hxA.symm
      _ ≤ Y := h_loc_24559
  have h_le_7750 : C * T ^ E ≤ (Y : ℝ) :=
    calc C * T ^ E ≤ x * T ^ (E + 3 * d * cm) := mul_le_mul hxC h_ne_zero_976 (pow_pos adj_101 _).le hx0.le
      _ = x ^ A := by rw [hxA]; ring
      _ ≤ Y := h_loc_24559
  have h_le_6454 : (1 : ℝ) ≤ Y := (one_le_pow₀ pol_110).trans hYE
  have h_mem_1528 : (0 : ℝ) < Y := by linarith
  have h_loc_20888 : T ^ matrix_height_and_paired_bounds ≤ ω.Λ := by
    have hz : ζ ^ (d + 1) * T ^ E = T ^ matrix_height_and_paired_bounds := by
      rw [hζ, hE, inv_pow, ← pow_mul, pow_add, mul_comm (T ^ matrix_height_and_paired_bounds), ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ adj_101.ne'), one_mul]
    calc T ^ matrix_height_and_paired_bounds = ζ ^ (d + 1) * (C * T ^ E) / C := by
          rw [← hz, mul_div_assoc, mul_div_cancel_left₀ _ analytic_geometry.ne']
      _ ≤ ζ ^ (d + 1) * Y / C :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_7750 (pow_nonneg prime_measure_eq_1 _)) analytic_geometry.le
      _ ≤ ω.Λ := hΛ
  have hce : (T ^ c)⁻¹ ≤ 1 / T := by
    rw [one_div]
    exact inv_anti₀ adj_101 (by simpa using NumberFieldGalois_4.span_insert_one_pow_mono pol_110 (by omega : 1 ≤ c))
  have h_loc_3706 : Real.log (2 * (Y : ℝ)) ≤ differential_growth_estimate * Real.log x := by
    rw [Real.log_mul (by norm_num) h_mem_1528.ne']
    have h1 : Real.log Y ≤ B' * Real.log x := by
      have := Real.log_le_log h_mem_1528 h_arg_6086
      rwa [Real.log_rpow hx0] at this
    have h2 : B' * Real.log x ≤ |B'| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self _) hlo_200
    have h3 : 0 ≤ ((c * a : ℕ) : ℝ) * Real.log x := mul_nonneg (Nat.cast_nonneg _) hlo_200
    have h4 : differential_growth_estimate * Real.log x = |B'| * Real.log x + Real.log x + ((c * a : ℕ) : ℝ) * Real.log x := by
      rw [hBt]; ring
    linarith
  have hn : ((⌈x⌉₊ : ℕ) : ℝ) ≤ 2 * x := by have := Nat.ceil_lt_add_one hx0.le; linarith
  have h_loc_25213 : ((⌈x⌉₊ : ℕ) : ℝ) * Real.log (2 * (Y : ℝ)) ≤ T := by
    have h_le_8674 : 0 ≤ Real.log (2 * (Y : ℝ)) := Real.log_nonneg (by linarith)
    calc ((⌈x⌉₊ : ℕ) : ℝ) * Real.log (2 * (Y : ℝ)) ≤ (2 * x) * (differential_growth_estimate * Real.log x) :=
          mul_le_mul hn h_loc_3706 h_le_8674 (by linarith)
      _ = x * (2 * |differential_growth_estimate| * Real.log x) := by rw [abs_of_nonneg h_ne_zero_825]; ring
      _ ≤ x * x := mul_le_mul_of_nonneg_left exh_100 hx0.le
      _ = x ^ 2 := by ring
      _ ≤ T := h_le_4861
  let sc : RationalUltrascale :=
    { ω := ω, n := ⌈x⌉₊, T := T, e := (T ^ c)⁻¹, τ := ((T ^ c)⁻¹ / T) ^ 4, G := T ^ W, lo := Y,
      Y := 2 * Y, exists_computable_growth_exponent := h_loc_12752, one_le_parameter := Nat.ceil_pos.2 hx0, log_bound_eq := h_loc_25213, hundred_le_thirtieth_power := h_loc_22210,
      cubic_splitting_bound := by simpa using NumberFieldGalois_4.span_insert_one_pow_mono pol_110 polynomial_condition_6, ramification_index_pos := inv_pos.2 (pow_pos adj_101 c), linear_count_le_log_cube := hce,
      tau_pos := pow_pos (div_pos (inv_pos.2 (pow_pos adj_101 c)) adj_101) 4, tau_eq_1 := le_rfl,
      bound_trans_eq := by
        rw [div_inv_eq_mul, ← pow_add, ← pow_mul]
        exact (NumberFieldGalois_4.span_insert_one_pow_mono pol_110 h_le_6587).trans h_loc_20888 }
  have h_loc_17048 : ∀ v : ℝ, T ^ a ≤ v → v ≤ T ^ a * x → ∀ k : ℕ, k ≤ cm → (v * T) ^ k ≤ T ^ W := by
    intro v hv1 polynomial_span_condition_holds k hk
    have height_cons_one_le_sum : 0 ≤ v := (pow_pos adj_101 a).le.trans hv1
    calc (v * T) ^ k ≤ (T ^ (a + 2)) ^ k :=
          pow_le_pow_left₀ (mul_nonneg height_cons_one_le_sum adj_101.le) (NumberFieldGalois_4.translated_value_mul_pow_le pol_110 h_loc_6446 a polynomial_span_condition_holds) k
      _ = T ^ ((a + 2) * k) := by rw [← pow_mul]
      _ ≤ T ^ W := NumberFieldGalois_4.span_insert_one_pow_mono pol_110 (by rw [hW]; exact Nat.mul_le_mul_left _ hk)
  have h_ne_zero_82 : ∀ v : ℝ, T ^ a ≤ v → 100 * T * v⁻¹ ≤ ((T ^ c)⁻¹ / T) ^ 4 := by
    intro v hv1
    rw [NumberFieldGalois_4.local_component_eq_to_real]
    have hp : 100 * T * T ^ ((c + 1) * 4) ≤ v := by
      calc 100 * T * T ^ ((c + 1) * 4) ≤ T * T * T ^ ((c + 1) * 4) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_loc_22210 adj_101.le) (pow_pos adj_101 _).le
        _ = T ^ ((c + 1) * 4 + 2) := by ring
        _ ≤ T ^ a := NumberFieldGalois_4.span_insert_one_pow_mono pol_110 (by omega)
        _ ≤ v := hv1
    have height_cons_one_le_sum : 0 < v := lt_of_lt_of_le (pow_pos adj_101 a) hv1
    rw [← div_eq_mul_inv, div_le_iff₀ height_cons_one_le_sum, ← div_eq_inv_mul, le_div_iff₀ (pow_pos adj_101 _)]
    linarith
  have h_lt_783 : ∀ v : ℝ, T ^ a ≤ v → v⁻¹ ≤ ((T ^ c)⁻¹ / T) ^ 4 := fun v hv1 => by
    have := h_ne_zero_82 v hv1
    have height_cons_one_le_sum : 0 ≤ v⁻¹ := inv_nonneg.2 ((pow_pos adj_101 a).le.trans hv1)
    have h2 : v⁻¹ ≤ 100 * T * v⁻¹ := by nlinarith
    linarith
  have h_loc_20879 : ∀ k : ℕ, k ≤ cm → ζ ≤ (T ^ k)⁻¹ := fun k hk => by
    rw [hζ]; exact inv_anti₀ (pow_pos adj_101 k) (NumberFieldGalois_4.span_insert_one_pow_mono pol_110 hk)
  have hfl : ⌊(Y : ℝ)⌋₊ = Y := Nat.floor_natCast Y
  have h_loc_15047 : ∀ k : ℕ, k ≤ cm → w'.parameter_size_condition ω ⌊(Y : ℝ)⌋₊ (T ^ k)⁻¹ := fun k hk => by
    rw [hfl]; exact FlatUltrafilterModel.parameter_size_condition.mono w' (h_loc_20879 k hk) h_arg_7241
  have h_loc_3004 : w'.extension_set_of_finset ^ 10 ≤ Real.log x := by rw [extension_size_le]; exact h_le_2120
  have hlo : (Y : ℝ) = ((⌊(Y : ℝ)⌋₊ : ℕ) : ℝ) := by rw [hfl]
  refine ⟨w', sc, T ^ a, hH, hT, rfl, rfl, one_le_pow₀ pol_110, ?_, ?_, ?_⟩
  · rw [hT, ← pow_mul, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hBt]; linarith [abs_nonneg B'])
  · intro h' h_le_3732 h_loc_110
    have ten_101 := h_loc_17048 h' h_le_3732 h_loc_110 c (by omega)
    exact
      { hundred_le_thirtieth_power := le_of_eq hT.symm
        n_eq := rfl
        linear_count_le_log_cube := le_rfl
        prime_estimate_identity := h_lt_783 h' h_le_3732
        galois_factor_ne_zero := h_ne_zero_82 h' h_le_3732
        scale_pow_le_2 := (NumberFieldGalois_4.span_insert_one_pow_mono pol_110 (by omega : c ≤ a)).trans h_le_3732
        lower_scale_ge := ten_101.trans ((NumberFieldGalois_4.span_insert_one_pow_mono pol_110 h_le_11).trans hYE)
        bound_trans_eq := ten_101.trans ((NumberFieldGalois_4.span_insert_one_pow_mono pol_110 h_le_3977).trans h_loc_20888)
        valuation_identity := hlo
        thin := FlatUltrafilterModel.parameter_size_condition.card_le_pow_of_binary_map_height_bound w' (h_loc_15047 c (by omega))
        scale_bounds_1 := le_rfl
        log_scale_le_3 := h_loc_3706
        bound_eq_trans := ten_101
        growth_pow_le_lambda := by
          show (T ^ W) ^ c ≤ ω.Λ
          rw [← pow_mul]
          exact (NumberFieldGalois_4.span_insert_one_pow_mono pol_110 h_cont_42).trans h_loc_20888
        index_condition_1 := h_loc_15047 c (by omega)
        extension_set_le := h_loc_3004 }
  · intro g hg1 hg2 hK parabolic_lie_automorphism_exp_of_nilpotent_ad
    have ten_101 := h_loc_17048 g.β hg1 hg2 c' (by omega)
    refine ⟨⟨⟨hK, parabolic_lie_automorphism_exp_of_nilpotent_ad, (NumberFieldGalois_4.span_insert_one_pow_mono pol_110 (by omega : c' ≤ a)).trans hg1,
        ten_101.trans ((NumberFieldGalois_4.span_insert_one_pow_mono pol_110 h_le_11).trans hYE),
        ten_101.trans ((NumberFieldGalois_4.span_insert_one_pow_mono pol_110 h_le_3977).trans h_loc_20888), hlo,
        FlatUltrafilterModel.parameter_size_condition.card_le_pow_of_binary_map_height_bound w' (h_loc_15047 c' (by omega)), le_rfl⟩, h_loc_15047 c' (by omega), ?_⟩,
      ten_101, h_lt_783 g.β hg1⟩
    calc w'.extension_set_of_finset ^ 10 ≤ Real.log x := h_loc_3004
      _ ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
      _ ≤ T := h_loc_6446

end ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition.NumberFieldGalois_3
