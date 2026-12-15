module

public import P.SiegelScaleBounds_M04396
public import P.Core_M63696
public import P.SquareCornerBounds_M08298
public import P.SiegelUniformizationFstOfProd_M67785
public import P.SiegelUniformizationFstOfProd_M63204
public import P.FiltrationEstimateOfIndep_M18884
public import P.ScaleEstimateOfCardAndLogBounds_M88786
public import P.CombineResidueCoordinatesBijective_M33401
public import P.BoundedFamilyComparison_M48861
public import P.ScaledEntropyErrorLeInvPow_M44968
public import P.ExistsUniformWeightPowerBound_M38826
public import P.SiegelUniformizationCompEquiv_M37323
public import P.RationalUltrascale_M24752
public import P.IndependentPairApproximation_M17583
public import P.EntropyLeLogCardOfLoc_M03106
public import P.IndexedPresentationEstimate_M10356

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ModularMeasure_11

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)]

private theorem approximation_error_le {x T : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ x) (hx : x ≤ 4 * (T ^ 4)⁻¹) :
    exists_uniform_approximation_exponent x T ≤ 3 / T := by
  have adj_101 : 0 < T := by linarith
  have integral_base_eq : 4 * (T ^ 4)⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 4]
  have hb := bin_entropy_le_three_sqrt h0 (hx.trans integral_base_eq)
  have hsx : √x ≤ 2 / T ^ 2 := by
    calc √x ≤ √(4 * (T ^ 4)⁻¹) := Real.sqrt_le_sqrt hx
      _ = 2 / T ^ 2 := by
        rw [show 4 * (T ^ 4)⁻¹ = (2 / T ^ 2) ^ 2 by field_simp; ring]
        exact Real.sqrt_sq (by positivity)
  have h_loc_6446 : x * T ≤ 3 / T ^ 2 := by
    calc x * T ≤ 4 * (T ^ 4)⁻¹ * T := mul_le_mul_of_nonneg_right hx adj_101.le
      _ = 4 / T ^ 3 := by field_simp
      _ ≤ 3 / T ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos adj_101 2]
  unfold exists_uniform_approximation_exponent
  calc √(Real.binEntropy x + x * T) ≤ √((3 / T) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have : (3 / T) ^ 2 = 6 / T ^ 2 + 3 / T ^ 2 := by field_simp; ring
        rw [this]
        have : 3 * √x ≤ 6 / T ^ 2 := by
          calc 3 * √x ≤ 3 * (2 / T ^ 2) := by gcongr
            _ = 6 / T ^ 2 := by ring
        linarith
    _ = 3 / T := Real.sqrt_sq (by positivity)

private theorem lex_product_le_inv_scale {τ S T : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ τ) (hτ : τ ≤ 2 * (T ^ 3)⁻¹)
    (hS0 : 0 ≤ S) (hS : S ≤ T) : int_to_lex_product τ S ≤ 3 / T := by
  have adj_101 : 0 < T := by linarith
  have neg_three_quarters_lt_im : τ ^ ((3 : ℝ) / 4) ≤ 2 / T ^ 2 := by
    have hp : (τ ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = τ ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
      norm_num
    have h_loc_9253 : τ ^ (3 : ℕ) ≤ (2 / T ^ 2) ^ (4 : ℕ) := by
      calc τ ^ (3 : ℕ) ≤ (2 * (T ^ 3)⁻¹) ^ (3 : ℕ) := pow_le_pow_left₀ h0 hτ 3
        _ = 8 / T ^ 9 := by field_simp; ring
        _ ≤ 16 / T ^ 8 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (0:ℝ) < T ^ 8 := by positivity
          nlinarith
        _ = (2 / T ^ 2) ^ (4 : ℕ) := by field_simp; ring
    rw [← hp] at h_loc_9253
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h_loc_9253
  have h_mem_1138 : τ * S ≤ 2 / T ^ 2 := by
    calc τ * S ≤ 2 * (T ^ 3)⁻¹ * T := mul_le_mul hτ hS hS0 (by positivity)
      _ = 2 / T ^ 2 := by field_simp
  unfold int_to_lex_product
  calc √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ √((3 / T) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have : (3 / T) ^ 2 = 9 / T ^ 2 := by ring
        rw [this]
        have : (0:ℝ) ≤ 1 / T ^ 2 := by positivity
        have differential_control_of_integrality : 3 * (2 / T ^ 2) + 2 / T ^ 2 = 8 / T ^ 2 := by ring
        have field_condition_of_matrix_valuation : 8 / T ^ 2 ≤ 9 / T ^ 2 := by gcongr; norm_num
        linarith
    _ = 3 / T := Real.sqrt_sq (by positivity)

theorem ultrascale_sqrt_bound (hT : modular_divisibility_data_condition_1 sc) {M : ℝ} (first_period_eq : 0 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) {τ S : ℝ}
    (h_le_4907 : 0 ≤ τ) (hτ : τ ≤ 2 * M * (sc.T ^ 4)⁻¹) (hS0 : 0 ≤ S) (hS : S ≤ sc.T) :
    M * (70 * sc.e + 40 * exists_uniform_approximation_exponent (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) +
      2 * (M * (50 * sc.e + 4 * exists_uniform_approximation_exponent (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T)) + M * sc.T ^ (-10 : ℝ) +
      100 * M * √sc.T * int_to_lex_product τ S ≤ neg_mul_error_bound sc 1 * √M := by
  set T := sc.T with h_arg_14208
  have h_loc_22210 : 100 ≤ T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have he0 := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 / T := sc.linear_count_le_log_cube
  have h_loc_337 := sc.tau_pos
  have h_mem_2368 : sc.τ ≤ (T ^ 4)⁻¹ / 2 := by
    have h1 : sc.e ≤ 1 / 100 := he1.trans (by rw [div_le_div_iff₀ adj_101 (by norm_num)]; linarith)
    have h4 : sc.e ^ 4 ≤ 1 / 2 := by
      have : sc.e ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ he0.le h1 4
      linarith [show ((1:ℝ) / 100) ^ 4 ≤ 1 / 2 by norm_num]
    calc sc.τ ≤ (sc.e / T) ^ 4 := sc.tau_eq_1
      _ = sc.e ^ 4 * (T ^ 4)⁻¹ := by rw [div_pow, div_eq_mul_inv]
      _ ≤ 1 / 2 * (T ^ 4)⁻¹ := by gcongr
      _ = (T ^ 4)⁻¹ / 2 := by ring
  have h_ne_zero_1243 : (T ^ 10)⁻¹ ≤ (T ^ 4)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by norm_num))
  have dimension_eq : exists_uniform_approximation_exponent (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T ≤ 3 / T :=
    approximation_error_le h_loc_22210 (by positivity) (by linarith)
  have dimension_eq_1 : exists_uniform_approximation_exponent (2 * (T ^ 4)⁻¹ + sc.τ) T ≤ 3 / T :=
    approximation_error_le h_loc_22210 (by positivity) (by linarith)
  have h_loc_24786 : T ^ (-10 : ℝ) ≤ 1 / T := by
    calc T ^ (-10 : ℝ) ≤ T ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = 1 / T := by rw [Real.rpow_neg_one, one_div]
  have h_loc_11725 : M ≤ T := hM.trans (by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = T := Real.rpow_one T)
  have h_loc_9253 : τ ≤ 2 * (T ^ 3)⁻¹ := by
    calc τ ≤ 2 * M * (T ^ 4)⁻¹ := hτ
      _ ≤ 2 * T * (T ^ 4)⁻¹ := by gcongr
      _ = 2 * (T ^ 3)⁻¹ := by field_simp
  have hK : int_to_lex_product τ S ≤ 3 / T := lex_product_le_inv_scale h_loc_22210 h_le_4907 h_loc_9253 hS0 hS
  set r := √T with h_arg_5195
  have hr0 : 0 < r := Real.sqrt_pos.2 adj_101
  have h_loc_5812 : r * r = T := Real.mul_self_sqrt adj_101.le
  have hr1 : 1 ≤ r := by
    rw [h_arg_5195, show (1:ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt pol_110
  have hsum : M * (70 * sc.e + 40 * exists_uniform_approximation_exponent (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T) +
      2 * (M * (50 * sc.e + 4 * exists_uniform_approximation_exponent (2 * (T ^ 4)⁻¹ + sc.τ) T)) + M * T ^ (-10 : ℝ) +
      100 * M * r * int_to_lex_product τ S ≤ 615 * M / r := by
    have a1 : M * (70 * sc.e + 40 * exists_uniform_approximation_exponent (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T) ≤ M * (190 / T) := by
      apply mul_le_mul_of_nonneg_left _ first_period_eq
      have : 70 * sc.e ≤ 70 / T := by
        calc 70 * sc.e ≤ 70 * (1 / T) := by gcongr
          _ = 70 / T := by ring
      have : 40 * exists_uniform_approximation_exponent (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T ≤ 120 / T := by
        calc 40 * exists_uniform_approximation_exponent (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T ≤ 40 * (3 / T) := by gcongr
          _ = 120 / T := by ring
      have : (190 : ℝ) / T = 70 / T + 120 / T := by ring
      linarith
    have a2 : 2 * (M * (50 * sc.e + 4 * exists_uniform_approximation_exponent (2 * (T ^ 4)⁻¹ + sc.τ) T)) ≤ M * (124 / T) := by
      have : 50 * sc.e + 4 * exists_uniform_approximation_exponent (2 * (T ^ 4)⁻¹ + sc.τ) T ≤ 62 / T := by
        have evr_100 : 50 * sc.e ≤ 50 * (1 / T) := by gcongr
        have blm_100 : 4 * exists_uniform_approximation_exponent (2 * (T ^ 4)⁻¹ + sc.τ) T ≤ 4 * (3 / T) := by gcongr
        have : (62 : ℝ) / T = 50 * (1 / T) + 4 * (3 / T) := by ring
        linarith
      have := mul_le_mul_of_nonneg_left this first_period_eq
      have e : M * (124 / T) = 2 * (M * (62 / T)) := by ring
      linarith
    have a3 : M * T ^ (-10 : ℝ) ≤ M * (1 / T) := mul_le_mul_of_nonneg_left h_loc_24786 first_period_eq
    have le_one_sub_inv_mul : 100 * M * r * int_to_lex_product τ S ≤ 100 * M * r * (3 / T) := by
      apply mul_le_mul_of_nonneg_left hK; positivity
    have hT' : T = r * r := h_loc_5812.symm
    have c1 : M * (190 / T) + M * (124 / T) + M * (1 / T) = 315 * M / r * (1 / r) := by
      rw [hT']; field_simp; ring
    have c2 : 100 * M * r * (3 / T) = 300 * M / r := by rw [hT']; field_simp; ring
    have curve_point_vanishing_of_fiber_hypotheses : 315 * M / r * (1 / r) ≤ 315 * M / r := by
      have : 0 ≤ 315 * M / r := by positivity
      have : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact hr1
      nlinarith
    have integer_ring_criterion_of_saturation : (615 : ℝ) * M / r = 315 * M / r + 300 * M / r := by ring
    linarith
  refine hsum.trans ?_
  have hm0 : 0 ≤ √M := Real.sqrt_nonneg M
  have hm : √M ≤ T ^ (1 / 2000 : ℝ) := by
    calc √M ≤ √(T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = T ^ (1 / 2000 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul adj_101.le]; norm_num
  have h_loc_23668 : (615 : ℝ) ≤ T ^ (997 / 6000 : ℝ) := by
    have h_loc_15676 : (615 : ℝ) ^ 7 ≤ T := by
      have h_le_6587 : (615 : ℝ) ^ 7 ≤ 10 ^ 20 := by norm_num
      have h_loc_17096 : (10 : ℝ) ^ 20 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      exact h_le_6587.trans (h_loc_17096.trans hT.1)
    calc (615 : ℝ) = ((615 : ℝ) ^ 7) ^ ((7 : ℕ)⁻¹ : ℝ) := by
          rw [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
      _ ≤ T ^ ((7 : ℕ)⁻¹ : ℝ) := Real.rpow_le_rpow (by positivity) h_loc_15676 (by positivity)
      _ ≤ T ^ (997 / 6000 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hlo_102 : 615 * √M ≤ T ^ (-(1 / 3) : ℝ) * r := by
    have hr' : r = T ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow T
    have h_lt_382 : T ^ (-(1 / 3) : ℝ) * r = T ^ (1 / 2000 : ℝ) * T ^ (997 / 6000 : ℝ) := by
      rw [hr', ← Real.rpow_add adj_101, ← Real.rpow_add adj_101]; norm_num
    rw [h_lt_382]
    calc 615 * √M ≤ 615 * T ^ (1 / 2000 : ℝ) := by gcongr
      _ = T ^ (1 / 2000 : ℝ) * 615 := by ring
      _ ≤ T ^ (1 / 2000 : ℝ) * T ^ (997 / 6000 : ℝ) := by gcongr
  have hlo_101 : neg_mul_error_bound sc 1 = T ^ (-(1 / 3) : ℝ) := by
    unfold neg_mul_error_bound; rw [pow_one]
  rw [hlo_101]
  have h_monic_27 : M = √M * √M := (Real.mul_self_sqrt first_period_eq).symm
  calc 615 * M / r = (615 * √M) * √M / r := by rw [mul_assoc 615 (√M) (√M), ← h_monic_27]
    _ ≤ (T ^ (-(1 / 3) : ℝ) * r) * √M / r := by gcongr
    _ = T ^ (-(1 / 3) : ℝ) * √M := by field_simp




private theorem dist_foldr_add_le_sum {A : DenseRationalPlaceSystem} {ι : Type} (l : List ι) (u v : ι → A.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)

private theorem dist_finset_sum_le_sum {A : DenseRationalPlaceSystem} {ι : Type} (s : Finset ι) (u v : ι → A.M.F) :
    dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  exact dist_foldr_add_le_sum _ _ _

private theorem residual_disagreement_mass_le {m : ℕ} (X X' : characteristic_locus → ZMod m) :
    thi_100 (fun ω => exists_uniform_adjoint_residual_bound X ω ≠ exists_uniform_adjoint_residual_bound X' ω) ≤ thi_100 (fun ω => X ω ≠ X' ω) :=
  Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono fun ω h heq => h (by unfold exists_uniform_adjoint_residual_bound; rw [heq])

private theorem approximation_exponent_le_3 (hT : modular_divisibility_data_condition_1 sc) {τ S : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 4) (hS : 0 ≤ S) :
    20 * sc.e + 20 * exists_uniform_approximation_exponent (2 * τ + 2 * sc.τ) sc.T ≤ sc.T ^ (-10 : ℝ) + 100 * √sc.T * int_to_lex_product τ S := by
  have h_loc_22993 : (1000 : ℝ) ≤ sc.T := le_trans (by
    rw [show (1000 : ℝ) = 10 ^ 3 by norm_num]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_ne_zero_1243 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
  set u : ℝ := (sc.T ^ 10)⁻¹ with h_arg_6372
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 1000 := by
    rw [h_arg_6372, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hu : sc.T ^ (-10 : ℝ) = u := by
    rw [Real.rpow_neg adj_101.le]; norm_cast
  have he : sc.e ≤ u ^ 2 := by
    have h := hT.2.2
    rw [Real.rpow_neg adj_101.le] at h
    have : sc.T ^ (20 : ℝ) = (sc.T ^ 10) ^ 2 := by
      rw [← pow_mul]; norm_cast
    rw [this, ← inv_pow] at h
    exact h
  have he0 : 0 < sc.e := sc.ramification_index_pos
  have hs0 : 0 < sc.τ := sc.tau_pos
  have lie_weight_generator : sc.τ ≤ sc.e ^ 4 := by
    refine sc.tau_eq_1.trans (pow_le_pow_left₀ (by positivity) ?_ 4)
    exact div_le_self he0.le (by linarith)
  have h_loc_23778 : sc.τ * sc.T ≤ sc.e ^ 4 := by
    have h1 := sc.tau_eq_1
    have h2 : (sc.e / sc.T) ^ 4 * sc.T ≤ sc.e ^ 4 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : sc.T ≤ sc.T ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith [pow_pos he0 4]
    nlinarith
  have h_loc_8506 : 0 ≤ 3 * τ ^ ((3 : ℝ) / 4) + τ * S := by positivity
  rw [hu]
  by_cases h_mem_2368 : τ ≤ sc.τ
  · have hx0 : 0 ≤ 2 * τ + 2 * sc.τ := by positivity
    have hx : 2 * τ + 2 * sc.τ ≤ 4 * u ^ 8 := by
      have : sc.e ^ 4 ≤ (u ^ 2) ^ 4 := pow_le_pow_left₀ he0.le he 4
      nlinarith
    have h_le_8244 : u ^ 8 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have hx12 : 2 * τ + 2 * sc.τ ≤ 1 / 2 := by nlinarith [pow_pos hu0 2]
    have hb := com_125.bin_entropy_le_three_sqrt             hx0 hx12
    have hsq : √(2 * τ + 2 * sc.τ) ≤ 2 * u ^ 4 := by
      rw [show 2 * u ^ 4 = √((2 * u ^ 4) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h_loc_6446 : (2 * τ + 2 * sc.τ) * sc.T ≤ 4 * u ^ 8 := by
      have : sc.e ^ 4 ≤ (u ^ 2) ^ 4 := pow_le_pow_left₀ he0.le he 4
      nlinarith [mul_le_mul_of_nonneg_right h_mem_2368 adj_101.le]
    have hf : exists_uniform_approximation_exponent (2 * τ + 2 * sc.τ) sc.T ≤ u / 40 := by
      unfold exists_uniform_approximation_exponent
      rw [show u / 40 = √((u / 40) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      refine Real.sqrt_le_sqrt ?_
      have h4 : u ^ 8 ≤ u ^ 4 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
      have h42 : u ^ 4 ≤ u ^ 2 / 16000 := by
        have : u ^ 2 ≤ 1 / 16000 := by nlinarith
        nlinarith [pow_pos hu0 2]
      nlinarith
    have hk : 0 ≤ 100 * √sc.T * int_to_lex_product τ S := by unfold int_to_lex_product; positivity
    nlinarith [mul_le_mul_of_nonneg_right hu1 hu0.le]
  · replace h_mem_2368 := not_le.1 h_mem_2368
    have h_loc_13876 : 0 < τ := lt_trans hs0 h_mem_2368
    have hx0 : 0 ≤ 2 * τ + 2 * sc.τ := by positivity
    have h_le_4468 : 2 * τ + 2 * sc.τ ≤ 4 * τ := by linarith
    have hx1 : 2 * τ + 2 * sc.τ ≤ 1 := by linarith
    have hb := com_125.bin_entropy_le_three_mul_rpow hx0 hx1
    have hr1 : (2 * τ + 2 * sc.τ) ^ ((3 : ℝ) / 4) ≤ 4 * τ ^ ((3 : ℝ) / 4) := by
      refine (Real.rpow_le_rpow hx0 h_le_4468 (by norm_num)).trans ?_
      rw [Real.mul_rpow (by norm_num) h0]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 4 by norm_num) (show (3 : ℝ) / 4 ≤ 1 by norm_num)
      simpa using this
    have hr : τ ≤ τ ^ ((3 : ℝ) / 4) := by
      have := Real.rpow_le_rpow_of_exponent_ge h_loc_13876 (by linarith : τ ≤ 1) (show ((3 : ℝ) / 4) ≤ 1 by norm_num)
      simpa using this
    have hf : exists_uniform_approximation_exponent (2 * τ + 2 * sc.τ) sc.T ≤ 5 * √sc.T * int_to_lex_product τ S := by
      unfold exists_uniform_approximation_exponent int_to_lex_product
      have heq : √(25 * sc.T * (3 * τ ^ ((3 : ℝ) / 4) + τ * S)) =
          5 * √sc.T * √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← heq]
      refine Real.sqrt_le_sqrt ?_
      have hrp : 0 ≤ τ ^ ((3 : ℝ) / 4) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hr adj_101.le, mul_nonneg h0 hS, mul_nonneg adj_101.le (mul_nonneg h0 hS)]
    have h_loc_13501 : 20 * sc.e ≤ u := by nlinarith
    linarith

theorem invariant_pair_scale_estimate (hT : modular_divisibility_data_condition_1 sc) {Q₀ : σ → ℕ} [∀ α, NeZero (Q₀ α)] {a : σ → ℕ → ℝ → ℝ≥0}
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_loc_21966 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J₀ : ∀ α, w.InvariantPairApproximation sc (Q₀ α) (a α)) {S : ℝ}
    (hS : ∑ α, Real.log (Q₀ α) ≤ S) :
    dist_le_of_observable_family_close (Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100) S (100 * Fintype.card σ * √sc.T)
      (Fintype.card σ * sc.T ^ (-10 : ℝ)) := by
  intro X X' hX hX' τ h_le_4907 hτ1 hpr
  have hS0 : 0 ≤ S := le_trans (Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _) hS
  have first_period_eq : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_loc_23778 : 1 ≤ √sc.T := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt pol_110
  have matrix_comparison_of_local_data : 0 ≤ int_to_lex_product τ S := Real.sqrt_nonneg _
  have h_mem_894 : 0 ≤ sc.T ^ (-10 : ℝ) := Real.rpow_nonneg (by linarith) _
  have height_bound_scaled_monomial : dist ((Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100).Y X)
      ((Inv_100.wei_100 fun α => (J₀ α).toEquivariantApproximation.toInv_100).Y X') ≤
      ∑ α, dist ((J₀ α).Y fun o => X o α) ((J₀ α).Y fun o => X' o α) :=
    dist_finset_sum_le_sum _ _ _
  by_cases hτ : τ ≤ 1 / 4
  · obtain ⟨h_loc_20584, -⟩ := (joint_iff_marginals_and_independence (E := fun α ω => X ω α)).1 hX
    obtain ⟨h_loc_6201, -⟩ := (joint_iff_marginals_and_independence (E := fun α ω => X' ω α)).1 hX'
    have eve_101 : ∀ α, dist ((J₀ α).Y fun o => X o α) ((J₀ α).Y fun o => X' o α) ≤
        20 * sc.e + 20 * exists_uniform_approximation_exponent (2 * τ + 2 * sc.τ) sc.T := fun α =>
      FlatUltrafilterModel.InvariantPairApproximation.invariant_pair_approximation_comparison w (J₀ α) (J₀ α) (h_loc_20584 α) (h_loc_6201 α) hτ
        ((residual_disagreement_mass_le _ _).trans ((Ari_102.PrimeLocalAnalysis.ResidueSums.event_functional_mono fun ω h heq => h (congrFun heq α)).trans hpr))
    calc _ ≤ _ := height_bound_scaled_monomial
      _ ≤ ∑ _α : σ, (20 * sc.e + 20 * exists_uniform_approximation_exponent (2 * τ + 2 * sc.τ) sc.T) := Finset.sum_le_sum fun α _ => eve_101 α
      _ = Fintype.card σ * (20 * sc.e + 20 * exists_uniform_approximation_exponent (2 * τ + 2 * sc.τ) sc.T) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Fintype.card σ * (sc.T ^ (-10 : ℝ) + 100 * √sc.T * int_to_lex_product τ S) :=
        mul_le_mul_of_nonneg_left (approximation_exponent_le_3 hT h_le_4907 hτ hS0) first_period_eq
      _ = _ := by ring
  · replace hτ := not_le.1 hτ
    by_cases hM : Fintype.card σ = 0
    · have : IsEmpty σ := Fintype.card_eq_zero_iff.1 hM
      refine height_bound_scaled_monomial.trans ?_
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      positivity
    · have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hM
      have orbit_height := scale_estimate_of_card_and_log_bounds hT hσ h_loc_21966 J₀ hS X X' hX hX' τ h_le_4907 hτ1 hpr
      have hr : τ ≤ τ ^ ((3 : ℝ) / 4) := by
        have := Real.rpow_le_rpow_of_exponent_ge (by linarith : (0 : ℝ) < τ) hτ1
          (show ((3 : ℝ) / 4) ≤ 1 by norm_num)
        simpa using this
      have hk : 1 / 2 ≤ int_to_lex_product τ S := by
        unfold int_to_lex_product
        rw [show (1 / 2 : ℝ) = √(1 / 4) by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg h_le_4907 hS0])
      have he1 : neg_mul_error_bound sc 1 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num)
      have he0 : 0 ≤ neg_mul_error_bound sc 1 := Real.rpow_nonneg (by linarith) _
      have h_mem_1607 : √(Fintype.card σ : ℝ) ≤ Fintype.card σ := by
        rw [Real.sqrt_le_left first_period_eq]; nlinarith
      have h_loc_15991 : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
      refine orbit_height.trans ?_
      have h1 : neg_mul_error_bound sc 1 * √(Fintype.card σ : ℝ) ≤ Fintype.card σ :=
        (mul_le_of_le_one_left h_loc_15991 he1).trans h_mem_1607
      nlinarith [mul_le_mul_of_nonneg_left h_loc_23778 (mul_nonneg first_period_eq matrix_comparison_of_local_data), mul_nonneg first_period_eq h_mem_894]


end ExtendedRiemannHypothesis_1.ModularMeasure_11
