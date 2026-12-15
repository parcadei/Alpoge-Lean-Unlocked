module

public import P.GaloisPrimeWeight_M29208
public import P.FiniteWeightNonneg_M64448
public import P.DyadicFloorBounds_M84919

@[expose] public section

namespace com_125

open Real MeasureTheory Filter Topology NumberField


variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

theorem tendsto_const_div_log_nhds_gt_zero {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => b / Real.log x) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa [div_eq_mul_inv] using (Real.tendsto_log_atTop.inv_tendsto_atTop).const_mul b
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_pos hb (Real.log_pos hx)

theorem exceptional_primes_condition : reciprocal_sum_power_interval_condition (exceptional_primes L) := by
  classical
  intro A hA
  obtain ⟨K, hK⟩ := galois_prime_sum_log_asymptotic L
  obtain ⟨C, hC, h_lt_236⟩ := prime_log_sum_le_inv
  set n : ℝ := (Module.finrank ℚ L : ℝ) with hn
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact_mod_cast Module.finrank_pos
  set K₀ := max K 0 with hK₀
  set M := rexp (3 * n + 2 * K₀) with hM
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  have first_period_eq : 0 < M := by positivity
  set a := 1 / (M * rexp 1 * C * A) with ha
  have ha0 : 0 < a := by positivity
  set B := C / a + 1 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨B, 1, one_pos, ?_⟩
  have t1 := tendsto_const_div_log_nhds_gt_zero ha0
  have t2 := tendsto_const_div_log_nhds_gt_zero (mul_pos first_period_eq ha0)
  have matrix_submodule_bound_combined := tendsto_const_div_log_nhds_gt_zero (by positivity : (0 : ℝ) < 1 / A)
  filter_upwards [t1.eventually hK, t2.eventually hK, t1.eventually h_lt_236, matrix_submodule_bound_combined.eventually h_lt_236,
    eventually_gt_atTop 1] with x h1 h2 h3 h4 hx
  have h_le_2154 : 0 < Real.log x := Real.log_pos hx
  set ε := a / Real.log x with hε
  have hε0 : 0 < ε := div_pos ha0 h_le_2154
  have h_le_1498 : M * a / Real.log x = M * ε := by rw [hε, mul_div_assoc]
  have hη : 1 / A / Real.log x = 1 / (A * Real.log x) := by rw [div_div]
  rw [h_le_1498] at h2
  rw [hη] at h4
  set φ₁ := ∑' m, continuity_tolerance L ε m
  set φ₂ := ∑' m, continuity_tolerance L (M * ε) m
  have h_le_2254 : Real.log (1 / (M * ε)) = Real.log (1 / ε) - Real.log M := by
    rw [show 1 / (M * ε) = (1 / ε) / M by field_simp, Real.log_div (by positivity) first_period_eq.ne']
  have hdiff : 3 ≤ φ₁ - φ₂ := by
    have h_le_912 : Real.log M = 3 * n + 2 * K₀ := Real.log_exp _
    have a1 := (abs_le.mp h1).1
    have a2 := (abs_le.mp h2).2
    rw [h_le_2254, h_le_912] at a2
    have h_le_7632 : K ≤ K₀ := le_max_left _ _
    have : 3 * n ≤ n * (φ₁ - φ₂) := by nlinarith
    nlinarith
  have hs1 := summable_number_field_weight L hε0
  have det_eq_weight_two_minor := summable_number_field_weight L (mul_pos first_period_eq hε0)
  have h_mem_156 : ∀ m ∉ Finset.Icc ⌈x ^ A⌉₊ ⌊x ^ B⌋₊, prime_sum_scale L x A B m = 0 := fun m hm => by
    simp [prime_sum_scale, hm]
  have hlo_119 : Summable (prime_sum_scale L x A B) := summable_of_ne_finset_zero h_mem_156
  have hsa := (summable_prime_error (by positivity : (0 : ℝ) < 1 / (A * Real.log x))).mul_left
    (M * ε * rexp 1)
  have qua_113 := (summable_prime_error hε0).mul_left (1 / (B * Real.log x))
  have hsum : φ₁ - φ₂ ≤ M * ε * rexp 1 * ∑' m, decay_factor (1 / (A * Real.log x)) m +
      ∑' m, prime_sum_scale L x A B m + 1 / (B * Real.log x) * ∑' m, decay_factor ε m := by
    rw [← Summable.tsum_sub hs1 det_eq_weight_two_minor, ← tsum_mul_left, ← tsum_mul_left,
      ← Summable.tsum_add hsa hlo_119, ← Summable.tsum_add (hsa.add hlo_119) qua_113]
    exact Summable.tsum_le_tsum (fun m => prime_log_term_comparison L hx hA hB0 hε0 hM1 m)
      (hs1.sub det_eq_weight_two_minor) ((hsa.add hlo_119).add qua_113)
  have hei_109 : M * ε * rexp 1 * ∑' m, decay_factor (1 / (A * Real.log x)) m ≤ 1 := by
    calc M * ε * rexp 1 * ∑' m, decay_factor (1 / (A * Real.log x)) m
        ≤ M * ε * rexp 1 * (C / (1 / (A * Real.log x))) := by gcongr
      _ = 1 := by
        rw [hε, ha]
        field_simp
  have h_loc_13721 : 1 / (B * Real.log x) * ∑' m, decay_factor ε m ≤ 1 := by
    calc 1 / (B * Real.log x) * ∑' m, decay_factor ε m ≤ 1 / (B * Real.log x) * (C / ε) := by
          gcongr
      _ = C / (a * B) := by
          rw [hε]
          field_simp
      _ ≤ 1 := by
          rw [div_le_one (by positivity), hB, mul_add, mul_div_cancel₀ _ ha0.ne']
          linarith
  have hmid : ∑' m, prime_sum_scale L x A B m =
      ∑ q ∈ Finset.Icc ⌈x ^ A⌉₊ ⌊x ^ B⌋₊ with q ∈ exceptional_primes L, (1 : ℝ) / q := by
    rw [tsum_eq_sum h_mem_156, Finset.sum_filter]
    exact Finset.sum_congr rfl fun m hm => by simp [prime_sum_scale, hm]
  rw [← hmid]
  linarith

open scoped Classical in
theorem exists_dense_prime_interval {A : ℝ} (hA : 0 < A) :
    ∃ B c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, ∃ Y : ℝ, x ^ A ≤ Y ∧ Y ≤ x ^ B ∧
      c * Y ≤ ∑ p ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊ with p ∈ exceptional_primes L, Real.log p := by
  obtain ⟨B', c', hc', exi_115⟩ := exceptional_primes_condition L A hA
  set D := max (B' - A) 0 / Real.log 2 with hD
  have hD0 : 0 ≤ D := div_nonneg (le_max_right _ _) (Real.log_nonneg one_le_two)
  refine ⟨B', A * c' / (D + 1), by positivity, ?_⟩
  filter_upwards [exi_115, eventually_ge_atTop (rexp 1)] with x hx hxe
  have hx1 : 1 < x := lt_of_lt_of_le (by linarith [Real.exp_one_gt_d9]) hxe
  have h_le_2154 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hxe
  have hx0 : 1 ≤ x ^ A := Real.one_le_rpow hx1.le hA.le
  have h_loc_12507 : x ^ A ≤ x ^ B' := by
    obtain ⟨q, hq⟩ := Finset.nonempty_of_sum_ne_zero (by linarith : (∑ q ∈ Finset.Icc ⌈x ^ A⌉₊
      ⌊x ^ B'⌋₊ with q ∈ exceptional_primes L, (1 : ℝ) / q) ≠ 0)
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    calc x ^ A ≤ q := Nat.ceil_le.mp hq.1.1
      _ ≤ x ^ B' := (Nat.le_floor_iff (by positivity)).mp hq.1.2
  obtain ⟨j, h_mem_362, h_loc_15354, h_arg_11912⟩ := exists_dyadic_reciprocal_mass (exceptional_primes L) hx0 h_loc_12507 hx
  set J := ⌊Real.logb 2 (x ^ B' / x ^ A)⌋₊ with blo_104
  set Y := (2 : ℝ) ^ j * x ^ A with hY
  have h_mem_956 : x ^ A ≤ Y := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
  have h_le_6454 : 1 ≤ Y := hx0.trans h_mem_956
  refine ⟨Y, h_mem_956, h_loc_15354, ?_⟩
  have h_loc_3706 : A * Real.log x ≤ Real.log Y := by
    rw [← Real.log_rpow (by linarith)]
    exact Real.log_le_log (by positivity) h_mem_956
  have h_le_7274 : (J : ℝ) + 1 ≤ (D + 1) * Real.log x := by
    have h_loc_16624 : Real.logb 2 (x ^ B' / x ^ A) = (B' - A) * Real.log x / Real.log 2 := by
      rw [Real.logb, Real.log_div (by positivity) (by positivity),
        Real.log_rpow (by linarith), Real.log_rpow (by linarith)]
      ring
    have h1 : (J : ℝ) ≤ D * Real.log x := by
      calc (J : ℝ) ≤ Real.logb 2 (x ^ B' / x ^ A) :=
            Nat.floor_le (Real.logb_nonneg one_lt_two ((one_le_div (by positivity)).mpr h_loc_12507))
        _ = (B' - A) * Real.log x / Real.log 2 := h_loc_16624
        _ ≤ max (B' - A) 0 * Real.log x / Real.log 2 := by
            gcongr
            exact le_max_left _ _
        _ = D * Real.log x := by
            rw [hD]
            ring
    nlinarith
  have h_loc_16021 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  calc A * c' / (D + 1) * Y = Y * (A * Real.log x) * (c' / ((D + 1) * Real.log x)) := by
        field_simp
    _ ≤ Y * Real.log Y * (c' / ((J : ℝ) + 1)) := by
        gcongr
        exact mul_nonneg (by positivity) (Real.log_nonneg h_le_6454)
    _ ≤ Y * Real.log Y * ∑ q ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊ with q ∈ exceptional_primes L, (1 : ℝ) / q := by
        gcongr
        exact mul_nonneg (by positivity) (Real.log_nonneg h_le_6454)
    _ ≤ _ := reciprocal_to_log_mass (exceptional_primes L) h_le_6454

end com_125
