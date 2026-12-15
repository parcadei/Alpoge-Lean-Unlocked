module
public import P.GaloisCongruenceAndLocalMeasureEstimat_M83155
public import P.GaloisMeasureCondition_M50202
public import P.PrimeWeightEstimateMono_M12170
public import P.LocalPrimeMeasureBound_M91053
public import P.LocalMeasureErrorEstimate_M73312
public import P.BoundedMultiplierOfCellBounds_M46026
public import P.EvalWeightedHomogeneousScale_M55214
public import P.ThresholdNonneg_M81228
public import P.WeightedLowerBoundLeOne_M89322
public import P.PrimeParameterGrowthBound_M19309
public import P.PrimeParameterGrowthBound_M15633

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem galois_measure_condition_of_log (h : galois_congruence_and_local_measure_estimates L) : galois_measure_condition L := by
  obtain ⟨c₀, hc₀⟩ := h
  refine ⟨c₀ + 45, ?_⟩
  intro w ω β S G iterated_ratio_closure z lam Y n B N k q _ hreg extension_size_le h_loc_5707 hL2 h_loc_3728 h_loc_10339 h_loc_10063 submodule_independence h_le_952 hnS h_le_7064 h_mem_2526 exists_compatible_local_transform h_loc_2689 h_loc_18329 h_loc_15316 coordinate_height_bound_one hqz
    h_mem_158
  have h_loc_5190 := hreg.1
  have h_loc_2220 : (100 : ℝ) ≤ S := h_loc_5190.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have he0 : (0 : ℝ) ≤ 1 / (2 * (B : ℝ)) := by positivity
  rcases Nat.eq_zero_or_pos N with rfl | hN1
  · intro X hX
    have h0 : (fun (_ : Nat.Primes) (_ : Unit) => exists_uniform_auxiliary_parameters (scale_factor k lam) (1 / (2 * (B : ℝ))) 0) = 0 := by
      funext P u
      exact NonnegativeMeasures.auxiliary_parameter_zero _ _
    rw [h0]
    exact (w.prime_weight_estimate_zero ω hS0.le n _).mono (by simp) (by simp)
  have h_loc_12623 : (1 : ℝ) ≤ S ^ (c₀ + 45) := one_le_pow₀ hS1
  have val_151 : (1 : ℝ) ≤ k := h_loc_12623.trans h_mem_2526
  have matrix_comparison_of_local_data : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
  have h_mem_802 : S ^ (c₀ + 45) ≤ ((k : ℝ) * S) ^ (c₀ + 45) :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left hS0.le val_151) _
  have ht : S ^ (c₀ + 45) ≤ lam / k := h_mem_802.trans exists_compatible_local_transform
  have h_le_6593 : 0 < lam := by
    by_contra hneg
    push Not at hneg
    have : lam / k ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg (by linarith)
    linarith [pow_pos hS0 (c₀ + 45)]
  have h_loc_8229 : lam / k ≤ lam := div_le_self h_le_6593.le val_151
  have h_le_2184 : S ^ (c₀ + 45) ≤ lam := ht.trans h_loc_8229
  have h_le_5226 : (1 : ℝ) ≤ lam := h_loc_12623.trans h_le_2184
  have h_le_8660 : lam ≤ Y := (le_self_pow₀ h_le_5226 (by omega)).trans h_loc_2689
  have h_loc_6240 : S ^ (c₀ + 45) ≤ Y := h_le_2184.trans h_le_8660
  have h_le_6454 : (1 : ℝ) ≤ Y := h_le_5226.trans h_le_8660
  have h_mem_1528 : (0 : ℝ) < Y := by linarith
  have prime_condition_of_integral_matrix : (k : ℝ) * (lam / k) = lam := mul_div_cancel₀ lam (by linarith)
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra eva_108
    rw [Finset.not_nonempty_iff_eq_empty] at eva_108
    have := ω.sum_fiber_eq_sum_sigma
    rw [eva_108, Finset.sum_empty] at this
    norm_num at this
  have hfq : ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q := (h_loc_15316 ()).2
  have h_loc_6700 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
  have h_mem_1963 : ∀ P ∈ ω.S, (P : ℝ) ^ n ≤ q := by
    intro P hP
    have h1 : (0 : ℝ) ≤ (P : ℝ) ^ n := by positivity
    have h2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 4 * S ^ 20 by linarith) h1
    linarith [hfq P hP]
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by
    have h7 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast ω.seven_le_mem P₀ hP₀
    exact (one_le_pow₀ (by linarith)).trans (h_mem_1963 P₀ hP₀)
  have tan_101 : (0 : ℝ) < q := by linarith
  have h_loc_16225 : S ^ 20 ≤ (q : ℝ) := by
    have h1 : (1 : ℝ) ≤ 4 * (P₀ : ℝ) ^ n := by
      have h7 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast ω.seven_le_mem P₀ hP₀
      linarith [one_le_pow₀ (show (1 : ℝ) ≤ (P₀ : ℕ) by linarith) (n := n)]
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ S ^ 20)
    linarith [hfq P₀ hP₀]
  have h_mem_909 : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ z := by
    intro P hP
    have hP0 : (0 : ℝ) < (P : ℕ) := by exact_mod_cast (P.2.pos)
    rw [← Real.log_pow]
    exact (Real.log_le_log (by positivity) (h_mem_1963 P hP)).trans hqz
  have h_le_6587 : 20 * Real.log S ≤ z := by
    rw [show (20 : ℝ) * Real.log S = Real.log (S ^ 20) by rw [Real.log_pow]; norm_num]
    exact (Real.log_le_log (by positivity) h_loc_16225).trans hqz
  have h_loc_2500 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast ω.seven_le_mem P₀ hP₀
  have h_le_3435 : 1 ≤ Real.log (P₀ : ℕ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h_le_6265 : 1 ≤ Real.log S := by
    rw [Real.le_log_iff_exp_le hS0]
    linarith [Real.exp_one_lt_d9]
  have h_loc_12612 : (Y : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast (FlatUltrafilterModel.parameter_size_condition.card_le_pow_of_binary_map_height_bound w h_loc_5707 P₀ hP₀).1.le
  have h_loc_3706 : Real.log Y ≤ Real.log (P₀ : ℕ) := Real.log_le_log h_mem_1528 h_loc_12612
  have h_loc_24771 : (n : ℝ) * Real.log Y ≤ z :=
    (mul_le_mul_of_nonneg_left h_loc_3706 (Nat.cast_nonneg _)).trans (h_mem_909 P₀ hP₀)
  have hnz : (n : ℝ) ≤ z := by
    have h1 := h_mem_909 P₀ hP₀
    have h2 := mul_le_mul_of_nonneg_left h_le_3435 (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have h_le_8414 : 9 ≤ n := by omega
  have h_loc_10068 : (9 : ℝ) ≤ n := by exact_mod_cast h_le_8414
  have h_loc_23540 : ((c₀ + 45 : ℕ) : ℝ) * Real.log S ≤ Real.log Y := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h_loc_6240
  have h_loc_3547 : (360 : ℝ) ≤ z := by
    have hlo_139 : (40 : ℝ) ≤ ((c₀ + 45 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) c₀]
    have h1 := mul_le_mul hlo_139 h_le_6265 (by norm_num) (by positivity)
    have h2 : (40 : ℝ) ≤ Real.log Y := by linarith
    have h3 := mul_le_mul h_loc_10068 h2 (by norm_num) (Nat.cast_nonneg _)
    linarith
  have hsq : (360 : ℝ) ≤ Real.sqrt S := by linarith
  have h_le_8408 : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0.le
  have h_le_5883 : Real.sqrt S ≤ S := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.sqrt S by linarith) (Real.sqrt_nonneg S)
    linarith
  have h_le_3780 : 360 * Real.sqrt S ≤ S := by
    have := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg S)
    linarith
  have h_le_7182 : Real.log Y ≤ z := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n by linarith) (Real.log_nonneg h_le_6454)
    linarith
  have h_le_5311 : 2 ≤ Y := by
    have : (2 : ℝ) ≤ Y := le_trans (le_trans (by linarith) (le_self_pow₀ hS1 (show c₀ + 45 ≠ 0 by omega))) h_loc_6240
    exact_mod_cast this
  set bounded_range_condition : ℕ := max q ((2 * Y) ^ (n + 6)) * ⌈S ^ 20⌉₊ with h_le_7275
  have hceil : 1 ≤ ⌈S ^ 20⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  have hmax : (2 * Y) ^ (n + 6) ≤ max q ((2 * Y) ^ (n + 6)) := le_max_right _ _
  have hpow2 : 2 ≤ (2 * Y) ^ (n + 6) := by
    calc 2 ≤ 2 * Y := by omega
      _ ≤ (2 * Y) ^ (n + 6) := Nat.le_self_pow (by omega) _
  have h_le_6232 : 2 ≤ bounded_range_condition := by
    calc 2 ≤ max q ((2 * Y) ^ (n + 6)) := hpow2.trans hmax
      _ ≤ bounded_range_condition := Nat.le_mul_of_pos_right _ hceil
  have : NeZero (Y * bounded_range_condition) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have h_le_5698 : (2 * Y) ^ (n + 6) ≤ Y * bounded_range_condition := by
    calc (2 * Y) ^ (n + 6) ≤ max q ((2 * Y) ^ (n + 6)) := hmax
      _ ≤ bounded_range_condition := Nat.le_mul_of_pos_right _ hceil
      _ ≤ Y * bounded_range_condition := Nat.le_mul_of_pos_left _ (by omega)
  have h_loc_10050 : (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * bounded_range_condition : ℕ) : ℝ) := by exact_mod_cast h_le_5698
  have h_loc_5531 : Real.log ((Y * bounded_range_condition : ℕ) : ℝ) ≤ 7 * z :=
    NonnegativeMeasures.log_scale_product_le hS1 (by omega) (by exact_mod_cast tangent_size_one_of_height_axioms) (by omega) hnz h_loc_24771 hqz h_le_6587
  have h_loc_14424 : (1 : ℝ) ≤ ((Y * bounded_range_condition : ℕ) : ℝ) := by
    have : 1 ≤ Y * bounded_range_condition := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact_mod_cast this
  have h_le_7769 : 0 ≤ Real.log ((Y * bounded_range_condition : ℕ) : ℝ) := Real.log_nonneg h_loc_14424
  have h_loc_23701 : (Fintype.card w.D : ℝ) * Real.log ((Y * bounded_range_condition : ℕ) : ℝ) ≤ S / 2 :=
    LogSqrtBounds.analytic_zero_count_bound (Nat.cast_nonneg _) w.radial_contraction.finite_conjugates_of_integral_tuple w.radial_contraction.hundred hreg.2.2 h_le_7769 h_loc_5531 h_mem_158
  have hlo_172 : (q : ℝ) * S ^ 20 ≤ ((Y * bounded_range_condition : ℕ) : ℝ) := by
    have h1 : (q : ℝ) ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    have h2 : S ^ 20 ≤ ((⌈S ^ 20⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h3 : (1 : ℝ) ≤ Y := h_le_6454
    rw [h_le_7275]
    push_cast
    have h4 : (0 : ℝ) ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) := Nat.cast_nonneg _
    calc (q : ℝ) * S ^ 20 ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) * ((⌈S ^ 20⌉₊ : ℕ) : ℝ) :=
          mul_le_mul h1 h2 (by positivity) h4
      _ ≤ (Y : ℝ) * (((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) * ((⌈S ^ 20⌉₊ : ℕ) : ℝ)) :=
          le_mul_of_one_le_left (by positivity) h3
      _ = _ := by push_cast; ring
  have h_loc_10134 : w.EncodingSizeBounds ω S n (fun _ : Unit => Y * bounded_range_condition) := by
    intro _
    refine ⟨by linarith, fun P hP => ?_⟩
    calc 4 * (P : ℝ) ^ n * S ^ 20 ≤ q := hfq P hP
      _ ≤ q * S ^ 20 := le_mul_of_one_le_right tan_101.le h_loc_6700
      _ ≤ _ := hlo_172
  have hinv : (S ^ (c₀ + 45))⁻¹ ≤ (S ^ c₀)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))
  have h_loc_10325 : w.parameter_size_condition ω Y (S ^ c₀)⁻¹ := FlatUltrafilterModel.parameter_size_condition.mono w hinv h_loc_5707
  have h_le_6359 : S ^ c₀ ≤ S ^ (c₀ + 45) := pow_le_pow_right₀ hS1 (by omega)
  have h_loc_12413 : (B : ℝ) ≤ n := by exact_mod_cast (show B ≤ n by omega)
  have hBS : (B : ℝ) ≤ S := by linarith
  have h_loc_5099 : ((k : ℝ) * (lam / k)) ^ c₀ ≤ Y := by
    rw [prime_condition_of_integral_matrix]; exact (pow_le_pow_right₀ h_le_5226 (by omega)).trans h_loc_2689
  have h_le_7331 : S ^ c₀ ≤ (Y : ℝ) := h_le_6359.trans h_loc_6240
  obtain ⟨V, hR, h_arg_6180⟩ := hc₀ w β ω S G hreg Y n bounded_range_condition h_loc_10325 h_loc_10050 h_loc_23701 h_le_7331
  have h_loc_22189 := h_arg_6180 (lam / k) k B B (h_le_6359.trans ht) (h_le_6359.trans h_mem_2526) h_loc_5099 submodule_independence hBS (by omega)
  have h_loc_11054 : (0 : ℝ) < lam / k := lt_of_lt_of_le (by positivity) ht
  have h_le_3720 : Measurable (real_weight_kernel (lam / k) ((k : ℝ) * (lam / k))) := NonnegativeMeasures.measurable_real_weight_kernel _ _
  have h_loc_14981 : ∀ μ, real_weight_kernel (lam / k) ((k : ℝ) * (lam / k)) μ ≤ 1 := fun μ =>
    NonnegativeMeasures.real_weight_kernel_le_one (by rw [prime_condition_of_integral_matrix]; exact h_le_6593) μ
  have he1 : 1 / (2 * (B : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (2 : ℝ) ≤ B := by exact_mod_cast submodule_independence
    linarith
  have hB1 : 1 ≤ B := by omega
  have h_le_6114 : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := fun P hP => (h_mem_909 P hP).trans (h_mem_158.trans h_le_5883)
  have hswap := local_prime_measure_bound w (G := G) hreg hR h_le_6114
  have h_loc_9104 := prime_scale_measure_bound w (G := G) hreg hR h_le_6114
  have log_size_le : (N : ℝ) ≤ Real.sqrt S := h_le_7064
  have h_loc_15806 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have polynomial_relations : 4 * (N : ℝ) + 2 ≤ S := by linarith
  have hz : ∀ r < N, ∀ i, B ≤ i → ∀ μ, exists_uniform_auxiliary_parameters (real_weight_kernel (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ = 0 := by
    intro r _ i hi μ
    show (RealMeasure_1.exists_uniform_auxiliary_parameters _ _ r i).toNNReal = 0
    rw [RealMeasure_1.auxiliary_parameter_eq_zero (h_loc_14981 μ) hB1 r hi]
    simp
  have h_lt_1047 : ∀ r < N, ∀ i μ,
      (exists_uniform_auxiliary_parameters (real_weight_kernel (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ : ℝ) ≤ S - 1 := by
    intro r hr i μ
    have h1 := NonnegativeMeasures.auxiliary_parameter_le_quarter h_loc_14981 he0 r i μ
    have h2 : (r : ℝ) ≤ N := by exact_mod_cast hr.le
    linarith
  have hlip : ∀ r < N, ∀ i μ μ', 0 < μ → 0 < μ' →
      |(exists_uniform_auxiliary_parameters (real_weight_kernel (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ : ℝ) -
        exists_uniform_auxiliary_parameters (real_weight_kernel (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r i μ'| ≤
        S * |Real.log μ - Real.log μ'| := by
    intro r hr i μ μ' hμ hμ'
    have h1 := NonnegativeMeasures.kernel_parameters_log_lipschitz (lam := (k : ℝ) * (lam / k)) h_loc_11054 (by rw [prime_condition_of_integral_matrix]; exact h_loc_8229) he0 r i hμ hμ'
    have h2 : (r : ℝ) ≤ N := by exact_mod_cast hr.le
    have h3 : (r : ℝ) / 2 ≤ S := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))
  have h_loc_3113 : ∀ r < N, w.SublatticeShiftAndTailConditions ω S n
      (fun _ => ![exists_uniform_auxiliary_parameters (real_weight_kernel (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r,
        exists_uniform_auxiliary_parameters (real_weight_kernel (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r]) V := by
    intro r hr
    refine ⟨?_, ?_, fun P hP => ⟨?_, ?_, h_le_6114 P hP, ?_⟩⟩
    · exact fun α => hR.1 α
    · simp; linarith
    · intro α
      fin_cases α <;> exact NonnegativeMeasures.auxiliary_parameters_nonnegative h_le_3720 h_loc_14981 hB1 r (by omega)
    · intro α m μ
      fin_cases α <;> (simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [h_lt_1047 r hr m μ])
    · obtain ⟨E, hE, -⟩ := hR.2.2.2 P hP
      exact ⟨E, hE⟩
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_loc_12342 : 0 ≤ (Fintype.card w.D : ℝ) * Real.log ((Y * bounded_range_condition : ℕ) : ℝ) := mul_nonneg has_matrix_derivative_at_ratio h_le_7769
  obtain ⟨hc, h_arg_3144⟩ : ∃ x : ℝ, x = S ^ 30 + 4 * w.extension_set_of_finset * lam * (40 * Real.sqrt (2 * (Fintype.card w.D : ℝ) *
      Real.log ((Y * bounded_range_condition : ℕ) : ℝ) + 2) * (1 + Real.log (Real.sqrt (2 * (Fintype.card w.D : ℝ) *
      Real.log ((Y * bounded_range_condition : ℕ) : ℝ) + 2) * G ^ 2)) + 4) ^ 2 * Real.log (2 * (Y : ℝ) ^ 2) := ⟨_, rfl⟩
  have hσ1 : 1 ≤ Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * bounded_range_condition : ℕ) : ℝ) + 2) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_loc_10511 : Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * bounded_range_condition : ℕ) : ℝ) + 2) ≤ S := by
    rw [Real.sqrt_le_iff]
    have := mul_le_mul_of_nonneg_right h_loc_2220 hS0.le
    exact ⟨hS0.le, by rw [sq]; linarith⟩
  have h_loc_9836 : (100 : ℝ) ≤ w.extension_set_of_finset := w.radial_contraction.hundred
  have h_loc_15926 : (0 : ℝ) ≤ w.extension_set_of_finset := by linarith
  have log_height_linear_family : 0 ≤ hc := by
    rw [h_arg_3144]
    have h_le_7710 : (1 : ℝ) ≤ (Y : ℝ) ^ 2 := one_le_pow₀ h_le_6454
    have : 0 ≤ Real.log (2 * (Y : ℝ) ^ 2) := Real.log_nonneg (by linarith)
    positivity
  have h_lt_1250 : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ hS1) h_loc_5190.2.1
  have h_le_2247 : S ^ 40 ≤ lam := (pow_le_pow_right₀ hS1 (by omega)).trans h_le_2184
  have h_mem_621 : w.extension_set_of_finset ≤ S := by
    have : w.extension_set_of_finset ≤ w.extension_set_of_finset ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    linarith [hreg.2.2]
  have h_mem_412 : (N : ℝ) * (hc + S ^ 30) + S ^ 30 + 2 * S ^ 30 ≤ 10 ^ 7 * N * lam * z * S ^ 5 := by
    rw [h_arg_3144]
    exact LogSqrtBounds.prime_parameter_growth_bound h_loc_15806 h_loc_2220 h_lt_1250 (by linarith) (by linarith [Real.log_le_sub_one_of_pos hS0])
      h_loc_5190.2.2.1 (by linarith) h_le_6454 coordinate_height_bound_one h_mem_158 h_loc_14424 h_loc_5531 h_le_2247 has_matrix_derivative_at_ratio w.radial_contraction.finite_conjugates_of_integral_tuple (by linarith) h_mem_621
  have hHL : (N : ℝ) * (hc + S ^ 30) + S ^ 30 + 2 * S ^ 30 ≤ 10 ^ 7 * N * lam * z * iterated_ratio_closure ^ 5 := by
    rw [h_arg_3144]
    exact LogSqrtBounds.prime_parameter_growth_bound h_loc_15806 h_loc_2220 h_lt_1250 hL2 h_loc_3728 h_loc_10339 h_loc_10063 h_le_6454 coordinate_height_bound_one h_mem_158 h_loc_14424 h_loc_5531 h_le_2247 has_matrix_derivative_at_ratio
      w.radial_contraction.finite_conjugates_of_integral_tuple (by linarith) extension_size_le
  have h_loc_20468 : (N : ℝ) * (hc + S ^ 30) + S ^ 30 + 2 * S ^ 30 ≤ G := by
    refine h_mem_412.trans (le_trans ?_ h_loc_18329)
    have h_loc_25007 : (N : ℝ) * z ≤ S := by
      have := mul_le_mul log_size_le h_mem_158 (by linarith) (Real.sqrt_nonneg _)
      linarith
    have exc_100 : 10 ^ 7 * S ^ 6 ≤ lam ^ 2 := by
      have h1 : S ^ 80 ≤ lam ^ 2 := by
        calc S ^ 80 = (S ^ 40) ^ 2 := by ring
          _ ≤ lam ^ 2 := pow_le_pow_left₀ (by positivity) h_le_2247 2
      have h3 : (10 : ℝ) ^ 8 ≤ S ^ 4 := by
        calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
          _ ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) h_loc_2220 4
      have h4 : S ^ 4 * S ^ 6 ≤ S ^ 80 := by
        rw [← pow_add]; exact pow_le_pow_right₀ hS1 (by norm_num)
      have h5 := mul_le_mul_of_nonneg_right h3 (pow_pos hS0 6).le
      have abv_100 := pow_pos hS0 6
      linarith
    calc 10 ^ 7 * (N : ℝ) * lam * z * S ^ 5 = 10 ^ 7 * ((N : ℝ) * z) * lam * S ^ 5 := by ring
      _ ≤ 10 ^ 7 * S * lam * S ^ 5 := by gcongr
      _ = (10 ^ 7 * S ^ 6) * lam := by ring
      _ ≤ lam ^ 2 * lam := by gcongr
      _ = lam ^ 3 := by ring
  have continuous_matrix_eq : (N : ℝ) * (hc + S ^ 30) ≤ G := by linarith [pow_pos hS0 30]
  have h_loc_5706 : (k : ℝ) * (lam / k) ≤ G := by
    rw [prime_condition_of_integral_matrix]; linarith [le_self_pow₀ h_le_5226 (show 3 ≠ 0 by norm_num)]
  have h_le_6175 : Real.log (((Y ^ 2 : ℕ) : ℝ)) ≤ S := by
    push_cast
    rw [Real.log_pow]
    push_cast
    linarith [Real.sqrt_nonneg S]
  have h_le_3986 : S ^ 4 ≤ lam / k := (pow_le_pow_right₀ hS1 (by omega)).trans ht
  have h_le_5675 : ∀ r < N, ∀ B' e', 0 ≤ B' → B' ≤ G → e' ≤ 4 * r / S →
      w.prime_weight_estimate_1 ω S n (fun _ => ![exists_uniform_auxiliary_parameters (real_weight_kernel (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r,
        exists_uniform_auxiliary_parameters (real_weight_kernel (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r]) V B' e' →
      w.prime_weight_estimate_1 ω S n (fun _ => ![function_adjusted_bound (real_weight_kernel (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ)))
          (exists_uniform_auxiliary_parameters (real_weight_kernel (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r),
        adjusted_scale_bound (1 / (2 * (B : ℝ))) (exists_uniform_auxiliary_parameters (real_weight_kernel (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) r)])
        V (B' + hc) (e' + 2 / S) := by
    intro r hr B' e' hB0 h_lt_646 lie_bracket_eq_zero_of_ne hH
    have h_le_5001 : e' ≤ 3 / 2 := by
      have h2 : (r : ℝ) ≤ N := by exact_mod_cast hr.le
      have : 4 * (r : ℝ) / S ≤ 3 / 2 := by rw [div_le_iff₀ hS0]; linarith
      linarith
    have hst := w.local_measure_error_estimate hreg h_loc_22189 le_rfl h_le_3986 (by rw [prime_condition_of_integral_matrix]; exact h_loc_8229) h_loc_5706 hσ1 h_loc_10511 h_le_6175 h_le_3720 h_loc_14981 he0
      he1 (by omega) (NonnegativeMeasures.auxiliary_parameters_nonnegative h_le_3720 h_loc_14981 hB1 r le_rfl) (h_lt_1047 r hr)
      (fun i μ => NonnegativeMeasures.auxiliary_parameter_le_succ_add _ he0 r i μ) (hlip r hr) (h_loc_3113 r hr) hB0 h_lt_646 h_le_5001 hH
    refine hst.mono (le_of_eq ?_) le_rfl
    rw [h_arg_3144, prime_condition_of_integral_matrix]
    push_cast
    ring
  have h_loc_18632 := w.bounded_weight_index_estimate hreg h_le_3720 h_loc_14981 he0 he1 (by omega) hz polynomial_relations log_height_linear_family continuous_matrix_eq hswap h_loc_9104 h_le_5675
  have h_loc_4346 : prime_family_estimate ω S n (fun (_ : Nat.Primes) (_ : Unit) =>
      exists_uniform_auxiliary_parameters (real_weight_kernel (lam / k) ((k : ℝ) * (lam / k))) (1 / (2 * (B : ℝ))) N) := by
    refine ⟨fun P _ => ⟨fun _ => NonnegativeMeasures.auxiliary_parameters_nonnegative h_le_3720 h_loc_14981 hB1 N (by omega), fun _ m μ => ?_⟩, by simp; linarith, h_le_6114⟩
    have h1 := NonnegativeMeasures.auxiliary_parameter_le_quarter h_loc_14981 he0 N m μ
    linarith
  have h_loc_20222 := com_125.Field.Quantitative_1.FlatUltrafilterModel.BaseChangeCompatibility.exi_100 hreg h_loc_4346 (by simp; linarith) h_loc_10134 h_loc_15316 (fun _ => hlo_172)
    (by linarith) (by rw [div_le_one hS0]; linarith) h_loc_18632
  rw [NonnegativeMeasures.kernel_parameter_rescaling matrix_comparison_of_local_data h_le_6593 he0 N]
  intro X hX
  refine (h_loc_20222 X hX).mono ?_ ?_
  · have hLc : (10 : ℝ) ^ 7 ≤ iterated_ratio_closure ^ (c₀ + 40) := by
      calc (10 : ℝ) ^ 7 ≤ 2 ^ 24 := by norm_num
        _ ≤ 2 ^ (c₀ + 40) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ iterated_ratio_closure ^ (c₀ + 40) := pow_le_pow_left₀ (by norm_num) hL2 _
    have ten_101 : iterated_ratio_closure ^ (c₀ + 45) = iterated_ratio_closure ^ 5 * iterated_ratio_closure ^ (c₀ + 40) := by rw [← pow_add]; ring_nf
    have hpos : 0 ≤ (N : ℝ) * lam * z * iterated_ratio_closure ^ 5 := by positivity
    calc (N : ℝ) * (hc + S ^ 30) + S ^ 30 + 2 * S ^ 30 ≤ 10 ^ 7 * N * lam * z * iterated_ratio_closure ^ 5 := hHL
      _ = (N * lam * z * iterated_ratio_closure ^ 5) * 10 ^ 7 := by ring
      _ ≤ (N * lam * z * iterated_ratio_closure ^ 5) * iterated_ratio_closure ^ (c₀ + 40) := mul_le_mul_of_nonneg_left hLc hpos
      _ = N * lam * z * iterated_ratio_closure ^ (c₀ + 45) := by rw [ten_101]; ring
  · rw [← add_div, div_le_div_iff_of_pos_right hS0]
    linarith

end com_125.Field.Quantitative_1
