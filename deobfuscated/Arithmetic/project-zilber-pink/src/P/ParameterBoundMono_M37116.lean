module
public import P.GaloisMeasureCondition_M50202
public import P.GaloisMeasureCondition_M45469
public import P.EncodingBoundsInterpolate_M98603
public import P.DivCeilMulMem_M38796
public import P.ThresholdNonneg_M81228
public import P.WeightedLowerBoundLeOne_M89322
public import P.EvalWeightedHomogeneousScale_M55214
public import P.LogarithmicParameterBound_M03656
public import P.ExistsIntermediateScale_M74954

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field com_125.ExponentialGrowth

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem parameter_bound_mono {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : Unit → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.BaseChangeCompatibility ω S n a β q B e) (hB : B ≤ B')
    (he : e ≤ e') : w.BaseChangeCompatibility ω S n a β q B' e' := fun X hX => (h X hX).mono hB he

private theorem base_change_compatibility_mono_2 {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S₁ S : ℝ} {n : ℕ} {a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : Unit → ℕ} [∀ α, NeZero (q α)] {B e : ℝ} (h : w.BaseChangeCompatibility ω S₁ n a β q B e) (h₁ : 1 ≤ S₁)
    (h₂ : S₁ ≤ S) : w.BaseChangeCompatibility ω S n a β q B e := fun X hX => FlatUltrafilterModel.prime_weight_estimate_1.eval_weighted_homogeneous_scale h₁ h₂ (h X hX)

theorem galois_measure_condition_step (h : galois_measure_condition L) : galois_measure_condition_1 L := by
  obtain ⟨c, hc⟩ := h
  refine ⟨3000 * (c + 1) ^ 2 + 60000, ?_⟩
  intro w ω β S G T lo hi Y n j q _ hreg h_lt_1085 hT hTS h_loc_5707 h_loc_24771 hj hjn hlo hX hlh hY hΛ hq h_loc_17165
  set C : ℕ := 3000 * (c + 1) ^ 2 + 60000 with h_loc_13171
  have hC : 3000 * (c + 1) ^ 2 + 60000 ≤ C := le_rfl
  clear_value C
  have integral_finset : 1 ≤ C := by omega
  have h_loc_19548 : c ≤ C := by
    have : c + 1 ≤ (c + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hle_130 : (0 : ℝ) < lo := by linarith
  have hhi : (1 : ℝ) ≤ hi := by linarith
  have adj_101 : (0 : ℝ) < T := by linarith
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have h_loc_24193 : (Fintype.card w.D : ℝ) ≤ T := w.radial_contraction.finite_conjugates_of_integral_tuple.trans h_lt_1085
  have h_loc_23701 : ∀ x : ℝ, 0 ≤ x → x ≤ T ^ 12 → (Fintype.card w.D : ℝ) * x ≤ T ^ 24 := fun x hx0 hx =>
    calc (Fintype.card w.D : ℝ) * x ≤ T * T ^ 12 := mul_le_mul h_loc_24193 hx hx0 adj_101.le
      _ = T ^ 13 := by ring
      _ ≤ T ^ 24 := pow_le_pow_right₀ pol_110 (by norm_num)
  have h_le_7833 : w.extension_set_of_finset ^ 10 ≤ T ^ 24 :=
    (pow_le_pow_left₀ (by linarith [w.radial_contraction.hundred]) h_lt_1085 10).trans (pow_le_pow_right₀ pol_110 (by norm_num))
  have h_loc_1976 : w.extension_set_of_finset ≤ T ^ 2 := h_lt_1085.trans (le_self_pow₀ pol_110 (by norm_num))
  obtain ⟨h_le_3236, h_le_4595, h_loc_12477, h_loc_1340, h_le_7013⟩ := valuation_coordinate_bounds integral_finset hS hhi (hj.trans hjn) h_loc_24771 hY hq h_loc_17165
  have h_loc_10535 : (j : ℝ) ≤ T := le_trans (by exact_mod_cast hjn) h_le_4595
  obtain ⟨h_le_914, h_arg_14271, h_arg_7635, h_arg_13946, h_loc_16387, h_arg_4360, h_loc_7191, h12⟩ := scale_power_comparison_1 hC hT h_le_3236 hTS hhi h_le_7013 hS
  have h_loc_21990 : w.UltrafilterScale ω (T ^ 24) ((hi * (T ^ 24) ^ (c + 20)) ^ 3) :=
    ⟨⟨h_le_914, h_arg_14271, h_arg_7635, h_arg_13946.trans hΛ⟩, hreg.2.1, h_le_7833⟩
  obtain ⟨polynomial_valuation_data, submodule_independence, h_arg_7222, h_loc_24529, h_loc_12586, lie_bracket_eq_zero_of_ne⟩ := cubic_ceiling_bound hT h_loc_10535
  set N : ℕ := (4 * j + 2) ^ 3 with h_loc_22791
  set B : ℕ := ⌈300 * (N : ℝ) * T ^ 3⌉₊ with h_arg_4920
  set n' : ℕ := 2 * B + 5 with h_arg_14002
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have hsq : Real.sqrt (T ^ 24) = T ^ 12 := by
    rw [show T ^ 24 = (T ^ 12) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have h_loc_25079 : (n' : ℝ) ≤ Real.sqrt (T ^ 24) := hsq ▸ h_arg_7222.trans (pow_le_pow_right₀ pol_110 (by norm_num))
  have h_loc_5084 : (N : ℝ) ≤ Real.sqrt (T ^ 24) := hsq ▸ polynomial_valuation_data.trans (pow_le_pow_right₀ pol_110 (by norm_num))
  have h_loc_8566 : w.parameter_size_condition ω Y ((T ^ 24) ^ c)⁻¹ := FlatUltrafilterModel.parameter_size_condition.mono w (by
    apply inv_anti₀ (by positivity)
    calc (T ^ 24) ^ c ≤ S ^ c := pow_le_pow_left₀ (by positivity) h_loc_16387 c
      _ ≤ S ^ C := pow_le_pow_right₀ (by linarith) h_loc_19548) h_loc_5707
  have h_le_3955 : (n : ℝ) * (S ^ C)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    calc (n : ℝ) ≤ T := h_le_4595
      _ ≤ T ^ C := le_self_pow₀ pol_110 (by omega)
      _ ≤ S := hTS
      _ ≤ S ^ C := le_self_pow₀ (by linarith) (by omega)
  have hP : ∀ P ∈ ω.S, (P : ℝ) ≤ 2 * Y ∧ (P : ℝ) ^ n ≤ 3 * (Y : ℝ) ^ n := fun P hP =>
    perturbed_power_bound (hj.trans hjn) (by positivity) (by positivity) h_le_3955 (by positivity) (h_loc_5707.1 P hP).2
  have h_le_6454 : 1 ≤ Y := by exact_mod_cast (by linarith : (1 : ℝ) ≤ Y)
  set s : ℕ := ⌈T ^ 24⌉₊ with h_arg_579
  have hs0 : 0 < s := Nat.ceil_pos.mpr (by positivity)
  have h_le_246 : T ^ 24 ≤ (s : ℝ) := Nat.le_ceil _
  set q₀ : ℕ := max q (8 * (2 * Y) ^ n') * s ^ 20 with h_arg_14788
  set q₁ : ℕ := q₀ * s ^ 40 with h_arg_6163
  have h_loc_14375 : 0 < q₀ :=
    Nat.mul_pos (lt_of_lt_of_le (Nat.mul_pos (by norm_num) (pow_pos (by omega) _)) (le_max_right _ _)) (pow_pos hs0 _)
  have h_lt_915 : 0 < q₁ := Nat.mul_pos h_loc_14375 (pow_pos hs0 _)
  have : NeZero q₀ := ⟨h_loc_14375.ne'⟩
  have : NeZero q₁ := ⟨h_lt_915.ne'⟩
  have h_loc_1214 : (q₀ : ℝ) = max (q : ℝ) (8 * (2 * Y) ^ n') * (s : ℝ) ^ 20 := by
    simp only [h_arg_14788]; push_cast; rfl
  have h_loc_16914 : (q₁ : ℝ) = (q₀ : ℝ) * (s : ℝ) ^ 40 := by simp only [h_arg_6163]; push_cast; rfl
  have h_le_2270 : Real.log q₁ ≤ T ^ 12 := logarithmic_parameter_bound hT h_loc_17165 (by linarith) h_loc_12477 h_arg_7222
  have h_loc_23321 : (q₀ : ℝ) ≤ q₁ := by
    rw [h_loc_16914]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hs0))
  have h_le_6437 : ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n' * (T ^ 24) ^ 20 ≤ q₀ := by
    intro P hP'
    rw [h_loc_1214]
    calc 8 * (P : ℝ) ^ n' * (T ^ 24) ^ 20 ≤ 8 * (2 * Y) ^ n' * (s : ℝ) ^ 20 := by
          gcongr; exact (hP P hP').1
      _ ≤ max (q : ℝ) (8 * (2 * Y) ^ n') * (s : ℝ) ^ 20 := by gcongr; exact le_max_right _ _
  have h_loc_6008 : w.EncodingSizeBounds ω (T ^ 24) n (fun _ : Unit => q) := by
    intro _
    refine ⟨?_, fun P hP' => ?_⟩
    · have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      exact h_loc_23701 _ (Real.log_natCast_nonneg q)
        (((Real.log_le_iff_le_exp tan_101).mpr h_loc_17165).trans (le_self_pow₀ pol_110 (by norm_num)))
    · calc 4 * (P : ℝ) ^ n * (T ^ 24) ^ 20 ≤ 4 * (3 * (Y : ℝ) ^ n) * (T ^ 24) ^ 20 := by
            gcongr; exact (hP P hP').2
        _ = (Y : ℝ) ^ n * (12 * (T ^ 24) ^ 20) := by ring
        _ ≤ (Y : ℝ) ^ n * (hi * S) ^ C := by gcongr
        _ ≤ q := hq
  have h_loc_5727 : w.EncodingSizeBounds ω (T ^ 24) n' (fun _ : Unit => q₀) := fun _ =>
    ⟨h_loc_23701 _ (Real.log_natCast_nonneg q₀)
      ((Real.log_le_log (by exact_mod_cast h_loc_14375) h_loc_23321).trans h_le_2270), fun P hP' => le_trans (by gcongr; norm_num) (h_le_6437 P hP')⟩
  have h_loc_9605 : w.EncodingSizeBounds ω (T ^ 24) n' (fun _ : Unit => q₁) := fun _ =>
    ⟨h_loc_23701 _ (Real.log_natCast_nonneg q₁) h_le_2270, fun P hP' => ((h_loc_5727 ()).2 P hP').trans h_loc_23321⟩
  have h_loc_15172 : (q : ℝ) * (T ^ 24) ^ 20 ≤ q₀ := by
    rw [h_loc_1214]; gcongr; exact le_max_left _ _
  have h_loc_14766 : (q₀ : ℝ) * (⌈T ^ 24⌉₊ : ℝ) ^ 40 ≤ q₁ := h_loc_16914.symm.le
  have h_le_6967 : Real.log Y ≤ T ^ 2 := by
    calc Real.log Y ≤ Real.log (2 * Y) := Real.log_le_log (by positivity) (by linarith)
      _ ≤ T := h_loc_12477
      _ ≤ T ^ 2 := le_self_pow₀ pol_110 (by norm_num)
  have hL2 : (2 : ℝ) ≤ T ^ 2 := (by linarith : (2 : ℝ) ≤ T).trans (le_self_pow₀ pol_110 (by norm_num))
  have h_le_952 : 2 * B + 5 ≤ n' := h_arg_14002.ge
  have one : ∀ (lam : ℝ) (k : ℕ), 0 < lam → 1 ≤ k → (T ^ 24) ^ c ≤ k → ((k : ℝ) * T ^ 24) ^ c ≤ lam / k →
      lam ^ c ≤ Y → lam ≤ hi * (T ^ 24) ^ (c + 2) →
      w.BaseChangeCompatibility ω (T ^ 24) n' (fun _ (_ : Unit) => exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction (lam / k) lam) (1 / (2 * (B : ℝ))) N)
        β (fun _ : Unit => q₁) (N * (hi * (T ^ 24) ^ (c + 2)) * T ^ 12 * (T ^ 2) ^ c) (10 * N / T ^ 24) := by
    intro lam k homogeneous_pred hk val_151 valuation_condition_of_analytic_hypotheses level_ne_one exc_100
    have h_loc_12444 : lam ^ 3 ≤ (hi * (T ^ 24) ^ (c + 20)) ^ 3 := by
      gcongr
      exact exc_100.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by linarith))
    have h_loc_22908 := hc w ω β (T ^ 24) ((hi * (T ^ 24) ^ (c + 20)) ^ 3) (T ^ 2) (T ^ 12) lam Y n' B N k q₁ h_loc_21990 h_loc_1976 h_loc_8566
      hL2 h_loc_7191 h_arg_4360 h_le_6967 submodule_independence h_le_952 h_loc_25079 h_loc_5084 val_151 valuation_condition_of_analytic_hypotheses level_ne_one h_loc_12444 h_loc_9605 (one_le_pow₀ pol_110) h_le_2270 hsq.ge
    have heq : scale_factor k lam = prime_power_residue_family_condition.local_exponent_sum_sub_correction (lam / k) lam :=
      funext fun μ => (prime_power_residue_family_condition.weighted_lower_bound_div homogeneous_pred (by omega) μ).symm
    rw [heq] at h_loc_22908
    exact parameter_bound_mono h_loc_22908 (by gcongr) le_rfl
  set m : ℕ := ⌈(T ^ 24) ^ c⌉₊ with h_arg_5314
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have h_loc_16481 : (1 : ℝ) ≤ (T ^ 24) ^ c := one_le_pow₀ (by linarith)
  have h_mem_1586 : ∀ x : ℝ, x ≤ 8 * T ^ 5 * hi → x ≤ 66 * hi * (T ^ 24) ^ (c + 1) := by
    intro x hx
    have h5 : T ^ 5 ≤ (T ^ 24) ^ (c + 1) :=
      (pow_le_pow_right₀ pol_110 (by norm_num : 5 ≤ 24)).trans (le_self_pow₀ (by linarith) (by omega))
    calc x ≤ 8 * T ^ 5 * hi := hx
      _ = hi * (8 * T ^ 5) := by ring
      _ ≤ hi * (66 * (T ^ 24) ^ (c + 1)) := by gcongr; linarith
      _ = 66 * hi * (T ^ 24) ^ (c + 1) := by ring
  have val_151 : ∀ k : ℕ, (T ^ 24) ^ c ≤ k → 1 ≤ k := fun k hk => by exact_mod_cast h_loc_16481.trans hk
  have hlH : lo ≤ 8 * N * hi := hlh.le.trans (le_mul_of_one_le_left (by linarith) (by linarith))
  have h_loc_12944 : 8 * (N : ℝ) * hi ≤ 8 * T ^ 5 * hi := by gcongr
  obtain ⟨hle_101, hle_122, h_le_447⟩ := ceil_product_bounds (c := c) hT hle_130 hlH h_loc_12944
  obtain ⟨h_arg_7652, h_le_386, h_arg_4647⟩ := exists_intermediate_scale hC hT h_loc_16387 hlo hlh hX hY (by positivity) hle_122 h_le_447 (h_mem_1586 _ h_loc_12944)
  have h_loc_2273 := one _ _ (by positivity) (val_151 _ hle_101) hle_101 h_arg_7652 h_le_386 h_arg_4647
  have hH := prime_power_residue_family_condition.div_ceil_mul_mem hle_130 (by positivity : (0 : ℝ) < 8 * N * hi) hm1 rfl
  have h_le_8002 : lo ≤ 2 * hi := by linarith
  have h_le_3877 : 2 * hi ≤ 8 * T ^ 5 * hi := by
    have : (1 : ℝ) ≤ T ^ 5 := one_le_pow₀ pol_110
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  obtain ⟨dedekind_valuation, double_le_scaled_pow, h_loc_369⟩ := ceil_product_bounds (c := c) hT hle_130 h_le_8002 h_le_3877
  obtain ⟨h_arg_10609, h_arg_7122, h_arg_4164⟩ := exists_intermediate_scale hC hT h_loc_16387 hlo hlh hX hY (by positivity) double_le_scaled_pow h_loc_369 (h_mem_1586 _ h_le_3877)
  have h_loc_3192 := one _ _ (by positivity) (val_151 _ dedekind_valuation) dedekind_valuation h_arg_10609 h_arg_7122 h_arg_4164
  have hU := prime_power_residue_family_condition.div_ceil_mul_mem hle_130 (by positivity : (0 : ℝ) < 2 * hi) hm1 rfl
  obtain ⟨coefficient_norm_4, h_loc_12180, period_coordinates_2, exponential_coordinates, trace_nondegenerate⟩ := ceil_ratio_scale_bounds (c := c) hT hle_130 hlh
  set h_loc_10895 : ℕ := 8 * ⌈hi / lo⌉₊ * m + 1 with h_arg_584
  have h_loc_19235 : (h_loc_10895 : ℝ) ≠ 0 := by positivity
  have hLc := prime_power_residue_family_condition.reciprocal_scale_bounds hle_130 hlh coefficient_norm_4
  set h_loc_24011 : ℝ := 2 * lo * (1 - 1 / (h_loc_10895 : ℝ)) with h_arg_3344
  have h_le_2284 : (h_loc_10895 : ℝ) * h_loc_24011 / h_loc_10895 = h_loc_24011 := mul_div_cancel_left₀ _ h_loc_19235
  have h_le_7039 : lo / (4 * (T ^ 24) ^ c) ≤ (h_loc_10895 : ℝ) * h_loc_24011 / h_loc_10895 := by
    rw [h_le_2284]; exact (div_le_self hle_130.le (by linarith)).trans exponential_coordinates
  obtain ⟨h_ne_85, h_loc_1976, h_le_8664⟩ := exists_intermediate_scale hC hT h_loc_16387 hlo hlh hX hY (hLc.1.trans hLc.2.1) period_coordinates_2 h_le_7039 trace_nondegenerate
  have hLr := one _ _ (hLc.1.trans hLc.2.1) (val_151 _ h_loc_12180) h_loc_12180 h_ne_85 h_loc_1976 h_le_8664
  rw [h_le_2284] at hLr
  have house_zero_2 : ∀ {t lam : ℝ}, 0 < t → t ≤ lam → ∀ i, n' ≤ i → ∀ μ,
      exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction t lam) (1 / (2 * (B : ℝ))) N i μ = 0 := by
    intro t lam ht core_of_structural_hypotheses i hi μ
    show (RealMeasure_1.exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction t lam μ) (1 / (2 * (B : ℝ))) N i).toNNReal = 0
    rw [RealMeasure_1.auxiliary_parameter_eq_zero (prime_power_residue_family_condition.weighted_lower_bound_le_one ht core_of_structural_hypotheses μ) (by omega : 1 ≤ B) N (by omega : B ≤ i)]
    simp
  have height_ratio_le : ∀ {lam : ℝ} {k : ℕ}, 0 < lam → 1 ≤ k → lam / k ≤ lam := fun hl hk =>
    div_le_self hl.le (by exact_mod_cast hk)
  have hz : ∀ i, n' ≤ i → ∀ μ, exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction (8 * N * hi / _) (8 * N * hi)) (1 / (2 * (B : ℝ))) N i μ = 0 ∧
      exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction (2 * hi / _) (2 * hi)) (1 / (2 * (B : ℝ))) N i μ = 0 ∧
      exists_uniform_auxiliary_parameters (prime_power_residue_family_condition.local_exponent_sum_sub_correction h_loc_24011 (h_loc_10895 * h_loc_24011)) (1 / (2 * (B : ℝ))) N i μ = 0 := fun i hi μ =>
    ⟨house_zero_2 hH.1 (height_ratio_le (by positivity) (val_151 _ hle_101)) i hi μ, house_zero_2 hU.1 (height_ratio_le (by positivity) (val_151 _ dedekind_valuation)) i hi μ,
      house_zero_2 hLc.1 hLc.2.1.le i hi μ⟩
  obtain ⟨hfG, h_loc_21738, hf1, hfe⟩ := auxiliary_exponential_bounds (N := N) hC hT hhi polynomial_valuation_data h_loc_10535
  have hde : (0 : ℝ) < 1 / (12 * T ^ 3) := by positivity
  have h_loc_15823 : 1 / (12 * T ^ 3) ≤ (1 : ℝ) / 10 := by
    have : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ pol_110
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h_loc_3813 := w.interval_integral_error_bound h_loc_21990 hj hjn h_loc_24529 hle_130 hlh hde h_loc_15823 h_loc_12586 (by positivity) lie_bracket_eq_zero_of_ne
    ⟨hH.1, hH.2, le_rfl⟩ ⟨hU.1, hU.2, rfl⟩ hLc hz h_loc_9605 h_loc_5727 h_loc_6008 h_loc_14766 h_loc_15172 h_le_6437 (by positivity) hfG
    (by positivity) hf1 h_loc_2273 h_loc_3192 hLr
  exact parameter_bound_mono (base_change_compatibility_mono_2 h_loc_3813 (by linarith) h_loc_16387) h_loc_21738 hfe

end com_125.Field.Quantitative_1
