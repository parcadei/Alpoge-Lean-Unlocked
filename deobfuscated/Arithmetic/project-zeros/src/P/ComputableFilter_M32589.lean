module

public import P.ArithmeticCondition_M41197
public import P.DomainWeightCardinalityBound_M03709
public import P.HomogeneousEliminationSmul_M81980
public import P.NormalizedWeightEstimateOfGalois_M78389
public import P.CommonModulusWeightFamilyEstimate_M91487
public import P.ActionApproximationTrans_M79883
public import P.HeightBoundOfDegreewiseEstimate_M71475
public import P.LogProductPowerLe_M44530
public import P.ExistsIntegerWithLogBounds_M97057
public import P.BoundedParameterSetZero_M47164
public import P.WeightedSqrtErrorBound_M43192
public import P.ExponentialRadiusMono_M74540

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem computable_filter (hH : galois_field_measure_condition) (hR : galois_number_field_condition_4) : arithmetic_condition_1 := by
  obtain ⟨h_arg_10357, h_loc_20222⟩ := exists_nonempty_normalized_weight_forms
  obtain ⟨C1, c1, h1⟩ := exists_common_modulus_weight_bound
  obtain ⟨exists_small_kernel_vector_3, integer_ring_criterion_of_saturation, h4⟩ := common_modulus_approximation_bound hH hR
  obtain ⟨curve_point_bound_3, curve_point_bound_of_auxiliary_bounds, h5⟩ := normalized_weight_estimate_of_galois hH
  obtain ⟨exists_small_irreducible_factor_set_1, polynomial_reduction_of_finite_count, h7⟩ := common_modulus_weight_family_estimate hH
  obtain ⟨PeriodGrowthBounds, cn, hn⟩ := exists_normalized_coordinate_constants
  obtain ⟨Cb, hb⟩ := weighted_sqrt_error_bound
  obtain ⟨CartierOperator, cartier_operator_of_perfect_field, hq⟩ := common_modulus_uniform_estimate hH (curve_point_bound_of_auxiliary_bounds + polynomial_reduction_of_finite_count)
  refine ⟨h_arg_10357 + C1 + exists_small_kernel_vector_3 + curve_point_bound_3 + exists_small_irreducible_factor_set_1 + PeriodGrowthBounds + Cb + CartierOperator + 1, c1 + integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds + polynomial_reduction_of_finite_count + cn + cartier_operator_of_perfect_field, ?_⟩
  generalize h_loc_13171 : h_arg_10357 + C1 + exists_small_kernel_vector_3 + curve_point_bound_3 + exists_small_irreducible_factor_set_1 + PeriodGrowthBounds + Cb + CartierOperator + 1 = C
  generalize h_arg_12545 : c1 + integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds + polynomial_reduction_of_finite_count + cn + cartier_operator_of_perfect_field = c
  intro w sc g h_loc_2028 h_loc_15676 hΛ h_loc_7180 ε Θ r κ hε h_le_2125 hη hκ hrn h_loc_3961 h_loc_6687 h_le_7869 h_arg_9109 h_loc_7234 h_loc_16224 h_loc_18456 ϖ i₀ kl linear_approximation_filter
    exists_compatible_local_transform h_loc_19966 hϖ h_loc_10353 h_le_1483 N lie_103 hN h_loc_2619 m hm1 h_loc_16964
  have hE : RationalMatrixAlgebraConditions c sc g := ⟨h_loc_2028, h_loc_15676, hΛ, h_loc_7180⟩
  have hS : CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter :=
    ⟨hε, h_le_2125, hη, hκ, hrn, hm1, h_loc_16964, h_loc_3961, h_loc_6687, h_le_7869, h_arg_9109, h_loc_7234, h_loc_16224, h_loc_18456, exists_compatible_local_transform, h_loc_19966, hϖ, h_loc_10353, h_le_1483, hN,
      h_loc_2619⟩
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_1469 : 1 ≤ κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have h_loc_10017 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_loc_16964) h_loc_3961
  obtain ⟨E, h_ne_zero_894, hinj, h_loc_3752, h_mem_1343, h_le_6029, h_loc_15062, hreg⟩ :=
    h_loc_20222 C (by omega) Θ κ m N h_le_1469 hm1 h_loc_7234 h_loc_16224 h_loc_6687 h_loc_10017 h_loc_2619
  refine ⟨normalized_weight_forms E, h_ne_zero_894, hinj, h_mem_1343, fun R hR1 h_le_389 => ?_⟩
  have h_integrable_31 : ∀ {a : ℕ}, a ≤ C → (ϖ : ℝ) * Θ ^ a ≤ R := fun ha => le_trans (weight_mul_pow_mono ϖ h_le_5806 ha) hR1
  have integral_polynomial_hypothesis_of_aux_conditions : ((5 * m : ℕ) : ℝ≥0) = 5 * (m : ℝ≥0) := by simp
  have h_le_1065 := h4 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter (hS.mono (by omega) (by omega)) E hreg
    h_loc_3752 hinj _ h_mem_1343 h_loc_15062 R (h_integrable_31 (by omega)) h_le_389
  rw [integral_polynomial_hypothesis_of_aux_conditions] at h_le_1065
  refine ⟨h_le_1065.1, ?_⟩
  intro N₁ h_ne_zero_1081 hN₁ hN₁' h_loc_23296 ζ hζ
  obtain ⟨Q, h_ne_zero_368, h_loc_3705, h_le_3344, ⟨J⟩⟩ := hq w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter
    (hS.mono (by omega) (by omega)) h_loc_23296 _ h_le_6029 h_loc_15062
  have h_loc_9917 : (0 : ℝ) ≤ (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by linarith
  have h_loc_23137 : ∀ i : Fin (m + 1), (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ curve_point_bound_of_auxiliary_bounds ≤
      ((fun _ : Fin (m + 1) => Q) i : ℕ) := fun _ => le_trans (scale_pow_mono_1 sc h_loc_9917 (by omega)) h_loc_3705
  have h_loc_20085 : ∀ i : Fin (m + 1), (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ polynomial_reduction_of_finite_count ≤
      ((fun _ : Fin (m + 1) => Q) i : ℕ) := fun _ => le_trans (scale_pow_mono_1 sc h_loc_9917 (by omega)) h_loc_3705
  have hQl : ∀ i : Fin (m + 1), Real.log ((fun _ : Fin (m + 1) => Q) i : ℕ) ≤ sc.T ^ (1 / 1000 : ℝ) / 2 :=
    fun _ => h_le_3344
  have d1 := h1 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter (hS.mono (by omega) (by omega))
    (normalized_weight_forms E) hinj _ h_mem_1343 h_loc_15062 R (h_integrable_31 (by omega)) h_le_389 N₁ hN₁
  obtain ⟨-, d3, d2⟩ := h5 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter
    (hS.mono (by omega) (by omega)) (normalized_weight_forms E) hinj _ h_mem_1343 h_loc_15062 (fun _ => Q) h_loc_23137 hQl J
  have h_loc_9581 := d2 N₁ hN₁ (le_trans (scale_product_mono sc hε (by omega) (by omega)) hN₁') h_loc_23296 ζ hζ
  have ideal_polynomial_data := h7 w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter (hS.mono (by omega) (by omega))
    (normalized_weight_forms E) hinj _ h_mem_1343 h_loc_15062 h_loc_9917 (fun _ => Q) h_loc_20085 hQl J h_loc_23296 R (h_integrable_31 (by omega)) h_le_389
  obtain ⟨h_le_8425, h_loc_6260⟩ := hn w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl linear_approximation_filter
    (hS.mono (by omega) (by omega)) (normalized_weight_forms E) hinj _ h_mem_1343 h_loc_15062 R (h_integrable_31 (by omega)) h_le_389
  have h_loc_23358 := neg_mul_error_bound_mono_1 sc 5
  have h_loc_7169 := d1
  have h_loc_8083 := Le.hei_100 h_loc_9581 h_loc_23358
  have h_loc_12264 := d3.trans h_loc_23358
  have hsup := action_approximation_trans (twist_equivariant_map (𝓔 := normalized_weight_forms E) (N₁ := N₁)) (lattice_span_locus_mono (w := w) (normalized_weight_forms E) N ϖ R)
    (combine_invariant_families (N := N) (Q := fun _ => Q) (normalized_weight_forms E) fun α => (J α).toEquivariantApproximation.toInv_100) (Inv_100.wei_100 fun α => (ζ α).toInv_100)
    (5 * m : ℝ≥0)
    (h_loc_230 := 5 * κ * (rational_matrix_point_condition m : ℝ) * ε + 15 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) +
      2 * prime_power_residue_family_condition.neg_mul_error_bound sc 6) h_loc_7169 h_loc_8083 h_loc_12264 (fun X hX => by
      have a := h_le_1065.2 X hX
      have b := ideal_polynomial_data X hX
      ring_nf at a b h_loc_23358 ⊢
      linarith)
  have h_loc_12195 := hb C (by omega) ε r κ m ((5 * m : ℝ≥0) : ℝ) (prime_power_residue_family_condition.neg_mul_error_bound sc 6)
    (FiniteIndexData.specialized_height_data (lattice_span_locus_mono (w := w) (normalized_weight_forms E) N ϖ R)) hε h_le_2125 hκ hm1 h_loc_16964 (by norm_num) (error_bound_nonneg sc 6)
    (neg_mul_error_bound_le_one sc 6) h_le_8425 (by rw [mul_comm]; exact h_loc_6260)
  exact ⟨hsup.1, fun A X h_le_5470 => (hsup.2 A X h_le_5470).trans h_loc_12195⟩

theorem filter' (hH : galois_field_measure_condition) : arithmetic_condition_1 :=
  computable_filter hH (galois_condition_of_measure hH)

end ExtendedRiemannHypothesis_1.Filter
