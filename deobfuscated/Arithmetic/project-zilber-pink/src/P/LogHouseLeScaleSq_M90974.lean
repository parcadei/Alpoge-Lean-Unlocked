module
public import P.SquareCornerBounds_M37104
public import P.DivLeExpDecay_M81199
public import P.LocalExponentSumSubCorrection_M59763
public import P.Prime_NNReal_M91942
public import P.ResidueMapValuationMatrix_M34458
public import P.HundredLeThirtiethPower_M88706
public import P.ParameterProductEstimate_M93379

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NumberFieldDistribution

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : PadicComplexValuation L}
  (S : PairedArithmeticData w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C p)

theorem log_house_le_scale_sq (v : C) :
    Real.log (1 + NumberField.house ((S.D.ul v : 𝓞 L) : L)) ≤ sc.T ^ 2 :=
  LogarithmicBound.log_one_add_le_sq_2 (by rw [S.T_eq]; exact LogarithmicBound.hundred_le_thirtieth_power S.hundred_le_parameter) (NumberField.house_nonneg _)
    (S.D.norm_embedding_le_mul_height_of_ne_zero v)

theorem derivation_norm_sq_le_measure_add_error : isi_100 S.D.coordinate_derivation ^ 2 ≤ S.global_measure_bound + S.measure_eq_2 ^ (-200 : ℤ) := by
  obtain ⟨V₀, h_ne_zero_1096, hpr, trace_bound_of_entry_bounds⟩ := S.square_corner_bounds S.D.c₀
  have h1 := S.D.integer_shift_estimate (S.D.ul S.D.c₀) (S.D.off S.D.c₀) (log_house_le_scale_sq S S.D.c₀) V₀ h_ne_zero_1096 hpr _ trace_bound_of_entry_bounds
  have h2 := LogarithmicBound.shifted_power_decay S.hundred_le_parameter (matrix_norm_nonneg _) S.residue_value_sq_le
  rw [S.T_eq] at h1
  simp only [PairedArithmeticData.global_measure_bound, PairedArithmeticData.Φ]
  linarith

end NumberFieldDistribution

namespace PairedArithmeticData

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : PadicComplexValuation L}
  (S : PairedArithmeticData w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C p)

theorem common_index_interval_bound (hτ : S.E.integer_index_set.τ = S.D.integer_index_set.τ) (galois_integral_coordinate HI : ℝ≥0) (h_loc_20689 : (galois_integral_coordinate : ℝ) ≤ S.D.lo)
    (h_loc_16257 : (galois_integral_coordinate : ℝ) ≤ g.β * S.measure_eq_2 ^ 2) (h_le_2781 : 1 ≤ HI) (h_le_1713 : S.D.hi ≤ HI)
    (h_arg_77 : (HI : ℝ) ≤ g.β * sc.T ^ 2) :
    S.coordinate_measure_bounds S.D.coordinate_derivation galois_integral_coordinate HI S.D.mem_span_variables_of_constant_coeff_zero S.D.measure_normalization_constant := by
  have hβ := g.beta_condition
  have hT := S.hundred_le_parameter
  have adj_101 : 0 < S.measure_eq_2 := by linarith
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ v, S.E.field_range_le_of_ratios_generate v = S.D.field_range_le_of_ratios_generate v := by
    intro v; simp only [ResidueMeasureParameters.field_range_le_of_ratios_generate, hτ, S.measure_identity_1]
  have h_loc_5661 : ∀ v, S.E.complex_vector_action v = S.D.complex_vector_action v := by
    intro v; simp only [ResidueMeasureParameters.complex_vector_action, S.X_eq, S.measure_identity_1, S.matrix_eq_period_product]
  have ho : S.D.o ≤ S.number_field_measure_constant := by
    simp only [ResidueMeasureParameters.o, PairedArithmeticData.number_field_measure_constant]; rw [S.T_eq]; exact LogarithmicBound.valuation_le_one_of_integral_model hT hβ.le
  have h_le_1001 : 0 ≤ S.D.o := by simp only [ResidueMeasureParameters.o]; have := sc.T; positivity
  unfold PairedArithmeticData.coordinate_measure_bounds
  refine ⟨S.D.frobenius_scaling_of_admissible, NumberFieldDistribution.derivation_norm_sq_le_measure_add_error S, ?_, ?_, ?_, ?_⟩
  · have h1 := S.D.coordinate_derivation_bound_2 HI h_le_2781 h_le_1713 h_arg_77
    rw [S.matrix_eq_period_product]
    refine le_trans ?_ h1
    linarith
  · intro v
    have h1 := S.D.controlled_fiber_estimate v galois_integral_coordinate h_loc_20689
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings v, h_loc_5661 v, S.initial_scale_eq]
    refine le_trans ?_ h1
    linarith
  · intro v
    obtain ⟨V₀, h_ne_zero_1096, hpr, trace_bound_of_entry_bounds⟩ := S.square_corner_bounds v
    have h_loc_23814 : ((S.δ * galois_integral_coordinate : ℝ≥0) : ℝ) = S.measure_eq_2 ^ (-40 : ℤ) * galois_integral_coordinate := by
      simp only [PairedArithmeticData.δ, NNReal.coe_mul, Real.coe_toNNReal _ (zpow_nonneg adj_101.le _)]
    have h_loc_7221 : ((S.δ * galois_integral_coordinate : ℝ≥0) : ℝ) ≤ g.β := by
      rw [h_loc_23814]; exact LogarithmicBound.neg_pow_mul_coordinate_le hT hβ.le galois_integral_coordinate.2 h_loc_16257
    have h_loc_17803 : ((S.δ * galois_integral_coordinate : ℝ≥0) : ℝ) ≤ S.D.integer_index_set.fin_100 := by rw [S.coefficient_eq_beta_1]; exact h_loc_7221
    have h1 := S.D.integral_coordinate_estimate_2 (S.D.ul v) (S.D.off v) (NumberFieldDistribution.log_house_le_scale_sq S v) v rfl V₀ h_ne_zero_1096 hpr _ trace_bound_of_entry_bounds (S.δ * galois_integral_coordinate) h_loc_17803
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings v]
    refine le_trans ?_ h1
    rw [S.residue_test_eq_base v, S.T_eq]
    have h2 := LogarithmicBound.log_parameter_estimate hT (NNReal.coe_nonneg _) h_loc_7221 (matrix_norm_nonneg _) S.residue_value_sq_le
    simp only [PairedArithmeticData.global_measure_bound, PairedArithmeticData.Φ, PairedArithmeticData.number_field_measure_constant]
    linarith
  · have h1 := S.D.residue_bilinear_lower_bound S.B S.hB
    have h_lt_1054 : (0 : ℝ) ≤ HI := HI.2
    have hpos : 0 < g.β * sc.T ^ 2 := by
      have : 0 < sc.T := by rw [S.T_eq]; positivity
      positivity
    have h2 : (HI : ℝ) * (S.D.o / (g.β * sc.T ^ 2)) ≤ S.D.o := by
      calc (HI : ℝ) * (S.D.o / (g.β * sc.T ^ 2)) ≤ (g.β * sc.T ^ 2) * (S.D.o / (g.β * sc.T ^ 2)) :=
            mul_le_mul_of_nonneg_right h_arg_77 (div_nonneg h_le_1001 hpos.le)
        _ = S.D.o := by rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ hpos.ne'
    have h3 := mul_le_mul_of_nonneg_left h1 h_lt_1054
    linarith

set_option maxHeartbeats 800000 in
theorem separated_interval_estimate (hτ : S.E.integer_index_set.τ = S.D.integer_index_set.τ) (hη : S.measure_eq_2⁻¹ ≤ g.η) (h_le_3447 : g.η ≤ 1)
    (hθ : S.D.hi ≤ Real.exp (-g.η) * S.E.lo) (h_le_5931 : 1 ≤ Real.exp (-g.η) * S.E.lo)
    (h_loc_21110 : S.E.lo ≤ g.β * S.measure_eq_2 ^ 3) :
    matrix_family_bilinear_form S.E.coordinate_derivation S.D.coordinate_derivation ≤ matrix_family_bilinear_form (S.Φ S.D.c₀) (w.map_105 p S.u') + S.measure_eq_2 ^ (-31 : ℤ) := by
  have hβ := g.beta_condition
  have hT := S.hundred_le_parameter
  have adj_101 : 0 < S.measure_eq_2 := by linarith
  have hlt_103 : 0 < g.η := lt_of_lt_of_le (inv_pos.mpr adj_101) hη
  have hle_130 : 0 ≤ S.E.lo := le_trans hβ.le S.E.lower_scale_ge
  have h_le_6615 : 0 < Real.exp (-g.η) := Real.exp_pos _
  have h_loc_6085 : Real.exp (-g.η) < 1 := by
    have h := Real.exp_lt_exp.mpr (show -g.η < 0 by linarith)
    rwa [Real.exp_zero] at h
  obtain ⟨θ, h_cont_15⟩ : ∃ θ : ℝ≥0, (θ : ℝ) = Real.exp (-g.η) := ⟨⟨_, h_le_6615.le⟩, rfl⟩
  obtain ⟨scale_tolerance, hloc⟩ : ∃ l : ℝ≥0, (l : ℝ) = S.E.lo := ⟨⟨_, hle_130⟩, rfl⟩
  obtain ⟨h_arg_5516, h_le_8613⟩ : ∃ b : ℝ≥0, (b : ℝ) = g.β := ⟨⟨_, hβ.le⟩, rfl⟩
  have h_ne_zero_1249 : 0 < θ := by rw [← NNReal.coe_pos, h_cont_15]; exact h_le_6615
  have h_lt_437 : θ < 1 := by rw [← NNReal.coe_lt_coe, h_cont_15, NNReal.coe_one]; exact h_loc_6085
  have h_loc_9496 : (0 : ℝ≥0) < 1 - θ := tsub_pos_of_lt h_lt_437
  have h_lt_1044 : 0 < h_arg_5516 := by rw [← NNReal.coe_pos, h_le_8613]; exact hβ
  obtain ⟨t, htd⟩ : ∃ t : ℝ≥0, t = θ * scale_tolerance := ⟨_, rfl⟩
  obtain ⟨ε, h_loc_25206⟩ : ∃ ε : ℝ≥0, ε = (1 - θ) * h_arg_5516 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [h_loc_25206]; exact mul_pos h_loc_9496 h_lt_1044
  have hc : ε / (1 - θ) = h_arg_5516 := by rw [h_loc_25206, mul_div_cancel_left₀ _ h_loc_9496.ne']
  have h_loc_4254 : (ε : ℝ) = (1 - Real.exp (-g.η)) * g.β := by
    rw [h_loc_25206, NNReal.coe_mul, NNReal.coe_sub h_lt_437.le, NNReal.coe_one, h_cont_15, h_le_8613]
  have htc : (t : ℝ) = Real.exp (-g.η) * S.E.lo := by rw [htd, NNReal.coe_mul, h_cont_15, hloc]
  have exc_101 : (0 : ℝ) ≤ t := t.2
  have h_loc_13867 : (t : ℝ) ≤ S.E.lo := by rw [htc]; nlinarith
  have htT : (t : ℝ) ≤ g.β * S.measure_eq_2 ^ 3 := h_loc_13867.trans h_loc_21110
  have combined_bound_eq : g.β * S.measure_eq_2 ^ 3 ≤ g.β * sc.T ^ 2 := by
    rw [S.T_eq, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) hβ.le
  obtain ⟨F, h_diff_80⟩ : ∃ F, F = S.D.ControlledFiberMap S.D.Y := ⟨_, rfl⟩
  obtain ⟨y, h_loc_14963⟩ : ∃ y, y = w.map_105 p S.u' := ⟨_, rfl⟩
  have hEF : S.E.ControlledFiberMap S.E.Y = F := by rw [h_diff_80, S.matrix_eq_period_product]
  have hOr := S.exists_uniform_galois_threshold
  obtain ⟨Or, h_loc_5865⟩ : ∃ Or, Or = S.E.measure_scale_4 (6 * S.E.residue_measure_scale * √sc.T) := ⟨_, rfl⟩
  rw [← h_loc_5865] at hOr
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ S.E.cur.k := Nat.cast_nonneg _
  have h_measurable_7 := S.E.integer_index_set.beta_le_mul
  have h_le_7560 : 0 < S.E.integer_index_set.fin_100 := lt_of_lt_of_le hβ h_measurable_7
  have h_le_2925 : 0 < sc.T := by rw [S.T_eq]; positivity
  have h_le_6885 : 0 ≤ Or := by
    rw [h_loc_5865]; simp only [ResidueMeasureParameters.measure_scale_4, ResidueMeasureParameters.residue_measure_scale]; positivity
  have h_le_5231 := S.scale_pos_3
  have hny := matrix_norm_nonneg y
  have h_loc_22671 : S.E.o = 20 * g.β * sc.T ^ (-20 : ℤ) := rfl
  have h_loc_10110 : S.E.residue_measure_scale = 4 * sc.T ^ (-9 : ℤ) := rfl
  have h_loc_8256 : S.D.residue_measure_scale = 4 * sc.T ^ (-9 : ℤ) := rfl
  obtain ⟨h_mem_741, h_le_5981⟩ : ∃ h_mem_741 : ℝ, h_mem_741 = 20 * g.β * sc.T ^ (-20 : ℤ) + Or / (S.E.cur.k * S.E.integer_index_set.fin_100) +
      S.E.lo * S.uniform_polynomial_criterion_bind + g.β * (isi_100 y + 1) * sc.T ^ (-8 : ℤ) + g.β * Or / (S.E.cur.k * S.E.integer_index_set.fin_100 ^ 2) := ⟨_, rfl⟩
  have hei_109 := S.E.integer_index_ratio_bound hOr scale_tolerance hloc.le
  rw [hEF] at hei_109
  have aeval_smul_of_homogeneous_2 : θ⁻¹ • (t • F) = scale_tolerance • F := by rw [smul_smul, htd, inv_mul_cancel_left₀ h_ne_zero_1249.ne']
  have hg1 : (t : ℝ) * (S.E.measure_constant_1 + S.uniform_polynomial_criterion_bind) / θ - h_mem_741 ≤ TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (θ⁻¹ • (t • F)) S.E.coordinate_derivation := by
    rw [aeval_smul_of_homogeneous_2]
    refine le_trans ?_ hei_109
    have h_ne_zero_749 : (θ : ℝ) ≠ 0 := by rw [h_cont_15]; exact h_le_6615.ne'
    have e1 : (t : ℝ) * (S.E.measure_constant_1 + S.uniform_polynomial_criterion_bind) / θ = scale_tolerance * (S.E.measure_constant_1 + S.uniform_polynomial_criterion_bind) := by
      rw [htd, NNReal.coe_mul]; field_simp
    rw [e1, hloc]
    have : 0 ≤ g.β * (isi_100 y + 1) * sc.T ^ (-8 : ℤ) := by positivity
    have : 0 ≤ g.β * Or / (S.E.cur.k * S.E.integer_index_set.fin_100 ^ 2) := by positivity
    rw [h_le_5981, ← h_loc_22671]
    nlinarith
  have h_loc_19040 := S.E.swapped_index_neighborhood_estimate hOr S.u' S.field_condition_at (ε / (1 - θ)) (by rw [hc, h_le_8613]; exact h_measurable_7)
  rw [← h_loc_14963] at h_loc_19040
  have hg2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * isi_100 y ^ 2 - h_mem_741 ≤
      TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty ((ε / (1 - θ)) • y) S.E.coordinate_derivation := by
    refine le_trans ?_ h_loc_19040
    have hcc : ((ε / (1 - θ) : ℝ≥0) : ℝ) = g.β := by rw [hc, h_le_8613]
    rw [hcc]
    have : 0 ≤ 20 * g.β * sc.T ^ (-20 : ℤ) := by positivity
    have : 0 ≤ Or / (S.E.cur.k * S.E.integer_index_set.fin_100) := by positivity
    have : 0 ≤ S.E.lo * S.uniform_polynomial_criterion_bind := mul_nonneg hle_130 h_le_5231
    rw [h_le_5981]
    linarith
  have hg3 : matrix_family_bilinear_form (t • F) y ≤ (t : ℝ) * (S.E.measure_constant_1 + S.uniform_polynomial_criterion_bind) := by
    rw [bilinear_form_smul_left, matrix_family_pairing_comm, h_loc_14963, h_diff_80]
    exact mul_le_mul_of_nonneg_left S.residue_pairing_y_le exc_101
  have h_loc_17528 := S.E.swap_integer_indices hOr S.u' S.field_condition_at
  rw [← h_loc_14963] at h_loc_17528
  have h_loc_4271 := com_125.Field.subspace_bound_condition.local_exponent_sum_sub_correction _ OnePoint.infty θ ε h_ne_zero_1249 h_lt_437 hε0 hg1 hg2 hg3 h_loc_17528
  have h_loc_20586 : F = w.map_105 p (S.ternary_matrix.top w.W) := by
    rw [map_top_to_residue_field, h_diff_80]; exact S.scale_eq.top.symm
  have h_loc_15024 : Mri_100.compatible_ring_filtrations (w.map_105 p (S.ternary_matrix.top w.W)) (w.map_105 p (S.ternary_matrix.exi_106 w.W)) := by
    have h := compatible_pair_smul_generators w.toMaskedCoefficientBounds p S.ternary_matrix 1
    rwa [one_smul, one_smul] at h
  have h_loc_8599 : Mri_100.compatible_ring_filtrations (t • F) (t • w.map_105 p (S.ternary_matrix.exi_106 w.W)) := by
    rw [h_loc_20586]; exact h_loc_15024.smul t
  have hk : Mri_100.weighted_witt_matrix_condition (t • F) (t • w.map_105 p (S.ternary_matrix.exi_106 w.W)) y := by
    rw [h_loc_20586, h_loc_14963]; exact Mri_100.compatible_ring_filtrations.weighted_matrix_condition_smul_1 h_loc_15024 S.parameter_eq_3 t
  have hζ := S.E.residue_square_estimate S.u' S.field_condition_at
  rw [← h_loc_14963] at hζ
  have h_loc_19268 := S.D.coordinate_derivation_bound_2 t (by rw [← NNReal.coe_le_coe, NNReal.coe_one, htc]; exact h_le_5931)
    (by rw [htc]; exact hθ) (htT.trans combined_bound_eq)
  rw [← h_diff_80] at h_loc_19268
  obtain ⟨V₀, h_ne_zero_1096, hpr, trace_bound_of_entry_bounds⟩ := S.square_corner_bounds S.D.c₀
  have hlo_133 := S.D.integral_coordinate_compatibility (S.D.ul S.D.c₀) (S.D.off S.D.c₀) (NumberFieldDistribution.log_house_le_scale_sq S S.D.c₀) S.D.c₀ rfl V₀ h_ne_zero_1096 hpr _ trace_bound_of_entry_bounds
  have hβ' : -((t : ℝ) * (S.D.measure_normalization_constant + S.uniform_polynomial_criterion_bind)) ≤ matrix_family_bilinear_form (S.Φ S.D.c₀) (t • w.map_105 p (S.ternary_matrix.exi_106 w.W)) := by
    rw [matrix_family_bilinear_form_smul_right]
    have h := mul_le_mul_of_nonneg_left S.negY exc_101
    unfold PairedArithmeticData.Φ
    linarith
  rw [sub_sub] at h_loc_4271
  have hlo_119 := com_125.Field.subspace_bound_condition.swap _ OnePoint.infty (S.D.field_range_le_of_ratios_generate S.D.c₀) ε h_loc_8599 hk h_loc_4271 hζ S.D.frobenius_scaling_of_admissible h_loc_19268 hlo_133 hβ'
  have hω : isi_100 S.D.coordinate_derivation ^ 2 ≤ S.measure_eq_2 ^ 6 + 1 := by
    have h1 := NumberFieldDistribution.derivation_norm_sq_le_measure_add_error S
    have h2 : S.measure_eq_2 ^ (-200 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
    have h3 : S.global_measure_bound ≤ S.measure_eq_2 ^ 6 := S.residue_value_sq_le
    linarith
  have h_le_8194 : g.β / (2 * S.measure_eq_2) ≤ ε := by rw [h_loc_4254]; exact div_le_exp_decay adj_101 hη h_le_3447 hβ.le
  have h_lt_435 : (ε : ℝ) ≤ g.β := by rw [h_loc_4254]; nlinarith
  have hnum := SubspaceParameters.parameter_product_estimate (T := sc.T) (fin_100 := S.E.integer_index_set.fin_100) (k := S.E.cur.k) (lo := S.E.lo) (uniform_polynomial_criterion_bind := S.uniform_polynomial_criterion_bind)
    (ny := isi_100 y) (h_loc_20774 := isi_100 F) (h_loc_4098 := isi_100 S.D.coordinate_derivation) (Or := Or) hT S.T_eq hβ h_measurable_7 matrix_comparison_of_local_data
    (by rw [h_loc_5865]; rfl) h_le_8194 h_lt_435 exc_101 htT hle_130 h_loc_21110 h_le_5231 S.self_le hny (by rw [h_loc_14963]; exact S.residue_size_sq_le_sixth_pow)
    (matrix_norm_nonneg _) (by rw [h_diff_80]; exact S.fiber_y_sq_le) (matrix_norm_nonneg _) hω
  rw [gauss_valuation_smul] at hlo_119
  rw [← h_le_5981] at hnum
  rw [h_loc_8256, h_loc_10110] at hlo_119
  have h_loc_14835 : (ε : ℝ) * matrix_family_bilinear_form S.E.coordinate_derivation S.D.coordinate_derivation ≤ ε * matrix_family_bilinear_form (w.map_105 p (S.xs S.D.c₀)) y + t * (S.D.measure_normalization_constant + S.uniform_polynomial_criterion_bind) -
      (t * S.D.measure_normalization_constant - 20 * g.β * sc.T ^ (-20 : ℤ)) + 4 * sc.T ^ (-9 : ℤ) * (t * isi_100 F + ε * isi_100 y) +
      isi_100 S.D.coordinate_derivation * √((ε : ℝ) ^ 2 * ((isi_100 y + 1) * sc.T ^ (-8 : ℤ)) +
        2 * ε * (h_mem_741 + t * isi_100 F * (4 * sc.T ^ (-9 : ℤ) + √(2 * Or / S.E.cur.k) / S.E.integer_index_set.fin_100))) := hlo_119
  have hfin : (ε : ℝ) * matrix_family_bilinear_form S.E.coordinate_derivation S.D.coordinate_derivation ≤ ε * (matrix_family_bilinear_form (S.Φ S.D.c₀) y + S.measure_eq_2 ^ (-31 : ℤ)) := by
    clear * - h_loc_14835 hnum
    unfold PairedArithmeticData.Φ
    linarith
  rw [← h_loc_14963]
  exact le_of_mul_le_mul_left hfin (by exact_mod_cast hε0)

end PairedArithmeticData

end com_125.Field.Quantitative_1.subspace_bound_condition
