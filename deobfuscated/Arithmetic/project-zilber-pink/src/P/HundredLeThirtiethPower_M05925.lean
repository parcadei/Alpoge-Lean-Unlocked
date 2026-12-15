module
public import P.SquareCornerBounds_M37104
public import P.DivLeExpDecay_M81199
public import P.LocalExponentSumSubCorrection_M59763
public import P.Prime_NNReal_M91942
public import P.UpZero_M08839
public import P.RelativeDifferentialPointData_M26888
public import P.ResidueMapValuationMatrix_M34458
public import P.LogKernelNormEqAdd_M29030
public import P.ExistsFiniteFiberOffExceptionalSet_M92744
public import P.NormalizedErrorLeInverseCube_M50357
public import P.LogOneAddLeSq_M35870
public import P.CompatiblePairSmul_M31629

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field com_125.Field.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PairedArithmeticData

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : PadicComplexValuation L}
  (S : PairedArithmeticData w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C p)

def restricted_transcendental_parameter : TranscendentalParameter (residue_backward_orbit p.1.P) (w.A.res p.1.P).M :=
  (TranscendentalParameter.frobenius_scaling_of_pow_mem_subring (Λ := residue_backward_orbit p.1.P) (M := (w.A.res p.1.P).M))^[polynomial_size_2 p - 1] S.D.coordinate_derivation

namespace GaloisMeasure_5

include S in
theorem hundred_le_thirtieth_power : 100 ≤ sc.T := by
  rw [S.T_eq]
  exact S.hundred_le_parameter.trans (le_self_pow₀ (by linarith [S.hundred_le_parameter]) (by norm_num))

include S in
theorem one_le_beta : 1 ≤ g.β := by
  obtain ⟨-, hW⟩ := S.D.log_terms_le_fractional_powers
  obtain ⟨⟨-, -, h3, -⟩, -⟩ := hW
  exact (one_le_pow₀ (by linarith [hundred_le_thirtieth_power S])).trans h3

include S in
theorem place_weight_le_scale : padic_place_weight p ≤ sc.T := by
  obtain ⟨h1, h2⟩ := PlaceDistribution.log_kernel_norm_eq_add p
  rw [S.D.card_eq] at h2
  have hC : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨S.D.c₀⟩
  have hP : 0 ≤ Real.log (place_index p : ℝ) := Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)
  have : Real.log (padic_place_weight p) ≤ Real.log (Fintype.card C) := by linarith
  exact ((Real.log_le_log_iff (by linarith) hC).mp this).trans S.D.card_le

theorem coordinate_derivation_estimates (s : OnePoint (prime_field_alg_closure p.1.P)) (z : (w.A.res p.1.P).M.F) (r : ℝ≥0) :
    TranscendentalParameter.estimate_of_single_depth_weight s (r • z) S.restricted_transcendental_parameter =
      padic_place_weight p * TranscendentalParameter.estimate_of_single_depth_weight ((residue_backward_orbit p.1.P).up (polynomial_size_2 p - 1) s) ((r / padic_valuation_scale p) • z) S.D.coordinate_derivation :=
  PrimeWeights_1.local_weight_eq_mul_of_rank_eq _ _ _ _ _

theorem field_range_map_eq (hτ : S.D.integer_index_set.τ = 1)
    (hQ : ∀ a : 𝓞 L, p.1.ι (S.E.integer_index_set.τ • a) ^ ((p.1.P : ℕ) ^ (polynomial_size_2 p - 1)) = p.1.ι a) (v : C) :
    (residue_backward_orbit p.1.P).up (polynomial_size_2 p - 1) (S.E.field_range_le_of_ratios_generate v) = S.D.field_range_le_of_ratios_generate v := by
  unfold ResidueMeasureParameters.field_range_le_of_ratios_generate
  rw [PrimeWeights_1.field_range_map_eq, hQ, hτ, one_smul, S.measure_identity_1]

theorem prepend_apply_zero : S.D.field_range_le_of_ratios_generate S.D.c₀ = ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) := by
  unfold ResidueMeasureParameters.field_range_le_of_ratios_generate
  rw [S.D.vanishes_at_base, _root_.smul_zero, map_zero]

end GaloisMeasure_5

theorem frobenius_coordinate_bound (hτ : S.D.integer_index_set.τ = 1)
    (hQ : ∀ a : 𝓞 L, p.1.ι (S.E.integer_index_set.τ • a) ^ ((p.1.P : ℕ) ^ (polynomial_size_2 p - 1)) = p.1.ι a) (galois_integral_coordinate : ℝ≥0)
    (h_loc_20689 : (galois_integral_coordinate : ℝ) ≤ S.D.lo) (h_loc_16257 : (galois_integral_coordinate : ℝ) ≤ g.β * S.measure_eq_2 ^ 2) (hhi : 1 ≤ S.D.hi) :
    S.coordinate_measure_bounds S.restricted_transcendental_parameter galois_integral_coordinate (padic_place_weight p * S.D.hi).toNNReal S.D.mem_span_variables_of_constant_coeff_zero S.D.measure_normalization_constant := by
  have hT := GaloisMeasure_5.hundred_le_thirtieth_power S
  have hβ := GaloisMeasure_5.one_le_beta S
  have h_loc_3705 := GaloisMeasure_5.one_le_place_scale p
  have h_loc_21966 := GaloisMeasure_5.place_weight_le_scale S
  have h_ne_zero_368 : 0 < padic_place_weight p := by linarith
  have h_ne_zero_983 : padic_place_weight p ≠ 0 := h_ne_zero_368.ne'
  have h_loc_3358 := S.hundred_le_parameter
  have h_loc_10516 := S.T_eq
  have h_loc_1754 : padic_place_weight p * S.D.o ≤ S.number_field_measure_constant := LogarithmicEstimate_1.scaled_error_le_inverse_power h_loc_3358 h_loc_10516 g.beta_condition h_ne_zero_368.le h_loc_21966
  have hx0 := matrix_norm_nonneg (w.map_105 p (S.xs S.D.c₀))
  have hxs : isi_100 (w.map_105 p (S.xs S.D.c₀)) ^ 2 ≤ S.measure_eq_2 ^ 6 := S.residue_value_sq_le
  have hh : ∀ v, Real.log (1 + NumberField.house (S.D.ul v : L)) ≤ sc.T ^ 2 := fun v =>
    LogarithmicEstimate_1.log_one_add_le_sq_1 hT (NumberField.house_nonneg _) (S.D.norm_embedding_le_mul_height_of_ne_zero v)
  have hlt_200 : 0 < S.D.hi := lt_of_lt_of_le g.beta_condition (S.D.lower_scale_ge.trans S.D.lo_le)
  have h_lt_1054 : 0 ≤ padic_place_weight p * S.D.hi := mul_nonneg h_ne_zero_368.le hlt_200.le
  have h_loc_7796 : (((padic_place_weight p * S.D.hi).toNNReal : ℝ≥0) : ℝ) = padic_place_weight p * S.D.hi := Real.coe_toNNReal _ h_lt_1054
  have ho : 0 ≤ S.D.o := mul_nonneg (mul_nonneg (by norm_num) g.beta_condition.le) (zpow_nonneg (by linarith) _)
  refine ⟨PrimeWeights_1.frobenius_scaling_of_admissible _ S.D.frobenius_scaling_of_admissible, ?_, ?_, ?_, ?_, ?_⟩
  · have lie_adjoint_matrix : isi_100 S.restricted_transcendental_parameter = isi_100 S.D.coordinate_derivation := PrimeWeights_1.witt_matrix_residue_comparison _ _
    obtain ⟨V₀, h_ne_zero_1096, hpr, hx⟩ := S.square_corner_bounds S.D.c₀
    have h1 := S.D.integer_shift_estimate (S.D.ul S.D.c₀) (S.D.off S.D.c₀) (hh _) V₀ h_ne_zero_1096 hpr _ hx
    have h2 := LogarithmicEstimate_1.scaled_error_le_inv_pow h_loc_3358 h_loc_10516 hx0 hxs
    rw [lie_adjoint_matrix]
    show isi_100 S.D.coordinate_derivation ^ 2 ≤ isi_100 (w.map_105 p (S.xs S.D.c₀)) ^ 2 + S.measure_eq_2 ^ (-200 : ℤ)
    linarith
  · have lie_derivation_defects : S.restricted_transcendental_parameter.coefficient_bound_of_algebraic_independence = padic_place_weight p * S.D.coordinate_derivation.coefficient_bound_of_algebraic_independence := PrimeWeights_1.valuation_control_of_series_evaluation _ S.D.frobenius_scaling_of_admissible
    have h_le_6484 : S.E.ControlledFiberMap S.E.Y = S.D.ControlledFiberMap S.D.Y := congrArg (witt_lift_matrix_condition (w.A.res p.1.P)) S.matrix_eq_period_product
    rw [h_le_6484, GaloisMeasure_5.coordinate_derivation_estimates, lie_derivation_defects, PrimeWeights_1.backward_orbit_infty, h_loc_7796]
    set r : ℝ≥0 := (padic_place_weight p * S.D.hi).toNNReal / GaloisMeasure_5.padic_valuation_scale p with hr'
    have hr : (r : ℝ) = S.D.hi := by
      rw [hr', NNReal.coe_div, GaloisMeasure_5.coe_padic_valuation_scale, h_loc_7796]
      field_simp
    have h := S.D.coordinate_derivation_bound_2 r (by rw [← NNReal.coe_le_coe, NNReal.coe_one, hr]; exact hhi) (by rw [hr])
      (by rw [hr]; exact S.D.exp_factor_le_scale_sq)
    rw [hr] at h
    have h' := mul_le_mul_of_nonneg_left h h_ne_zero_368.le
    linarith
  · intro v
    have h_loc_5661 : S.E.complex_vector_action v = S.D.complex_vector_action v := by simp only [ResidueMeasureParameters.complex_vector_action, S.X_eq, S.measure_identity_1, S.matrix_eq_period_product]
    have hF : S.E.ControlledFiberMap (fun o => (S.E.complex_vector_action v o, S.E.integer_index_set.T₀ o)) = S.D.ControlledFiberMap (fun o => (S.D.complex_vector_action v o, S.D.integer_index_set.T₀ o)) := by
      rw [h_loc_5661, S.initial_scale_eq]
    rw [hF, GaloisMeasure_5.coordinate_derivation_estimates, GaloisMeasure_5.field_range_map_eq S hτ hQ]
    set r : ℝ≥0 := galois_integral_coordinate / GaloisMeasure_5.padic_valuation_scale p with hr'
    have hr : (r : ℝ) = galois_integral_coordinate / padic_place_weight p := by rw [hr', NNReal.coe_div, GaloisMeasure_5.coe_padic_valuation_scale]
    have h := S.D.controlled_fiber_estimate v r (by rw [hr]; exact (div_le_self (NNReal.coe_nonneg galois_integral_coordinate) h_loc_3705).trans h_loc_20689)
    have h' := mul_le_mul_of_nonneg_left h h_ne_zero_368.le
    have e : padic_place_weight p * ((r : ℝ) * S.D.mem_span_variables_of_constant_coeff_zero) = galois_integral_coordinate * S.D.mem_span_variables_of_constant_coeff_zero := by rw [hr]; field_simp
    linarith
  · intro v
    obtain ⟨V, hV, hp, hxv⟩ := S.square_corner_bounds v
    rw [GaloisMeasure_5.coordinate_derivation_estimates, GaloisMeasure_5.field_range_map_eq S hτ hQ]
    have hδ : (S.δ : ℝ) = S.measure_eq_2 ^ (-40 : ℤ) := Real.coe_toNNReal _ (zpow_nonneg (by linarith) _)
    set r : ℝ≥0 := S.δ * galois_integral_coordinate / GaloisMeasure_5.padic_valuation_scale p with hr'
    have hr : (r : ℝ) = S.measure_eq_2 ^ (-40 : ℤ) * galois_integral_coordinate / padic_place_weight p := by
      rw [hr', NNReal.coe_div, GaloisMeasure_5.coe_padic_valuation_scale, NNReal.coe_mul, hδ]
    have hlo_139 : S.measure_eq_2 ^ (-40 : ℤ) * galois_integral_coordinate ≤ g.β := by
      have e : S.measure_eq_2 ^ (-40 : ℤ) * S.measure_eq_2 ^ 2 = S.measure_eq_2 ^ (-38 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt (by linarith))]
        norm_num
      have h_le_8507 : S.measure_eq_2 ^ (-38 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
      calc S.measure_eq_2 ^ (-40 : ℤ) * galois_integral_coordinate ≤ S.measure_eq_2 ^ (-40 : ℤ) * (g.β * S.measure_eq_2 ^ 2) :=
            mul_le_mul_of_nonneg_left h_loc_16257 (zpow_nonneg (by linarith) _)
        _ = g.β * (S.measure_eq_2 ^ (-40 : ℤ) * S.measure_eq_2 ^ 2) := by ring
        _ ≤ g.β * 1 := by rw [e]; exact mul_le_mul_of_nonneg_left h_le_8507 g.beta_condition.le
        _ = g.β := mul_one _
    have h_loc_24969 : (r : ℝ) ≤ S.D.integer_index_set.fin_100 := by
      rw [hr, S.coefficient_eq_beta_1]
      exact (div_le_self (mul_nonneg (zpow_nonneg (by linarith) _) (NNReal.coe_nonneg galois_integral_coordinate)) h_loc_3705).trans hlo_139
    have h := S.D.integral_coordinate_estimate_2 (S.D.ul v) (S.D.off v) (hh v) v rfl V hV hp (S.xs v) hxv r h_loc_24969
    rw [S.residue_test_eq_base v] at h
    have hlo_101 := LogarithmicEstimate_1.inverse_power_quadratic_estimate h_loc_3358 h_loc_10516 g.beta_condition (NNReal.coe_nonneg galois_integral_coordinate) h_loc_16257 hx0 hxs
    have h' := mul_le_mul_of_nonneg_left h h_ne_zero_368.le
    have key : padic_place_weight p * ((r : ℝ) * isi_100 (w.map_105 p (S.xs S.D.c₀)) ^ 2 -
        r * (isi_100 (w.map_105 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) =
        S.measure_eq_2 ^ (-40 : ℤ) * galois_integral_coordinate * isi_100 (w.map_105 p (S.xs S.D.c₀)) ^ 2 -
        S.measure_eq_2 ^ (-40 : ℤ) * galois_integral_coordinate * ((isi_100 (w.map_105 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) := by
      rw [hr]
      field_simp
    show ((S.δ * galois_integral_coordinate : ℝ≥0) : ℝ) * isi_100 (w.map_105 p (S.xs S.D.c₀)) ^ 2 - g.β * S.measure_eq_2 ^ (-140 : ℤ) ≤
      padic_place_weight p * TranscendentalParameter.estimate_of_single_depth_weight (S.D.field_range_le_of_ratios_generate v) (r • w.map_105 p (S.xs v)) S.D.coordinate_derivation
    rw [NNReal.coe_mul, hδ]
    linarith
  · have even_height_reindex : matrix_family_bilinear_form S.restricted_transcendental_parameter (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (residue_backward_orbit p.1.P) (w.map_105 p (S.B.exi_106 w.W))) =
        matrix_family_bilinear_form S.D.coordinate_derivation (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (residue_backward_orbit p.1.P) (w.map_105 p (S.B.exi_106 w.W))) := PrimeWeights_1.specialization_character_cast _ _ _
    rw [even_height_reindex, h_loc_7796]
    have h := S.D.residue_bilinear_lower_bound S.B S.hB
    have h' := mul_le_mul_of_nonneg_left h h_lt_1054
    have h_mem_2083 : 0 < g.β * sc.T ^ 2 := mul_pos g.beta_condition (pow_pos (by linarith) 2)
    have h_loc_13043 : S.D.hi / (g.β * sc.T ^ 2) ≤ 1 := div_le_one_of_le₀ S.D.exp_factor_le_scale_sq h_mem_2083.le
    have key : padic_place_weight p * S.D.hi * (S.D.o / (g.β * sc.T ^ 2)) ≤ padic_place_weight p * S.D.o := by
      calc padic_place_weight p * S.D.hi * (S.D.o / (g.β * sc.T ^ 2)) = padic_place_weight p * S.D.o * (S.D.hi / (g.β * sc.T ^ 2)) := by ring
        _ ≤ padic_place_weight p * S.D.o * 1 := mul_le_mul_of_nonneg_left h_loc_13043 (mul_nonneg h_ne_zero_368.le ho)
        _ = padic_place_weight p * S.D.o := mul_one _
    linarith

theorem frobenius_interval_bound (hτ : S.D.integer_index_set.τ = 1)
    (hQ : ∀ a : 𝓞 L, p.1.ι (S.E.integer_index_set.τ • a) ^ ((p.1.P : ℕ) ^ (polynomial_size_2 p - 1)) = p.1.ι a)
    (hη : S.measure_eq_2⁻¹ ≤ g.η) (h_le_3447 : g.η ≤ 1) (hθ : S.E.hi ≤ Real.exp (-g.η) * S.D.lo * padic_place_weight p)
    (h_le_5931 : 1 ≤ Real.exp (-g.η) * S.D.lo * padic_place_weight p) (h_mem_1135 : Real.exp (-g.η) * S.D.lo * padic_place_weight p ≤ g.β * S.measure_eq_2 ^ 3) :
    matrix_family_bilinear_form S.restricted_transcendental_parameter S.E.coordinate_derivation ≤ matrix_family_bilinear_form (w.map_105 p S.u') (S.Φ S.D.c₀) + S.measure_eq_2 ^ (-31 : ℤ) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hT := GaloisMeasure_5.hundred_le_thirtieth_power S
  have hβ := GaloisMeasure_5.one_le_beta S
  have h_loc_3705 := GaloisMeasure_5.one_le_place_scale p
  have h_ne_zero_368 : 0 < padic_place_weight p := by linarith
  have h_ne_zero_983 : padic_place_weight p ≠ 0 := h_ne_zero_368.ne'
  have h_loc_3358 := S.hundred_le_parameter
  have h_loc_10516 := S.T_eq
  have hlo : g.β ≤ S.D.lo := S.D.lower_scale_ge
  have hlt_103 := g.inv_sq_pos
  obtain ⟨h_arg_76, h_le_2273⟩ : ∃ t : ℝ, t = Real.exp (-g.η) := ⟨_, rfl⟩
  rw [← h_le_2273] at hθ h_le_5931 h_mem_1135
  have h_lt_333 : 0 < h_arg_76 := h_le_2273 ▸ Real.exp_pos _
  have h_ne_zero_749 : h_arg_76 ≠ 0 := h_lt_333.ne'
  have h_lt_209 : h_arg_76 < 1 := by
    have := Real.exp_lt_exp.mpr (show -g.η < 0 by linarith)
    rwa [Real.exp_zero, ← h_le_2273] at this
  have h_le_1381 : 1 / 3 ≤ h_arg_76 := by
    have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 : Real.exp (-1) ≤ h_arg_76 := h_le_2273 ▸ Real.exp_le_exp.mpr (by linarith)
    have h2 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) h3.le
    linarith
  have h_le_2329 : 0 ≤ S.D.lo * padic_place_weight p := mul_nonneg (g.beta_condition.le.trans hlo) h_ne_zero_368.le
  have h_le_7345 : S.D.lo * padic_place_weight p ≤ 3 * g.β * S.measure_eq_2 ^ 3 := by
    have := mul_le_mul_of_nonneg_right h_le_1381 h_le_2329
    linarith
  have h_loc_21546 : padic_place_weight p ≤ 3 * S.measure_eq_2 ^ 3 := by
    have : g.β * padic_place_weight p ≤ g.β * (3 * S.measure_eq_2 ^ 3) := by
      have := mul_le_mul_of_nonneg_right hlo h_ne_zero_368.le
      linarith
    exact le_of_mul_le_mul_left this g.beta_condition
  obtain ⟨θ, h_cont_15⟩ : ∃ t : ℝ≥0, (t : ℝ) = h_arg_76 := ⟨⟨h_arg_76, h_lt_333.le⟩, rfl⟩
  obtain ⟨b, hbc⟩ : ∃ t : ℝ≥0, (t : ℝ) = g.β := ⟨⟨g.β, g.beta_condition.le⟩, rfl⟩
  obtain ⟨is_term_binary_nat, h_loc_4764⟩ : ∃ t : ℝ≥0, (t : ℝ) = h_arg_76 * S.D.lo * padic_place_weight p :=
    ⟨⟨h_arg_76 * S.D.lo * padic_place_weight p, by have := mul_nonneg h_lt_333.le h_le_2329; linarith⟩, rfl⟩
  rw [← h_loc_4764] at hθ h_le_5931 h_mem_1135
  have h_ne_zero_1249 : 0 < θ := NNReal.coe_pos.mp (h_cont_15 ▸ h_lt_333)
  have h_lt_437 : θ < 1 := NNReal.coe_lt_coe.mp (by rw [h_cont_15, NNReal.coe_one]; exact h_lt_209)
  obtain ⟨ε, h_loc_25206⟩ : ∃ e : ℝ≥0, e = (1 - θ) * b := ⟨_, rfl⟩
  have h_loc_4254 : (ε : ℝ) = (1 - h_arg_76) * g.β := by
    rw [h_loc_25206, NNReal.coe_mul, NNReal.coe_sub h_lt_437.le, NNReal.coe_one, h_cont_15, hbc]
  have h_le_8194 : g.β / (2 * S.measure_eq_2) ≤ (ε : ℝ) := by
    rw [h_loc_4254, h_le_2273]
    exact div_le_exp_decay (by linarith) hη h_le_3447 g.beta_condition.le
  have h_loc_12614 : (0 : ℝ) < ε := lt_of_lt_of_le (div_pos g.beta_condition (by linarith)) h_le_8194
  have hε0 : 0 < ε := NNReal.coe_pos.mp h_loc_12614
  have intertwine_transformed_operator : ε / (1 - θ) = b := by
    rw [h_loc_25206]
    exact mul_div_cancel_left₀ b (tsub_pos_of_lt h_lt_437).ne'
  obtain ⟨V₀, h_ne_zero_1096, hpr, hx⟩ := S.square_corner_bounds S.D.c₀
  have hh := LogarithmicEstimate_1.log_one_add_le_sq_1 hT (NumberField.house_nonneg _) (S.D.norm_embedding_le_mul_height_of_ne_zero S.D.c₀)
  have h_le_5898 := GaloisMeasure_5.prepend_apply_zero S
  have h_le_7102 := PrimeWeights_1.up_zero (P := p.1.P) (polynomial_size_2 p - 1)
  have hbx : w.map_105 p (S.is_degree_bound.top w.W) = S.D.ControlledFiberMap S.D.integer_index_set.X := (map_top_to_residue_field w.toMaskedCoefficientBounds p S.is_degree_bound).trans S.hBX.top
  have h_mem_1992 : S.E.ControlledFiberMap S.E.integer_index_set.X = S.D.ControlledFiberMap S.D.integer_index_set.X := congrArg (witt_lift_matrix_condition (w.A.res p.1.P)) S.X_eq
  have hx0 := matrix_norm_nonneg (w.map_105 p (S.xs S.D.c₀))
  have hxs : isi_100 (w.map_105 p (S.xs S.D.c₀)) ^ 2 ≤ S.measure_eq_2 ^ 6 := S.residue_value_sq_le
  have h_loc_952 : (0 : ℝ) ≤ S.measure_eq_2 := by linarith
  have h_loc_6446 : isi_100 (w.map_105 p (S.xs S.D.c₀)) ≤ S.measure_eq_2 ^ 3 :=
    GaloisMeasure_5.le_sqrt_mul_rpow_of_sq_le hx0 (pow_nonneg h_loc_952 3) (hxs.trans_eq (by ring))
  have hF0 := matrix_norm_nonneg (S.D.ControlledFiberMap S.D.integer_index_set.X)
  have h_le_5388 : isi_100 (S.D.ControlledFiberMap S.D.integer_index_set.X) ≤ S.measure_eq_2 :=
    GaloisMeasure_5.le_sqrt_mul_rpow_of_sq_le hF0 h_loc_952 (S.fiber_x_sq_le.trans (by nlinarith))
  have ho : 0 ≤ S.D.o := mul_nonneg (mul_nonneg (by norm_num) g.beta_condition.le) (zpow_nonneg (by linarith) _)
  have h_loc_20097 : (0 : ℝ) ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
  obtain ⟨mem_of_compatible_ring_lift, h_ne_zero_940⟩ : ∃ o : ℝ, o = S.D.lo * padic_place_weight p * S.uniform_polynomial_criterion_bind + padic_place_weight p * S.D.o +
      g.β * (isi_100 (w.map_105 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ o : ℝ, o = (is_term_binary_nat : ℝ) * (S.D.measure_constant_1 + S.uniform_polynomial_criterion_bind) := ⟨_, rfl⟩
  have h_loc_16566 : 0 ≤ g.β * (isi_100 (w.map_105 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) :=
    mul_nonneg (mul_nonneg g.beta_condition.le (by linarith)) h_loc_20097
  have h_le_7520 : 0 ≤ S.D.lo * padic_place_weight p * S.uniform_polynomial_criterion_bind := mul_nonneg h_le_2329 S.scale_pos_3
  have h_le_2428 := mul_nonneg h_ne_zero_368.le ho
  have h1 : m / θ - mem_of_compatible_ring_lift ≤ TranscendentalParameter.estimate_of_single_depth_weight ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) (θ⁻¹ • (is_term_binary_nat • S.D.ControlledFiberMap S.D.integer_index_set.X)) S.restricted_transcendental_parameter := by
    rw [_root_.smul_smul, GaloisMeasure_5.coordinate_derivation_estimates, h_le_7102]
    have hr : ((θ⁻¹ * is_term_binary_nat / GaloisMeasure_5.padic_valuation_scale p : ℝ≥0) : ℝ) = S.D.lo := by
      rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_inv, GaloisMeasure_5.coe_padic_valuation_scale, h_cont_15, h_loc_4764, div_eq_iff h_ne_zero_983,
        ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ h_ne_zero_749, one_mul]
    have hc := S.D.scaled_depth_weight_lower_bound _ hr.le
    rw [hr] at hc
    have hc' := mul_le_mul_of_nonneg_left hc h_ne_zero_368.le
    have em : m / (θ : ℝ) = S.D.lo * padic_place_weight p * (S.D.measure_constant_1 + S.uniform_polynomial_criterion_bind) := by
      rw [hm, h_loc_4764, h_cont_15, div_eq_iff h_ne_zero_749]
      ring
    rw [em, h_ne_zero_940]
    linarith
  have h2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * isi_100 (w.map_105 p (S.xs S.D.c₀)) ^ 2 - mem_of_compatible_ring_lift ≤
      TranscendentalParameter.estimate_of_single_depth_weight ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) ((ε / (1 - θ)) • w.map_105 p (S.xs S.D.c₀)) S.restricted_transcendental_parameter := by
    rw [intertwine_transformed_operator, GaloisMeasure_5.coordinate_derivation_estimates, h_le_7102, ← h_le_5898, hbc]
    have hr : ((b / GaloisMeasure_5.padic_valuation_scale p : ℝ≥0) : ℝ) = g.β / padic_place_weight p := by
      rw [NNReal.coe_div, GaloisMeasure_5.coe_padic_valuation_scale, hbc]
    have h_loc_24969 : ((b / GaloisMeasure_5.padic_valuation_scale p : ℝ≥0) : ℝ) ≤ S.D.integer_index_set.fin_100 := by
      rw [hr, S.coefficient_eq_beta_1]
      exact div_le_self g.beta_condition.le h_loc_3705
    have hc := S.D.integral_coordinate_estimate_2 (S.D.ul S.D.c₀) (S.D.off S.D.c₀) hh S.D.c₀ rfl V₀ h_ne_zero_1096 hpr (S.xs S.D.c₀) hx _ h_loc_24969
    rw [hr] at hc
    have hc' := mul_le_mul_of_nonneg_left hc h_ne_zero_368.le
    have key : padic_place_weight p * (g.β / padic_place_weight p * isi_100 (w.map_105 p (S.xs S.D.c₀)) ^ 2 - g.β / padic_place_weight p * (isi_100 (w.map_105 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) =
        g.β * isi_100 (w.map_105 p (S.xs S.D.c₀)) ^ 2 - g.β * (isi_100 (w.map_105 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) := by
      field_simp
    rw [h_ne_zero_940]
    linarith
  have h3 : matrix_family_bilinear_form (is_term_binary_nat • S.D.ControlledFiberMap S.D.integer_index_set.X) (w.map_105 p (S.xs S.D.c₀)) ≤ m := by
    rw [bilinear_form_smul_left, matrix_family_pairing_comm, hm]
    exact mul_le_mul_of_nonneg_left S.residue_pairing_x_le (NNReal.coe_nonneg is_term_binary_nat)
  have h4 : dist (S.restricted_transcendental_parameter.exi_113 ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P))) (w.map_105 p (S.xs S.D.c₀)) ≤ S.D.residue_measure_scale := by
    have e : S.restricted_transcendental_parameter.exi_113 ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) = S.D.coordinate_derivation.exi_113 ((residue_backward_orbit p.1.P).up (polynomial_size_2 p - 1) ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P))) := PrimeWeights_1.exi_113 _ _ _
    rw [e, h_le_7102, ← h_le_5898]
    exact S.D.integral_coordinate_compatibility (S.D.ul S.D.c₀) (S.D.off S.D.c₀) hh S.D.c₀ rfl V₀ h_ne_zero_1096 hpr _ hx
  have G : (ε : ℝ) * isi_100 (w.map_105 p (S.xs S.D.c₀)) ^ 2 - mem_of_compatible_ring_lift - isi_100 (is_term_binary_nat • S.D.ControlledFiberMap S.D.integer_index_set.X) * S.D.residue_measure_scale ≤
      TranscendentalParameter.estimate_of_single_depth_weight ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) (is_term_binary_nat • S.D.ControlledFiberMap S.D.integer_index_set.X ⊞₂ ε • w.map_105 p (S.xs S.D.c₀)) S.restricted_transcendental_parameter - TranscendentalParameter.estimate_of_single_depth_weight ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) (is_term_binary_nat • S.D.ControlledFiberMap S.D.integer_index_set.X) S.restricted_transcendental_parameter :=
    local_exponent_sum_sub_correction (p.1.P : ℕ) ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) θ ε h_ne_zero_1249 h_lt_437 hε0 h1 h2 h3 h4
  have h_loc_8599 : Mri_100.compatible_ring_filtrations (is_term_binary_nat • S.D.ControlledFiberMap S.D.integer_index_set.X) (is_term_binary_nat • w.map_105 p (S.is_degree_bound.exi_106 w.W)) := by
    rw [← hbx]
    exact GaloisMeasure_5.compatible_pair_smul_1 S.third_parameter is_term_binary_nat
  have hk : Mri_100.weighted_witt_matrix_condition (is_term_binary_nat • S.D.ControlledFiberMap S.D.integer_index_set.X) (is_term_binary_nat • w.map_105 p (S.is_degree_bound.exi_106 w.W)) (w.map_105 p (S.xs S.D.c₀)) := by
    rw [← hbx]
    exact GaloisMeasure_5.weighted_matrix_condition_smul_2 S.scale_eq_2 is_term_binary_nat
  have h_loc_4271 : (ε : ℝ) * isi_100 (w.map_105 p (S.xs S.D.c₀)) ^ 2 - (mem_of_compatible_ring_lift + isi_100 (is_term_binary_nat • S.D.ControlledFiberMap S.D.integer_index_set.X) * S.D.residue_measure_scale) ≤
      TranscendentalParameter.estimate_of_single_depth_weight ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) (is_term_binary_nat • S.D.ControlledFiberMap S.D.integer_index_set.X ⊞₂ ε • w.map_105 p (S.xs S.D.c₀)) S.restricted_transcendental_parameter - TranscendentalParameter.estimate_of_single_depth_weight ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) (is_term_binary_nat • S.D.ControlledFiberMap S.D.integer_index_set.X) S.restricted_transcendental_parameter := by
    linarith [G]
  have lie_adjoint_matrix : isi_100 S.restricted_transcendental_parameter = isi_100 S.D.coordinate_derivation := PrimeWeights_1.witt_matrix_residue_comparison _ _
  have hζ : isi_100 S.restricted_transcendental_parameter ^ 2 ≤ isi_100 (w.map_105 p (S.xs S.D.c₀)) ^ 2 + (isi_100 (w.map_105 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) := by
    rw [lie_adjoint_matrix]
    exact S.D.integer_shift_estimate (S.D.ul S.D.c₀) (S.D.off S.D.c₀) hh V₀ h_ne_zero_1096 hpr _ hx
  have htT : (is_term_binary_nat : ℝ) ≤ g.β * sc.T ^ 2 := by
    refine h_mem_1135.trans (mul_le_mul_of_nonneg_left ?_ g.beta_condition.le)
    rw [h_loc_10516, ← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_loc_3863 : -S.E.o ≤ TranscendentalParameter.estimate_of_single_depth_weight ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) (is_term_binary_nat • S.D.ControlledFiberMap S.D.integer_index_set.X) S.E.coordinate_derivation - S.E.coordinate_derivation.coefficient_bound_of_algebraic_independence := by
    have := S.E.fiber_map_derivation_error is_term_binary_nat (by rw [← NNReal.coe_le_coe, NNReal.coe_one]; exact h_le_5931) hθ htT
    rwa [h_mem_1992] at this
  have hlo_133 := S.E.swap_integer_indices S.exists_uniform_galois_threshold S.u' S.field_condition_at
  have hβ' : -((is_term_binary_nat : ℝ) * S.uniform_polynomial_criterion_bind) ≤ matrix_family_bilinear_form (w.map_105 p S.u') (is_term_binary_nat • w.map_105 p (S.is_degree_bound.exi_106 w.W)) := by
    rw [matrix_family_bilinear_form_smul_right]
    have := mul_le_mul_of_nonneg_left S.first_parameter (NNReal.coe_nonneg is_term_binary_nat)
    linarith
  have level_lattice_pair : (ε : ℝ) * matrix_family_bilinear_form S.restricted_transcendental_parameter S.E.coordinate_derivation ≤ (ε : ℝ) * matrix_family_bilinear_form (w.map_105 p S.u') (w.map_105 p (S.xs S.D.c₀)) + (is_term_binary_nat : ℝ) * S.uniform_polynomial_criterion_bind - -S.E.o +
      (S.E.residue_measure_scale + √(2 * S.E.measure_scale_4 (6 * S.E.residue_measure_scale * √sc.T) / S.E.cur.k) / S.E.integer_index_set.fin_100) *
        (isi_100 (is_term_binary_nat • S.D.ControlledFiberMap S.D.integer_index_set.X) + (ε : ℝ) * isi_100 (w.map_105 p (S.xs S.D.c₀))) +
      isi_100 S.E.coordinate_derivation * √((ε : ℝ) ^ 2 *
        ((isi_100 (w.map_105 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) + 2 * (ε : ℝ) * (mem_of_compatible_ring_lift + isi_100 (is_term_binary_nat • S.D.ControlledFiberMap S.D.integer_index_set.X) * S.D.residue_measure_scale)) :=
    swap (p.1.P : ℕ) ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) OnePoint.infty ε h_loc_8599 hk h_loc_4271 hζ S.E.frobenius_scaling_of_admissible h_loc_3863 hlo_133 hβ'
  have h_loc_8439 := matrix_norm_nonneg (is_term_binary_nat • S.D.ControlledFiberMap S.D.integer_index_set.X)
  have hz : isi_100 (is_term_binary_nat • S.D.ControlledFiberMap S.D.integer_index_set.X) ≤ g.β * S.measure_eq_2 ^ 4 := by
    rw [gauss_valuation_smul]
    calc (is_term_binary_nat : ℝ) * isi_100 (S.D.ControlledFiberMap S.D.integer_index_set.X) ≤ (g.β * S.measure_eq_2 ^ 3) * S.measure_eq_2 :=
          mul_le_mul h_mem_1135 h_le_5388 hF0 (mul_nonneg g.beta_condition.le (pow_nonneg h_loc_952 3))
      _ = g.β * S.measure_eq_2 ^ 4 := by ring
  have h_loc_968 := matrix_norm_nonneg S.E.coordinate_derivation
  have h_loc_22282 : isi_100 S.E.coordinate_derivation ≤ 2 * S.measure_eq_2 ^ 3 := by
    have h1 := S.E.residue_square_estimate S.u' S.field_condition_at
    have h2 := LogarithmicEstimate_1.scaled_error_le_inv_pow h_loc_3358 h_loc_10516 (matrix_norm_nonneg (w.map_105 p S.u')) S.residue_size_sq_le_sixth_pow
    have h3 : S.measure_eq_2 ^ (-200 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
    have h4 : (1 : ℝ) ≤ S.measure_eq_2 ^ 6 := one_le_pow₀ (by linarith)
    refine GaloisMeasure_5.le_sqrt_mul_rpow_of_sq_le h_loc_968 (by have := pow_nonneg h_loc_952 3; linarith) ?_
    have e : (2 * S.measure_eq_2 ^ 3) ^ 2 = 4 * S.measure_eq_2 ^ 6 := by ring
    rw [e]
    linarith [S.residue_size_sq_le_sixth_pow]
  have matrix_comparison_of_local_data : (0 : ℝ) < S.E.cur.k := by
    rw [S.E.cur.hk]
    exact_mod_cast Nat.ceil_pos.mpr (pow_pos (by linarith) 60)
  have ho₂ : S.E.residue_measure_scale + √(2 * S.E.measure_scale_4 (6 * S.E.residue_measure_scale * √sc.T) / S.E.cur.k) / S.E.integer_index_set.fin_100 ≤
      9 * sc.T ^ (-3 : ℤ) :=
    RealSequenceBounds.normalized_error_le_inverse_cube hT hβ S.E.integer_index_set.beta_le_mul matrix_comparison_of_local_data
  have h_le_8684 : 0 ≤ S.E.residue_measure_scale + √(2 * S.E.measure_scale_4 (6 * S.E.residue_measure_scale * √sc.T) / S.E.cur.k) / S.E.integer_index_set.fin_100 :=
    add_nonneg (mul_nonneg (by norm_num) (zpow_nonneg (by linarith) _))
      (div_nonneg (Real.sqrt_nonneg _) (g.beta_condition.le.trans S.E.integer_index_set.beta_le_mul))
  have hE := RealSequenceBounds.small_parameter_scale_estimate (reindexed_coordinate_locus := S.measure_eq_2) (T := sc.T) (β := g.β) (ε := (ε : ℝ)) (t := (is_term_binary_nat : ℝ))
    (nz := isi_100 (is_term_binary_nat • S.D.ControlledFiberMap S.D.integer_index_set.X)) (global_measure_bound := isi_100 (w.map_105 p (S.xs S.D.c₀))) (h_loc_4098 := isi_100 S.E.coordinate_derivation)
    (o₂ := S.E.residue_measure_scale + √(2 * S.E.measure_scale_4 (6 * S.E.residue_measure_scale * √sc.T) / S.E.cur.k) / S.E.integer_index_set.fin_100) (uniform_polynomial_criterion_bind := S.uniform_polynomial_criterion_bind)
    (h_arg_8756 := S.D.lo * padic_place_weight p) (Q := padic_place_weight p) (h_arg_3435 := S.E.o) (o₁ := (isi_100 (w.map_105 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ))
    (g := mem_of_compatible_ring_lift + isi_100 (is_term_binary_nat • S.D.ControlledFiberMap S.D.integer_index_set.X) * S.D.residue_measure_scale) h_loc_3358 h_loc_10516 hβ h_le_8194 (NNReal.coe_nonneg is_term_binary_nat) h_mem_1135 h_loc_8439 hz hx0 h_loc_6446 h_loc_968 h_loc_22282
    h_le_8684 ho₂ S.scale_pos_3 S.self_le h_ne_zero_368.le h_loc_21546 h_le_2329 h_le_7345 rfl (mul_nonneg (by linarith) h_loc_20097) le_rfl
    (add_nonneg (by rw [h_ne_zero_940]; linarith) (mul_nonneg h_loc_8439 (mul_nonneg (by norm_num) (zpow_nonneg (by linarith) _))))
    (le_of_eq (by subst h_ne_zero_940; rfl))
  have hfin : (ε : ℝ) * matrix_family_bilinear_form S.restricted_transcendental_parameter S.E.coordinate_derivation ≤ (ε : ℝ) * (matrix_family_bilinear_form (w.map_105 p S.u') (w.map_105 p (S.xs S.D.c₀)) + S.measure_eq_2 ^ (-31 : ℤ)) := by
    rw [mul_add]
    linarith [level_lattice_pair, hE]
  exact le_of_mul_le_mul_left hfin h_loc_12614

end PairedArithmeticData

end com_125.Field.Quantitative_1.subspace_bound_condition
