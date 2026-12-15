module

public import P.SmoothHomogeneousPresentation_M40442
public import P.IndepOfInvariantPairs_M89592
public import P.PrimeIntervalExponentialBound_M70164
public import P.BilinearFormLowerBound_M15707
public import P.InvariantPairTraceEstimate_M69447

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.LogarithmicWeights_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

private theorem cone_sum_le_add {Y : Type*} [MetricSpace Y] [MetricCone Y] [Had_100 Y] (x y : Y) :
    isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
  have h1 := dist_triangle (x ⊞₂ y) x 0
  have h2 : dist (x ⊞₂ y) x = isi_100 y := by rw [dist_comm, dist_add_right_1]
  have h3 : isi_100 (x ⊞₂ y) = dist (x ⊞₂ y) 0 := rfl
  have h4 : isi_100 x = dist x 0 := rfl
  linarith

private theorem abs_sub_sq_le_of_dist_le {Y : Type*} [MetricSpace Y] [MetricCone Y] {a b : Y} {δ : ℝ}
    (h : dist a b ≤ δ) : |isi_100 a ^ 2 - isi_100 b ^ 2| ≤ δ * (2 * isi_100 a + δ) := by
  have h1 : |isi_100 a - isi_100 b| ≤ δ := (abs_dist_sub_le a b 0).trans h
  have ha := matrix_norm_nonneg a
  have hb := matrix_norm_nonneg b
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h1
  rw [show isi_100 a ^ 2 - isi_100 b ^ 2 = (isi_100 a - isi_100 b) * (isi_100 a + isi_100 b) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ isi_100 a + isi_100 b)]
  have h2 : isi_100 a + isi_100 b ≤ 2 * isi_100 a + δ := by linarith [(abs_le.1 h1).1]
  exact mul_le_mul h1 h2 (by positivity) hδ

private theorem uniform_period_estimate {T e δ ε : ℝ} (hT : 100 ≤ T) (he : e ≤ (T ^ 4)⁻¹) (prime_bound_le : 0 ≤ δ)
    (hδ : δ ≤ (T ^ 4)⁻¹) (hε : ε ≤ (T ^ 4)⁻¹) :
    100 * e * T + 2 * (ε + 100 * e * T) + δ * (6 * √T + δ) ≤ 1 / T ∧ 200 * e * T + √T * δ ≤ 1 / T := by
  have adj_101 : 0 < T := by linarith
  set y := (T ^ 4)⁻¹ with hy
  have hy0 : 0 < y := by positivity
  have hyT : y * T = (T ^ 3)⁻¹ := by
    rw [hy, show T ^ 4 = T ^ 3 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ adj_101.ne', mul_one]
  have hlo_102 : 309 * (T ^ 3)⁻¹ ≤ 1 / T := by
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀ (by positivity), show T⁻¹ * T ^ 3 = T ^ 2 by
      field_simp]
    nlinarith
  have h_loc_23778 : √T ≤ T := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h_le_2031 := Real.sqrt_nonneg T
  have h1 : e * T ≤ y * T := mul_le_mul_of_nonneg_right he adj_101.le
  have hy1 : y ≤ y * T := le_mul_of_one_le_right hy0.le (by linarith)
  have h_loc_7969 : y * y ≤ y * T := mul_le_mul_of_nonneg_left (by
    have : y ≤ 1 := by rw [hy]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    linarith) hy0.le
  have h3 : δ * (6 * √T + δ) ≤ y * (6 * T + y) :=
    mul_le_mul hδ (by linarith) (by positivity) hy0.le
  have h4 : √T * δ ≤ T * y := mul_le_mul h_loc_23778 hδ prime_bound_le adj_101.le
  constructor <;> nlinarith

private theorem uniform_trace_small_modulus_bound {w : com_125.FlatUltrafilterModel} {s : RationalUltrascale} {Q₀ q : ℕ} [NeZero Q₀] [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J₀ : w.InvariantPairApproximation s Q₀ a) (B₀ : characteristic_locus → ZMod Q₀) (X : characteristic_locus → ZMod q) (hBX : siegel_uniformization_1 (exi_114 B₀ X))
    (h_loc_1783 : (q : ℝ) ≤ Q₀) (exh_100 : Real.log Q₀ ≤ s.T / 2) {δ ε : ℝ}
    (hd : dist (J₀.Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀)
      (filtration_level_condition_bounded_filtration_map X (J₀.Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀) ≤ δ)
    (h_loc_8795 : matrix_family_bilinear_form (J₀.Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X))) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀) ≤ ε) (hε : 0 ≤ ε) :
    |isi_100 (filtration_level_condition_bounded_filtration_map X (J₀.Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀)) ^ 2 - profile_comparison s.n a a| ≤
        100 * s.e * s.T + 2 * (ε + 100 * s.e * s.T) + δ * (6 * √s.T + δ) ∧
      weight_family_integral s.n a - 200 * s.e * s.T - √s.T * δ ≤
        matrix_family_bilinear_form (filtration_level_condition_bounded_filtration_map X (J₀.Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) ∧
      matrix_family_bilinear_form (filtration_level_condition_bounded_filtration_map X (J₀.Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) ≤
        matrix_family_bilinear_form (J₀.Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) + √s.T * δ := by
  obtain ⟨hB, hX, hi⟩ := uniform_pair_iff.1 hBX
  obtain ⟨hV, h_le_6203⟩ : siegel_uniformization_1 (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X)) ∧ Indep (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X)) X :=
    Indep.finite_polynomial_system_estimate hB hi fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod Q₀)
  set V := valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X) with h_arg_13208
  set u := J₀.Y V ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀ with hu
  set ζ := filtration_level_condition_bounded_filtration_map X u with hζ
  have hT := s.hundred_le_thirtieth_power
  have adj_101 : 0 < s.T := by linarith
  have h_loc_23778 := Real.sqrt_nonneg s.T
  have hsq : √s.T ^ 2 = s.T := Real.sq_sqrt adj_101.le
  have he := s.ramification_index_pos
  have hδ : 0 ≤ δ := dist_nonneg.trans hd
  have h_le_2196 : H B₀ = Real.log Q₀ := by rw [siegel_uniformization_1.H hB, ZMod.card]
  have h_cont_93 : H X = Real.log q := by rw [siegel_uniformization_1.H hX, ZMod.card]
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have h_le_5005 : 0 ≤ Real.log q := Real.log_nonneg tangent_size_one_of_height_axioms
  have h_le_2153 : Real.log q ≤ Real.log Q₀ := Real.log_le_log (by linarith) h_loc_1783
  have hnB : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀) ^ 2 = Real.log Q₀ := by rw [local_value_sq_eq hB.1, h_le_2196]
  have h_le_6745 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) ^ 2 = Real.log q := by rw [local_value_sq_eq hX.1, h_cont_93]
  have h_loc_15137 : bou_100 X ζ := (closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters X).1 (box_cone_and_is_closed_of_bounded_parameters X).2 u).1
  have h_loc_10565 : matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀) ζ = 0 := by
    have h := (polar_cone_of_indep hi (mem_polar_cone_of_local hB.1) PrimeAverages.zero_mem_polar_cone (by rw [box_zero_eq_top]; exact mem_polar_cone_of_local hB.1)
      (bounded_parameter_set_of_loc hB.1) ((box_cone_and_is_closed_of_bounded_parameters B₀).1.zero) ((box_cone_and_is_closed_of_bounded_parameters X).1.zero) h_loc_15137).2.1
    simpa using h
  have hcomm : ζ ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀ = witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀ ⊞₂ ζ := binary_sum_comm _ _
  have h_loc_21575 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀ ⊞₂ ζ) ^ 2 = Real.log Q₀ + isi_100 ζ ^ 2 := by
    rw [norm_add_sq_1, h_loc_10565, hnB]; ring
  have h_loc_6260 : isi_100 u ^ 2 = isi_100 (J₀.Y V) ^ 2 + Real.log Q₀ + 2 * matrix_family_bilinear_form (J₀.Y V) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀) := by
    rw [hu, norm_add_sq_1, hnB]
  have hd' : dist u (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀ ⊞₂ ζ) ≤ δ := by rw [← hcomm]; exact hd
  have hr := abs_sub_sq_le_of_dist_le hd'
  rw [h_loc_21575] at hr
  have blo_104 := J₀.abs_sq_sub_profile_le w hV
  have h_exists_25 := J₀.exists_uniform_weight_power_bound w hV
  have hei_109 := J₀.bilinear_form_lower_bound_1 w hV hB.1 (by rw [h_le_2196]; linarith)
  have h_lt_152 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀) ≤ √s.T := by
    rw [← Real.sqrt_sq (matrix_norm_nonneg _), hnB]; exact Real.sqrt_le_sqrt (by linarith)
  have h_le_4228 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) ≤ √s.T := by
    rw [← Real.sqrt_sq (matrix_norm_nonneg _), h_le_6745]; exact Real.sqrt_le_sqrt (by linarith)
  have h_loc_23147 : isi_100 u ≤ 3 * √s.T := by
    have := cone_sum_le_add (J₀.Y V) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀)
    rw [← hu] at this
    linarith
  have hr' : |isi_100 u ^ 2 - (Real.log Q₀ + isi_100 ζ ^ 2)| ≤ δ * (6 * √s.T + δ) :=
    hr.trans (mul_le_mul_of_nonneg_left (by linarith) hδ)
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le] at blo_104 hr' ⊢
    constructor <;> linarith
  ·
    have hLP : Loc (exi_114 B₀ X) := hBX.1
    have h_loc_4848 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 B₀ X) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀ ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction X := (independent_sum_and_orthogonality hi).1
    have h_loc_9094 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 B₀ X) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction V ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction X := by
      rw [← (independent_sum_and_orthogonality h_le_6203).1]
      refine valuation_matrix_eq_of_same_fibers (fun ω ω' h => ?_) (fun ω ω' h => ?_)
      · simp only [exi_114, Prod.mk.injEq] at h ⊢
        refine ⟨?_, h.2⟩
        have h1 := h.1
        simp only [h_arg_13208, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound] at h1
        rw [h.2] at h1
        exact add_right_cancel h1
      · simp only [exi_114, Prod.mk.injEq] at h ⊢
        refine ⟨?_, h.2⟩
        simp only [h_arg_13208, valuation_of_directional_difference, exists_uniform_adjoint_residual_bound]
        rw [h.1, h.2]
    have height_bound_prod : matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀ ⊞₂ ζ) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀ ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) = Real.log Q₀ + matrix_family_bilinear_form ζ (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) := by
      have h2 : mem_polar_cone_1 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀ ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀) := by
        have h2' := (mem_polar_cone_of_local (W := w.A.toNormalizedMeasureAction) hB.1).smul 2
        have e2 : (2 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀ = witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀ ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀ := by
          rw [show (2 : ℝ≥0) = 1 + 1 by norm_num, ← smul_add_smul_same, one_smul]
        rwa [e2] at h2'
      have h := (polar_cone_of_indep hi (mem_polar_cone_of_local hB.1) (mem_polar_cone_of_local hB.1) h2 (bounded_parameter_set_of_loc hB.1) (bounded_parameter_set_of_loc hB.1) h_loc_15137 (bounded_parameter_set_of_loc hX.1)).2.1
      rw [h, pairing_self_eq_norm_sq, hnB]
    have h_loc_24806 : matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 B₀ X)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀) = Real.log Q₀ := by
      rw [pairing_eq_entropy_of_observable hLP (fun ω ω' h => by simp only [exi_114, Prod.mk.injEq] at h; exact h.1), h_le_2196]
    have hsup : matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 B₀ X)) (J₀.Y V) + matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 B₀ X)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀) ≤
        matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 B₀ X)) u := pairing_box_add_of_opposite _ _ _
    have h_loc_25029 := pairing_box_add_of_opposite (J₀.Y V) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X)
    have eA : matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 B₀ X)) (J₀.Y V) = matrix_family_bilinear_form (J₀.Y V) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) := by rw [matrix_family_pairing_comm, h_loc_9094]
    have h_loc_18941 := J₀.bilinear_form_integral_error w hV
    have hJX := J₀.bilinear_form_lower_bound_1 w hV hX.1 (by rw [h_cont_93]; linarith)
    have h_le_6114 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 B₀ X)) ≤ √s.T := by
      rw [h_loc_4848, ← Real.sqrt_sq (matrix_norm_nonneg _), norm_add_sq_1, hnB, h_le_6745, (independent_sum_and_orthogonality hi).2]
      exact Real.sqrt_le_sqrt (by linarith)
    have homogeneous_component_mem_move := pairing_sub_profile_bound (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 B₀ X)) u (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀ ⊞₂ ζ)
    have h_le_6379 : |matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 B₀ X)) u - matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 B₀ X)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀ ⊞₂ ζ)| ≤ √s.T * δ :=
      homogeneous_component_mem_move.trans (mul_le_mul h_le_6114 hd' dist_nonneg h_loc_23778)
    have assemble_modular_levels : matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 B₀ X)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀ ⊞₂ ζ) = Real.log Q₀ + matrix_family_bilinear_form ζ (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) := by
      rw [matrix_family_pairing_comm, h_loc_4848, height_bound_prod]
    rw [abs_le] at h_loc_18941 h_le_6379
    linarith [h_loc_18941.1, h_le_6379.1]
  · have h_loc_8305 : matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀ ⊞₂ ζ) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) = matrix_family_bilinear_form ζ (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) := PrimeIndexedMeasures.bilinear_add_eq_right_of_indep hi (mem_polar_cone_of_local hB.1) (bounded_parameter_set_of_loc hB.1) h_loc_15137 (bounded_parameter_set_of_loc hX.1)
    have homogeneous_component_mem_move := pairing_sub_profile_bound (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) u (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀ ⊞₂ ζ)
    have h_le_6379 : |matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) u - matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀ ⊞₂ ζ)| ≤ √s.T * δ :=
      homogeneous_component_mem_move.trans (mul_le_mul h_le_4228 hd' dist_nonneg h_loc_23778)
    rw [matrix_family_pairing_comm (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) u, matrix_family_pairing_comm (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀ ⊞₂ ζ), h_loc_8305] at h_le_6379
    rw [abs_le] at h_le_6379
    linarith [h_le_6379.1]

private theorem scale_error_le_inv {T e δ : ℝ} (hT : 100 ≤ T) (he : e ≤ (T ^ 5)⁻¹) (prime_bound_le : 0 ≤ δ)
    (hδ : δ ≤ (T ^ 4)⁻¹) : 100 * e * T ^ 2 + √T * δ ≤ 1 / T := by
  have adj_101 : 0 < T := by linarith
  have h_loc_23778 : √T ≤ T := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h1 : 100 * e * T ^ 2 ≤ 100 * (T ^ 5)⁻¹ * T ^ 2 := by gcongr
  have h2 : √T * δ ≤ T * (T ^ 4)⁻¹ := mul_le_mul h_loc_23778 hδ prime_bound_le adj_101.le
  have e1 : 100 * (T ^ 5)⁻¹ * T ^ 2 = 100 / T ^ 3 := by field_simp
  have e2 : T * (T ^ 4)⁻¹ = 1 / T ^ 3 := by field_simp
  have spe_100 : 101 / T ^ 3 ≤ 1 / T := by
    rw [div_le_div_iff₀ (by positivity) adj_101]
    nlinarith
  rw [e1] at h1
  rw [e2] at h2
  have : 100 / T ^ 3 + 1 / T ^ 3 = 101 / T ^ 3 := by ring
  linarith

private theorem uniform_trace_log_modulus_bound (w : com_125.FlatUltrafilterModel) {s : RationalUltrascale} {Q₀ q : ℕ} [NeZero Q₀] [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J₀ : w.InvariantPairApproximation s Q₀ a) (B₀ : characteristic_locus → ZMod Q₀) (X : characteristic_locus → ZMod q) (hBX : siegel_uniformization_1 (exi_114 B₀ X))
    (hq : Real.log q ≤ s.T ^ 2) :
    matrix_family_bilinear_form (J₀.Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) ≤
      weight_family_integral s.n a + 100 * s.e * s.T ^ 2 := by
  obtain ⟨hB, hX, hi⟩ := uniform_pair_iff.1 hBX
  obtain ⟨-, -, hi'⟩ := uniform_pair_iff.1 hBX.swap
  have hV : siegel_uniformization_1 (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X)) :=
    (Indep.finite_polynomial_system_estimate hB hi fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod Q₀)).1
  obtain ⟨B, h_arg_8363, hoff⟩ := siegel_uniformization_1.periodic_relation_of_coefficients hX hi'
  have htop : B.top w.A.toNormalizedMeasureAction = witt_lift_matrix_condition w.A.toNormalizedMeasureAction X := h_arg_8363.top
  have h_loc_6445 : isi_100 (B.top w.A.toNormalizedMeasureAction) ^ 2 ≤ s.T ^ 2 := by
    rw [htop, local_value_sq_eq hX.1, siegel_uniformization_1.H hX, ZMod.card]
    exact hq
  have h1 := J₀.integral_bilinear_lower_bound w hV B h_loc_6445
  have h_loc_8599 : B.top w.A.toNormalizedMeasureAction ⊞₂ B.exi_106 w.A.toNormalizedMeasureAction = 0 := B.adj_100
  have h2 := pairing_box_add_of_opposite (J₀.Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀) (B.top w.A.toNormalizedMeasureAction)
    (B.exi_106 w.A.toNormalizedMeasureAction)
  rw [h_loc_8599, bilinear_form_zero_right, htop] at h2
  have h3 := pairing_box_add_of_opposite (B.exi_106 w.A.toNormalizedMeasureAction) (J₀.Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X))) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀)
  have h4 : matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀) (B.exi_106 w.A.toNormalizedMeasureAction) = 0 := by
    have hk : Mri_100.weighted_witt_matrix_condition (B.top w.A.toNormalizedMeasureAction) (B.exi_106 w.A.toNormalizedMeasureAction) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀) :=
      FilteredNilpotentGenerators.local_affine_relation (bou_100.exists_common_exceptional_integer (bounded_parameter_set_of_loc hB.1) hoff)
    have h5 := (Mri_100.compatible_ring_filtrations.filtration_split_iff B.adj_100 _).1 hk
    have h0 : matrix_family_bilinear_form (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) = 0 := (independent_sum_and_orthogonality hi).2
    rw [htop] at h5
    linarith
  rw [matrix_family_pairing_comm (B.exi_106 w.A.toNormalizedMeasureAction) (J₀.Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X))),
    matrix_family_pairing_comm (B.exi_106 w.A.toNormalizedMeasureAction) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀), h4,
    matrix_family_pairing_comm (B.exi_106 w.A.toNormalizedMeasureAction)] at h3
  linarith

theorem smooth_presentation_power_modulus_bound (hS : galois_field_measure_condition) :
    ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (s : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      SmoothHomogeneousPresentation c s g q₀ l L m a q →
      ∀ (Q₀ : ℕ) [NeZero Q₀], (q : ℝ) * s.T ^ c ≤ Q₀ → Real.log Q₀ ≤ s.T / 2 →
      ∀ (J₀ : w.InvariantPairApproximation s Q₀ a) (B₀ : characteristic_locus → ZMod Q₀) (X : characteristic_locus → ZMod q), siegel_uniformization_1 (exi_114 B₀ X) →
        |isi_100 (filtration_level_condition_bounded_filtration_map X (J₀.Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀)) ^ 2 - profile_comparison s.n a a| ≤ 1 / s.T ∧
        |matrix_family_bilinear_form (filtration_level_condition_bounded_filtration_map X (J₀.Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) - weight_family_integral s.n a| ≤
          1 / s.T ∧
        w.WeightedFiberEstimate (filtration_level_condition_bounded_filtration_map X (J₀.Y (valuation_of_directional_difference B₀ (exists_uniform_adjoint_residual_bound X)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀)) (s.G ^ 10) (s.G ^ 10) (1 / s.T) := by
  obtain ⟨cS, hSt⟩ := exists_presentation_extension_exponent hS 4
  obtain ⟨cF, hFi⟩ := ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.prime_interval_exponential_bound hS 4
  refine ⟨cS + cF + 20, ?_⟩
  intro w s g q₀ l L m a q _ h_loc_4613 Q₀ _ hQ h_loc_2990 J₀ B₀ X hBX
  have hT := s.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ s.T := by linarith
  have ten_101 : ∀ j, j ≤ cS + cF + 20 → s.T ^ j ≤ s.T ^ (cS + cF + 20) := fun j hj => pow_le_pow_right₀ pol_110 hj
  have tan_101 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have h_ne_zero_1135 : ∀ j, j ≤ cS + cF + 20 → (q : ℝ) * s.T ^ j ≤ Q₀ := fun j hj =>
    (mul_le_mul_of_nonneg_left (ten_101 j hj) tan_101).trans hQ
  have hd := hSt w s g q₀ l L m a q (h_loc_4613.mono (by omega)) Q₀ (h_ne_zero_1135 cS (by omega)) h_loc_2990 J₀ B₀ X hBX
  obtain ⟨hR, hG, hq₀, h_loc_12004, h_loc_18130, hL, hm, hst, hle, hon, h_mem_156, hq, h_loc_3603⟩ := h_loc_4613
  have hβ : 1 ≤ g.β := (one_le_pow₀ pol_110).trans hR.2.2.2.1
  have h_mem_2083 : 1 ≤ g.β * s.T := one_le_mul_of_one_le_of_one_le hβ pol_110
  have h_loc_8795 := hFi w s g (FiniteMeasureScaleBounds.mono (by omega) hR) ((pow_le_pow_right₀ h_mem_2083 (by omega)).trans hG) q₀ hq₀ h_loc_12004
    l L h_loc_18130 hL a m hm hst hle hon h_mem_156 q
    ((mul_le_mul_of_nonneg_left (ten_101 cF (by omega)) (by positivity)).trans hq) Q₀ (h_ne_zero_1135 10 (by omega)) h_loc_2990
    J₀ B₀ X hBX
  have he : s.e ≤ (s.T ^ (cS + cF + 20))⁻¹ := hR.1.1
  have h_le_2983 : s.e ≤ (s.T ^ 5)⁻¹ := he.trans (inv_anti₀ (by positivity) (ten_101 5 (by omega)))
  have h_lt_1240 : s.e ≤ (s.T ^ 4)⁻¹ :=
    h_le_2983.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega)))
  have h_loc_1783 : (q : ℝ) ≤ Q₀ := (le_mul_of_one_le_right tan_101 (one_le_pow₀ pol_110)).trans hQ
  obtain ⟨hn, hlo, height_linear_forms_le⟩ := uniform_trace_small_modulus_bound J₀ B₀ X hBX h_loc_1783 h_loc_2990 hd h_loc_8795 (by positivity)
  have h_le_7109 : Real.log q ≤ s.T ^ 2 := by nlinarith
  have h_loc_24055 := uniform_trace_log_modulus_bound w J₀ B₀ X hBX h_le_7109
  obtain ⟨h_loc_15512, h_arg_5354⟩ := uniform_period_estimate hT h_lt_1240 (by positivity) le_rfl le_rfl
  have h_loc_4287 := scale_error_le_inv hT h_le_2983 (by positivity) le_rfl
  refine ⟨hn.trans h_loc_15512, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  have h_le_6996 : s.T ^ 20 ≤ s.G :=
    (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hβ) 20).trans
      ((pow_le_pow_right₀ h_mem_2083 (by omega)).trans hG)
  have intertwine_transformed_operator : s.e ≤ (s.T ^ 2)⁻¹ :=
    h_le_2983.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by omega)))
  exact ExtendedRiemannHypothesis_1.ResidueMass.invariant_pair_trace_estimate w s h_le_6996 intertwine_transformed_operator h_loc_2990 J₀ B₀ X hBX

end ExtendedRiemannHypothesis_1.LogarithmicWeights_1
