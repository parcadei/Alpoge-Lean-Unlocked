module
public import P.GrowthFiltrationInsertUpdate_M97111

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ExtendedRiemannHypothesis_1.GaloisAction
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field.subspace_bound_condition

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

set_option maxHeartbeats 800000 in
theorem finite_projective_set_estimate (V : Finset (OnePoint K)) (hV : (OnePoint.infty : OnePoint K) ∉ V) (hq : 1 ≤ V.card)
    (galois_integral_coordinate HI δ a₀ : ℝ≥0) (h_loc_20689 : 0 < galois_integral_coordinate) (h_mem_1325 : 0 < HI) (h_loc_16101 : (HI : ℝ) ≤ V.card * galois_integral_coordinate / 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ha₀ : 0 < a₀) (h_le_7866 : a₀ ≤ galois_integral_coordinate)
    {o o₁ : ℝ} (ho : 0 ≤ o) (ho₁ : 0 ≤ o₁) {T T' norm_bound_polynomial_data : M.F} (hT : Mri_100.compatible_ring_filtrations T T') (Fs Φ u : OnePoint K → M.F)
    (hFs : ∀ v ∈ V, norm_bound_polynomial_data ⊞₂ Fs v = T) (mem_span_variables_of_constant_coeff_zero measure_normalization_constant mX' mY' N U e : ℝ)
    (hΦ : ∀ v ∈ V, isi_100 (Φ v) ^ 2 = N) (hu : ∀ v ∈ V, isi_100 (u v) ^ 2 = U) (he : ∀ v ∈ V, e ≤ matrix_family_bilinear_form (Φ v) (u v))
    {ξ η : scalar_extension_condition_1 p M} (hξ : ξ.transcendental_parameter_condition) (hη : η.transcendental_parameter_condition) (h_loc_6851 : isi_100 ξ ^ 2 ≤ N + o₁) (h_loc_10874 : isi_100 η ^ 2 ≤ U + o₁)
    (h_loc_14662 : HI * measure_normalization_constant - o ≤ TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (HI • norm_bound_polynomial_data) ξ - ξ.coefficient_bound_of_algebraic_independence)
    (h_loc_6724 : HI * mY' - o ≤ TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (HI • norm_bound_polynomial_data) η - η.coefficient_bound_of_algebraic_independence)
    (h_mem_2495 : ∀ v ∈ V, galois_integral_coordinate * mem_span_variables_of_constant_coeff_zero - o ≤ TranscendentalParameter.estimate_of_single_depth_weight v (galois_integral_coordinate • Fs v) ξ)
    (h_mem_2557 : ∀ v ∈ V, galois_integral_coordinate * mX' - o ≤ TranscendentalParameter.estimate_of_single_depth_weight v (galois_integral_coordinate • Fs v) η)
    (h_mem_2194 : ∀ v ∈ V, (δ * a₀ : ℝ≥0) * N - o ≤ TranscendentalParameter.estimate_of_single_depth_weight v ((δ * a₀) • Φ v) ξ)
    (h_mem_519 : ∀ v ∈ V, a₀ * U - o ≤ TranscendentalParameter.estimate_of_single_depth_weight v (a₀ • u v) η)
    (h_loc_19045 : -HI * (mem_span_variables_of_constant_coeff_zero + measure_normalization_constant) - o ≤ HI * matrix_family_bilinear_form ξ (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ T'))
    (h_loc_19552 : -HI * (mX' + mY') - o ≤ HI * matrix_family_bilinear_form η (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ T')) :
    e ≤ matrix_family_bilinear_form ξ η + δ * (N + U) / 2 + 12 * o / (δ ^ 2 * a₀) + 2 * o₁ / δ := by
  classical
  have hL : (0 : ℝ) < galois_integral_coordinate := by exact_mod_cast h_loc_20689
  have hH : (0 : ℝ) < HI := by exact_mod_cast h_mem_1325
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  have exists_normalized_moment_derivative : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ1
  have h_ne_zero_861 : (0 : ℝ) < a₀ := by exact_mod_cast ha₀
  obtain ⟨χ, h_arg_2246⟩ : ∃ χ : scalar_extension_condition_1 p M, χ = ξ ⊞₂ δ • η := ⟨_, rfl⟩
  have hχ : χ.transcendental_parameter_condition := h_arg_2246 ▸ hξ.box (hη.smul δ)
  obtain ⟨g, hg⟩ : ∃ g : OnePoint K → M.F → ℝ,
      ∀ v z, g v z = TranscendentalParameter.estimate_of_single_depth_weight v z ξ + δ * TranscendentalParameter.estimate_of_single_depth_weight v z η - TranscendentalParameter.estimate_of_single_depth_weight v z χ := ⟨_, fun _ _ => rfl⟩
  obtain ⟨adjoint_conjugate_bracket_coordinates, h_loc_20426⟩ : ∃ adjoint_conjugate_bracket_coordinates : OnePoint K → M.F, ∀ v,
      g v (galois_integral_coordinate • Fs v) ≤ g v (adjoint_conjugate_bracket_coordinates v) ∧ g v ((δ * a₀) • Φ v) ≤ g v (adjoint_conjugate_bracket_coordinates v) :=
    ⟨fun v => if g v (galois_integral_coordinate • Fs v) ≤ g v ((δ * a₀) • Φ v) then (δ * a₀) • Φ v else galois_integral_coordinate • Fs v, fun v => by
      dsimp only
      split_ifs with h
      exacts [⟨h, le_rfl⟩, ⟨le_rfl, (not_le.mp h).le⟩]⟩
  have eva_108 : V.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w, hw, stable_subspace_of_commuting_span⟩ := V.exists_min_image (fun v => g v (adjoint_conjugate_bracket_coordinates v)) eva_108
  have hqc : (V.card : ℝ) * g w (adjoint_conjugate_bracket_coordinates w) ≤ ∑ v ∈ V, g v (adjoint_conjugate_bracket_coordinates v) := by
    have := Finset.card_nsmul_le_sum V (fun v => g v (adjoint_conjugate_bracket_coordinates v)) (g w (adjoint_conjugate_bracket_coordinates w)) stable_subspace_of_commuting_span
    rwa [nsmul_eq_mul] at this
  have hsum : ∑ v ∈ V, g v (adjoint_conjugate_bracket_coordinates v) = ∑ v ∈ V, TranscendentalParameter.estimate_of_single_depth_weight v (adjoint_conjugate_bracket_coordinates v) ξ + δ * ∑ v ∈ V, TranscendentalParameter.estimate_of_single_depth_weight v (adjoint_conjugate_bracket_coordinates v) η -
      ∑ v ∈ V, TranscendentalParameter.estimate_of_single_depth_weight v (adjoint_conjugate_bracket_coordinates v) χ := by
    simp only [hg, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hb := TranscendentalParameter.growth_superadditive_of_sum (insert OnePoint.infty V) (Function.update adjoint_conjugate_bracket_coordinates OnePoint.infty (HI • norm_bound_polynomial_data)) hξ (hη.smul δ)
  rw [← h_arg_2246, TranscendentalParameter.polynomial_growth_smul] at hb
  simp only [growth_filtration_insert_update hV] at hb
  unfold TranscendentalParameter.PolynomialGrowthFiltration at hb
  have h1 := bilinear_form_lower_bound_2 p OnePoint.infty w (HI • norm_bound_polynomial_data) hχ
  rw [matrix_family_bilinear_form_smul_right] at h1
  have h_loc_19651 := mul_le_mul_of_nonneg_left h_loc_6724 hd.le
  have hG : ∑ v ∈ V, g v (adjoint_conjugate_bracket_coordinates v) ≤ HI * matrix_family_bilinear_form (χ.exi_113 w) norm_bound_polynomial_data - HI * measure_normalization_constant - δ * (HI * mY') + o + δ * o := by
    rw [hsum]
    linarith
  have hA := MetricCone.pairing_box_add_of_opposite (χ.exi_113 w) norm_bound_polynomial_data (Fs w)
  rw [hFs w hw] at hA
  have hC := hT.bilinear_le_adjoint_transform (χ.exi_113 w)
  have hD := TranscendentalParameter.bilinear_form_le_specialization χ (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ T') w
  rw [TranscendentalParameter.recover_lattice_coordinate] at hD
  have hE := MetricCone.pairing_box_add_of_opposite (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ T') ξ (δ • η)
  rw [← h_arg_2246, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ T') ξ, matrix_family_pairing_comm (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ T') η, matrix_family_pairing_comm (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ T') χ] at hE
  have hB := TranscendentalParameter.depth_weight_le_pairing χ w (galois_integral_coordinate • Fs w)
  rw [bilinear_form_smul_left, matrix_family_pairing_comm (Fs w)] at hB
  have h_loc_18451 := (h_loc_20426 w).1
  rw [hg] at h_loc_18451
  have deriv_eq_sub_base_value := mul_le_mul_of_nonneg_left (h_mem_2557 w hw) hd.le
  have h_mem_1474 : galois_integral_coordinate * mem_span_variables_of_constant_coeff_zero - o + δ * (galois_integral_coordinate * mX' - o) - g w (adjoint_conjugate_bracket_coordinates w) ≤ galois_integral_coordinate * matrix_family_bilinear_form (χ.exi_113 w) (Fs w) := by
    linarith [h_mem_2495 w hw]
  have h_loc_2200 : matrix_family_bilinear_form (χ.exi_113 w) norm_bound_polynomial_data ≤ -matrix_family_bilinear_form ξ (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ T') - δ * matrix_family_bilinear_form η (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ T') - matrix_family_bilinear_form (χ.exi_113 w) (Fs w) := by
    linarith
  have bracket_quadratic_form_le := mul_le_mul_of_nonneg_left hG hL.le
  have definable_formula_exists_arrays := mul_le_mul_of_nonneg_left h_loc_2200 (mul_pos hL hH).le
  have eva_104 := mul_le_mul_of_nonneg_left h_loc_19045 hL.le
  have definable_exists_finite_coefficient_data := mul_le_mul_of_nonneg_left h_loc_19552 (mul_pos hL hd).le
  have normal_level_polynomial_bound := mul_le_mul_of_nonneg_left h_mem_1474 hH.le
  have hlo_102 : (galois_integral_coordinate : ℝ) * ∑ v ∈ V, g v (adjoint_conjugate_bracket_coordinates v) ≤
      2 * (1 + δ) * o * galois_integral_coordinate + HI * ((1 + δ) * o + g w (adjoint_conjugate_bracket_coordinates w)) := by
    linarith
  have h_loc_8932 : g w (adjoint_conjugate_bracket_coordinates w) ≤ 10 * o :=
    coefficient_le_ten_mul_error hL (by exact_mod_cast hq) h_loc_16101 hd.le exists_normalized_moment_derivative ho hqc hlo_102
  have hgt := (h_loc_20426 w).2
  rw [hg] at hgt
  have ha := h_mem_2194 w hw
  push_cast at ha
  have hlip := TranscendentalParameter.weight_sub_le_dist_mul_sqrt η w (a₀ • u w) ((δ * a₀) • Φ w)
  have has_deriv_at_linear_mul_difference : dist (a₀ • u w) ((δ * a₀) • Φ w) ^ 2 ≤ (a₀ : ℝ) ^ 2 * U + ((δ : ℝ) * a₀) ^ 2 * N -
      2 * a₀ * (δ * a₀) * e := by
    rw [dist_sq_eq_symm_integral, gauss_valuation_smul, gauss_valuation_smul, bilinear_form_smul_invariant, mul_pow, mul_pow, hu w hw, hΦ w hw, matrix_family_pairing_comm (u w)]
    push_cast
    have := he w hw
    have h0 : (0 : ℝ) ≤ a₀ * (δ * a₀) := by positivity
    linarith [mul_le_mul_of_nonneg_left (he w hw) h0]
  have h_le_310 := sq_nonneg (dist (a₀ • u w) ((δ * a₀) • Φ w) - a₀ * isi_100 η)
  have r1 := mul_le_mul_of_nonneg_left hlip h_ne_zero_861.le
  have r2 := mul_le_mul_of_nonneg_left (h_mem_519 w hw) h_ne_zero_861.le
  have add_le_mul_add_div := mul_le_mul_of_nonneg_left h_loc_10874 (sq_nonneg (a₀ : ℝ))
  have h_loc_21944 : a₀ * (δ * a₀) * e - (δ * a₀) ^ 2 * N / 2 - a₀ * o - a₀ ^ 2 * o₁ / 2 ≤
      (a₀ : ℝ) * TranscendentalParameter.estimate_of_single_depth_weight w ((δ * a₀) • Φ w) η := by
    linarith
  have hcf := TranscendentalParameter.depth_weight_le_pairing χ w ((δ * a₀) • Φ w)
  rw [bilinear_form_smul_left] at hcf
  have hcs := (le_abs_self _).trans (abs_bilinear_form_le_1 (Φ w) (χ.exi_113 w))
  rw [TranscendentalParameter.integrality_invariant_under_modification_1] at hcs
  have hQ : isi_100 χ ^ 2 = isi_100 ξ ^ 2 + (δ : ℝ) ^ 2 * isi_100 η ^ 2 + 2 * δ * matrix_family_bilinear_form ξ η := by
    rw [h_arg_2246, MetricCone.norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right]
    ring
  have exc_101 : (0 : ℝ) ≤ δ * a₀ := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcs exc_101
  have ham := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (isi_100 (Φ w)) (isi_100 χ)) exc_101
  have h_le_5963 : TranscendentalParameter.estimate_of_single_depth_weight w ((δ * a₀) • Φ w) χ ≤
      δ * a₀ * (N + (isi_100 ξ ^ 2 + δ ^ 2 * isi_100 η ^ 2 + 2 * δ * matrix_family_bilinear_form ξ η)) / 2 := by
    push_cast at hcf
    rw [hQ, hΦ w hw] at ham
    linarith
  exact quadratic_error_estimate_1 h_ne_zero_861 hd exists_normalized_moment_derivative ho ho₁ ha h_loc_21944 h_le_5963 (by linarith) h_loc_6851 h_loc_10874

end ExtendedRiemannHypothesis_1.GaloisAction
