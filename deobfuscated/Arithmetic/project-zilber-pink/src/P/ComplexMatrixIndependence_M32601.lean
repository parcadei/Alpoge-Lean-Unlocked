import P.MemThetaLevelOneIff_M94991
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M97688
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis
open Matrix Complex
open W hiding affine_embedding_principle has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators)
open polynomial_differentiation_condition_1 hiding differential_integrality_property cocharacter_analytic_continuation differential_integrality_condition_2 even_theta_independence polynomial_filtration_condition_2 weighted_pullback_formula
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation ThresholdIndexedPath)
theorem complex_matrix_independence : matrix_independence_condition_16 := by
  intro hS hD η hη D₀ y₀ t₀ h_loc_11894 n
  obtain ⟨cS, τS, -, hS'⟩ := hS η hη D₀ y₀ t₀ h_loc_11894 n
  obtain ⟨continuous_dbar_norm_sq_sum, hD'⟩ := hD n
  refine ⟨(2 * cS + 10) * (continuous_dbar_norm_sq_sum + 2) * (cS + 1), (), trivial, ?_⟩
  intro D ι X t h_arg_6818 hn hBC h_loc_4299 Γ Y B h_arg_1258 k k₀ κ f u₀ hk₀ hB hT h_loc_16413 h_mem_1062 h_arg_6352
  have dif_105 : |(scaled_mul_mem_filtration D.L ℤ).det| ≤ (X : ℤ) := by unfold bounded_presentation_embedding at hBC; exact hBC.2.2.2.2.1
  have h_loc_1476 := hD' D X hn h_arg_6818 dif_105
  have hSc := hS' D ι X t h_arg_6818 hn hBC h_loc_4299 Γ Y B h_arg_1258
  have h_loc_24499 : cS + 1 ≤ (2 * cS + 10) * (continuous_dbar_norm_sq_sum + 2) * (cS + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  have matrix_comparison_of_local_data : 0 < k₀ := by omega
  have hK : 0 < k₀ + k := by omega
  have h_le_8713 : cS ≤ k₀ + k := by omega
  have hsB : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  have h_mem_1416 : ∀ (K κ' : ℕ) (C : ℝ) (w : complex_coordinate_condition D.n ℝ → ℂ), 0 < K → 1 ≤ C → FilteredRationalSection D Γ 1 K w →
      (∀ y ∈ D.X, isi_100 D K w y ≤ C) → ∀ y ∈ D.X, ¬ WronskianValuationBounds D ((X + Y + 1 + K + κ' + 2) ^ continuous_dbar_norm_sq_sum) y →
        isi_100 D K w y ≤ C * Real.exp (-(κ' : ℝ)) := by
    intro K κ' C w hK0 hC hw hwb y hy h_loc_3150
    have analytic_geometry : 0 < C := by linarith
    have twice_const_le : ‖((C : ℂ))⁻¹‖ = C⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg analytic_geometry.le]
    have hb : ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over 1), isi_100 D K ((C : ℂ)⁻¹ • w) y ≤ 1 := by
      intro y hy
      rw [local_norm_smul, twice_const_le]
      exact (inv_mul_le_iff₀ analytic_geometry).mpr (by linarith [hwb y (mem_theta_level_one_iff_1.mp hy)])
    have := h_loc_1476 Γ Y 1 1 K κ' ((C : ℂ)⁻¹ • w) h_arg_1258 (ordered_family_iso_refl D) (mul_one _) rational_matrix_bound_one hK0
      (filtered_section_smul hw _) hb y (mem_theta_level_one_iff_1.mpr hy) h_loc_3150
    rw [local_norm_smul, twice_const_le] at this
    exact (inv_mul_le_iff₀ analytic_geometry).mp this
  have h_loc_22562 : ∀ y, ¬ WronskianValuationBounds D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuous_dbar_norm_sq_sum) y →
      ¬ WronskianValuationBounds D ((X + Y + 1 + k₀ + (2 * κ + 2 * cS + 3) + 2) ^ continuous_dbar_norm_sq_sum) y := by
    intro y h h'
    exact h (wronskian_bounds_transfer (Nat.pow_le_pow_left (by omega) _) h')
  have h_loc_11600 : ∀ i l, AffineLieMorphism D B (t i) l → ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), isi_100 D k (f i l) y ≤ 1 := by
    unfold differential_bound box_parametrization_principle at h_loc_16413; exact h_loc_16413
  have h_mem_2490 : ∀ i l, AffineLieMorphism D B (t i) l → ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), isi_100 D (k₀ + k) (u₀ * f i l) y ≤ 1 := by
    intro i l hl y hy
    rw [weighted_value_mul]
    have a := h_arg_6352 y (mem_domain_of_mem_theta_level hy)
    have b := h_loc_11600 i l hl y hy
    have c0 := local_size_nonneg D k₀ u₀ y
    have c1 := local_size_nonneg D k (f i l) y
    nlinarith
  have h_le_396 : ∀ i l, AffineLieMorphism D B (t i) l → ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l),
      ¬ WronskianValuationBounds D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuous_dbar_norm_sq_sum) y →
        isi_100 D (k₀ + k) (u₀ * f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := by
    intro i l hl y hy h_loc_3150
    rw [weighted_value_mul]
    have a := h_mem_1416 k₀ (2 * κ + 2 * cS + 3) 1 u₀ matrix_comparison_of_local_data le_rfl h_mem_1062 h_arg_6352 y (mem_domain_of_mem_theta_level hy) (h_loc_22562 y h_loc_3150)
    have b := h_loc_11600 i l hl y hy
    have c1 := local_size_nonneg D k (f i l) y
    rw [one_mul] at a
    calc isi_100 D k₀ u₀ y * isi_100 D k (f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) * 1 :=
          mul_le_mul a b c1 (Real.exp_pos _).le
      _ = _ := mul_one _
  have h_le_1198 : ProjectiveLatticeEmbedding D (aeval_eq_zero_iff_of_prime_relation ι y₀) t η Γ B (B ^ cS) (k₀ + k) (fun i l => u₀ * f i l) :=
    embedding_mul_filtered_section (lattice_embedding_mono hT (Nat.pow_le_pow_right hsB (by omega))) h_mem_1062
  have h_mem_481 : (X + Y + (k₀ + k) + (X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuous_dbar_norm_sq_sum + 2) ^ cS ≤ B :=
    le_trans (pow_le_weighted_degree_bound (X + Y) k k₀ κ cS continuous_dbar_norm_sq_sum) hB
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ((cS : ℝ) + 1) * Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := ⟨_, rfl⟩
  try have h_loc_15278 := PolynomialMethods.FiniteVariableFamily.EtaleSolution.eq hE
  have inverse_matrix_relations : 0 ≤ E := by rw [hE]; positivity
  have hnum : Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) + 2 * E ≤ (2⁻¹ : ℝ) ^ (2 * κ) := by
    rw [hE]; exact exp_error_sum_le_half_pow cS κ
  have key : ∀ j, j ≤ 2 * κ → ∃ v, FilteredRationalSection D Γ 1 (k₀ + k) v ∧
      (∀ i l, AffineLieMorphism D B (t i) l → ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), isi_100 D (k₀ + k) (u₀ * f i l - v) y ≤ (2⁻¹ : ℝ) ^ j) ∧
      (∀ y ∈ D.X, ¬ WronskianValuationBounds D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuous_dbar_norm_sq_sum) y →
        isi_100 D (k₀ + k) v y ≤ (2 - 2 * (2⁻¹ : ℝ) ^ j) * E) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0, filtered_section_zero, fun i l hl y hy => ?_, fun y _ _ => ?_⟩
      · rw [sub_zero, pow_zero]; exact h_mem_2490 i l hl y hy
      · rw [local_size_zero]; simp
    | succ j ih =>
      intro hj
      obtain ⟨v, wed_100, hv1, polynomial_span_condition_holds⟩ := ih (by omega)
      have h_loc_2794 := embedding_of_filtered_section h_le_1198 wed_100 ((2 : ℂ) ^ j)
      have h_loc_25219 : differential_bound D t B (k₀ + k) (fun i l => (2 : ℂ) ^ j • (u₀ * f i l - v)) 1 := by
        unfold differential_bound box_parametrization_principle
        intro i l hl y hy
        rw [local_norm_smul, norm_pow, Complex.norm_ofNat]
        have := hv1 i l hl y hy
        calc (2 : ℝ) ^ j * isi_100 D (k₀ + k) (u₀ * f i l - v) y ≤ 2 ^ j * (2⁻¹ : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
      obtain ⟨u, hu, valuation_polynomial_data, hu2⟩ := hSc (k₀ + k) _ _ h_le_8713 h_mem_481 h_loc_2794 h_loc_25219
      unfold box_parametrization_principle at hu2
      have h_subset_95 : ∀ y ∈ D.X, ¬ WronskianValuationBounds D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuous_dbar_norm_sq_sum) y →
          isi_100 D (k₀ + k) u y ≤ E := by
        intro y hy h_loc_3150
        rw [hE]
        have hc0 : (0 : ℝ) ≤ cS := Nat.cast_nonneg cS
        exact h_mem_1416 (k₀ + k) (2 * κ + 2 * cS + 3) ((cS : ℝ) + 1) u hK (by linarith) hu
          (fun y hy => by linarith [valuation_polynomial_data y hy]) y hy h_loc_3150
      have p0 : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ j := by positivity
      have hn2 : ‖((2 : ℂ)⁻¹) ^ j‖ = (2⁻¹ : ℝ) ^ j := by rw [norm_pow, norm_inv, Complex.norm_ofNat]
      refine ⟨v + ((2 : ℂ)⁻¹) ^ j • u, filtered_section_add_1 wed_100 (filtered_section_smul hu _), fun i l hl y hy => ?_,
        fun y hy h_loc_3150 => ?_⟩
      · by_cases h_loc_3150 : WronskianValuationBounds D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ continuous_dbar_norm_sq_sum) y
        · have h2 : isi_100 D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y ≤ 1 / 2 := hu2 i l hl y hy h_loc_3150
          have e : (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (-((2 : ℂ)⁻¹) ^ j) * (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
            have : ((2 : ℂ)⁻¹) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
            linear_combination (-(u₀ y * f i l y - v y)) * this
          have hn : isi_100 D (k₀ + k) (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (2⁻¹ : ℝ) ^ j * isi_100 D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            unfold isi_100; rw [e, norm_mul, norm_neg, hn2]; ring
          rw [hn, pow_succ]
          exact mul_le_mul_of_nonneg_left (h2.trans (by norm_num)) p0
        · have a := h_le_396 i l hl y hy h_loc_3150
          have b := polynomial_span_condition_holds y (mem_domain_of_mem_theta_level hy) h_loc_3150
          have c := h_subset_95 y (mem_domain_of_mem_theta_level hy) h_loc_3150
          have s1 := local_size_sub_le_add D (k₀ + k) (u₀ * f i l) (v + ((2 : ℂ)⁻¹) ^ j • u) y
          have s2 := section_value_add D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
          rw [local_norm_smul, hn2] at s2
          have ten_101 : (2⁻¹ : ℝ) ^ (2 * κ) ≤ (2⁻¹ : ℝ) ^ (j + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
          have bracket_quadratic_form_le : (2⁻¹ : ℝ) ^ j * isi_100 D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
          have definable_formula_exists_arrays : 0 ≤ (2⁻¹ : ℝ) ^ j * E := mul_nonneg p0 inverse_matrix_relations
          nlinarith
      · have b := polynomial_span_condition_holds y hy h_loc_3150
        have c := h_subset_95 y hy h_loc_3150
        have s2 := section_value_add D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
        rw [local_norm_smul, hn2] at s2
        have bracket_quadratic_form_le : (2⁻¹ : ℝ) ^ j * isi_100 D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
        rw [pow_succ]
        nlinarith
  obtain ⟨v, wed_100, hv1, -⟩ := key (2 * κ) le_rfl
  refine ⟨v, wed_100, ?_⟩
  unfold differential_bound box_parametrization_principle
  intro i l hl y hy
  exact le_trans (hv1 i l hl y hy) (half_pow_twice_le_exp_neg κ)
end finite_scale_index.is_adjoint_weight_basis
