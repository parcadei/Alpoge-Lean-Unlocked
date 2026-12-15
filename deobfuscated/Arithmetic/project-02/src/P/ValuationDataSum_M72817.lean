import P.DisjointIndexBlocks_M18618
import P.AbsBSubLe_M65945
import P.IndependentSumMatrixEstimate_M99878
import P.MatrixFamilyPairingComm_M10674
import P.ExistsSeqLiftWithAlgebraicExtension_M03765

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Had_100

namespace place_midpoint_bound
theorem valuation_data_sum {L : Type*} [CompleteValuedLattice L] (u w : Mri_100 L) : (u ⊞₂ w).exists_maximal_ideal_of_valuation = u.exists_maximal_ideal_of_valuation ⊞₂ w.exists_maximal_ideal_of_valuation := by
  symm
  rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm, Mri_100.scalar_action_add_left, MetricCone.binary_sum_comm,
    Mri_100.shift_shift_1, Mri_100.filtration_sum_projection, neg_add_rev]

theorem sq_sub_twice_error_le_sq {s D e : ℝ} (h : s ^ 2 - e ≤ s * D) : s ^ 2 - 2 * e ≤ D ^ 2 := by nlinarith [sq_nonneg (D - s)]

variable {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : Place_1 𝔏)
theorem filtration_pairing_lower_bound {x x' : Mri_100 𝔏} {c : ℝ} (h : v.b x' (v.exists_fixed_tripotent_of_idempotent x) - matrix_family_bilinear_form x.exists_maximal_ideal_of_valuation x'.exists_maximal_ideal_of_valuation ≤ c)
    (h' : v.b x (v.exists_fixed_tripotent_of_idempotent x') - matrix_family_bilinear_form x'.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation ≤ c) :
    dist x.exists_maximal_ideal_of_valuation x'.exists_maximal_ideal_of_valuation ^ 2 - 6 * c - 4 * (isi_100 x.exists_maximal_ideal_of_valuation * √c) ≤ dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent x') ^ 2 := by
  have short : ∀ y z, dist (v.exists_fixed_tripotent_of_idempotent y) (v.exists_fixed_tripotent_of_idempotent z) ≤ dist y.exists_maximal_ideal_of_valuation z.exists_maximal_ideal_of_valuation := fun y z => (v.filtration_projection_properties y z).1
  have two : (x ⊞₂ (2 : ℝ≥0) • x').exists_maximal_ideal_of_valuation = x.exists_maximal_ideal_of_valuation ⊞₂ (2 : ℝ≥0) • x'.exists_maximal_ideal_of_valuation := by rw [valuation_data_sum, Mri_100.filtration_value_smul]
  have h_le_7402 : matrix_family_bilinear_form x.exists_maximal_ideal_of_valuation x'.exists_maximal_ideal_of_valuation + 2 * isi_100 x'.exists_maximal_ideal_of_valuation ^ 2 ≤ matrix_family_bilinear_form x'.exists_maximal_ideal_of_valuation (x.exists_maximal_ideal_of_valuation ⊞₂ (2 : ℝ≥0) • x'.exists_maximal_ideal_of_valuation) := by
    have := pairing_box_add_of_opposite x'.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation ((2 : ℝ≥0) • x'.exists_maximal_ideal_of_valuation)
    rwa [matrix_family_bilinear_form_smul_right, pairing_self_eq_norm_sq, matrix_family_pairing_comm, NNReal.coe_ofNat] at this
  have d₀₁ : dist (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ x')) (v.exists_fixed_tripotent_of_idempotent x) ≤ isi_100 x'.exists_maximal_ideal_of_valuation := E.BlockNormalForm.integral_estimate_le_maximal v x x'
  have d₁₂ : dist (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ x')) (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ (2 : ℝ≥0) • x')) ≤ isi_100 x'.exists_maximal_ideal_of_valuation := by
    refine (short _ _).trans ?_
    have e : (2 : ℝ≥0) • x'.exists_maximal_ideal_of_valuation = x'.exists_maximal_ideal_of_valuation ⊞₂ x'.exists_maximal_ideal_of_valuation := by
      simpa only [one_smul, one_add_one_eq_two] using (smul_add_smul_same 1 1 x'.exists_maximal_ideal_of_valuation).symm
    rw [two, valuation_data_sum, e]
    simpa only [dist_self, zero_add, dist_add_right_1] using dist_translate_scaled_sum x.exists_maximal_ideal_of_valuation x'.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation (x'.exists_maximal_ideal_of_valuation ⊞₂ x'.exists_maximal_ideal_of_valuation)
  have h_le_2231 : isi_100 x'.exists_maximal_ideal_of_valuation ^ 2 - 2 * (c / 2) ≤ (dist (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ (2 : ℝ≥0) • x')) / 2) ^ 2 := by
    refine sq_sub_twice_error_le_sq ?_
    have exists_eval_growth_lipschitz := (abs_le.1 (E.BlockNormalForm.abs_b_sub_le v x' (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ (2 : ℝ≥0) • x')))).1
    have low := (v.pairing_le_and_dist_sq_le x' (x ⊞₂ (2 : ℝ≥0) • x')).1
    rw [two] at low
    linarith
  have mab_100 : dist (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ x')) (mid (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ (2 : ℝ≥0) • x'))) ≤ √c := by
    refine Real.le_sqrt_of_sq_le ((dist_midpoint_sq_le _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₀₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₁₂ 2
    linarith
  have nonproportional_of_distinct_unit_residues : isi_100 x.exists_maximal_ideal_of_valuation ^ 2 - 2 * (c + isi_100 x.exists_maximal_ideal_of_valuation * √c) ≤
      dist (v.exists_fixed_tripotent_of_idempotent x') (mid (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ (2 : ℝ≥0) • x'))) ^ 2 := by
    refine sq_sub_twice_error_le_sq ?_
    have exists_eval_growth_lipschitz := (abs_le.1 (E.BlockNormalForm.abs_b_sub_le v x (v.exists_fixed_tripotent_of_idempotent x') (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ x')))).1
    have low := (v.pairing_le_and_dist_sq_le x (x ⊞₂ x')).1
    have sup := pairing_box_add_of_opposite x.exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation x'.exists_maximal_ideal_of_valuation
    have exi_200 := mul_le_mul_of_nonneg_left ((dist_triangle_right (v.exists_fixed_tripotent_of_idempotent x') (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ x')) _).trans
      (add_le_add le_rfl mab_100)) (matrix_norm_nonneg x.exists_maximal_ideal_of_valuation)
    rw [valuation_data_sum] at low
    rw [pairing_self_eq_norm_sq] at sup
    rw [matrix_family_pairing_comm] at h'
    linarith
  have side : dist (v.exists_fixed_tripotent_of_idempotent x') (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ (2 : ℝ≥0) • x')) ^ 2 ≤ isi_100 x.exists_maximal_ideal_of_valuation ^ 2 + isi_100 x'.exists_maximal_ideal_of_valuation ^ 2 + 2 * matrix_family_bilinear_form x.exists_maximal_ideal_of_valuation x'.exists_maximal_ideal_of_valuation := by
    refine (pow_le_pow_left₀ dist_nonneg (short _ _) 2).trans ?_
    rw [two, dist_sq_eq_symm_integral, norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, NNReal.coe_ofNat]
    linarith
  have cn := dist_midpoint_sq_le (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent (x ⊞₂ (2 : ℝ≥0) • x')) (v.exists_fixed_tripotent_of_idempotent x')
  rw [dist_sq_eq_symm_integral, dist_comm]
  linarith
end place_midpoint_bound

theorem place_midpoint_bound_holds : place_midpoint_bound_hypothesis := by
  intro 𝔏 _ v x x' T c h h'
  have c0 : 0 ≤ c := le_trans (sub_nonneg.2 (v.pairing_le_and_dist_sq_le x x').1) (matrix_family_pairing_comm x.exists_maximal_ideal_of_valuation x'.exists_maximal_ideal_of_valuation ▸ h')
  have mean : ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x')).exists_maximal_ideal_of_valuation = mid x.exists_maximal_ideal_of_valuation x'.exists_maximal_ideal_of_valuation := by
    rw [Mri_100.filtration_value_smul, place_midpoint_bound.valuation_data_sum, midpoint_eq_half_smul_sum, one_div]
  have mat_110 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have d₁ : dist (v.exists_fixed_tripotent_of_idempotent ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.exists_fixed_tripotent_of_idempotent x) ≤ 1 / 2 * dist x.exists_maximal_ideal_of_valuation x'.exists_maximal_ideal_of_valuation := by
    refine (v.filtration_projection_properties _ _).1.trans_eq ?_
    rw [mean, dist_comm, mid, dist_interpolate_1 _ _ mat_110]
  have d₂ : dist (v.exists_fixed_tripotent_of_idempotent ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (v.exists_fixed_tripotent_of_idempotent x') ≤ (1 - 1 / 2) * dist x.exists_maximal_ideal_of_valuation x'.exists_maximal_ideal_of_valuation := by
    refine (v.filtration_projection_properties _ _).1.trans_eq ?_
    rw [mean, mid, dist_segment_right_1 _ _ mat_110]
  have mab_100 : dist (v.exists_fixed_tripotent_of_idempotent ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent x')) ≤ √(2 * c + isi_100 x.exists_maximal_ideal_of_valuation * √c) := by
    refine Real.le_sqrt_of_sq_le ((dist_midpoint_sq_le _ _ _).trans ?_)
    have h₁ := pow_le_pow_left₀ dist_nonneg d₁ 2
    have h₂ := pow_le_pow_left₀ dist_nonneg d₂ 2
    have h₃ := place_midpoint_bound.filtration_pairing_lower_bound v h h'
    linarith
  have labelled_row_relation := v.busemann_function_condition T (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent x') _ mat_110
  have exists_eval_growth_lipschitz := (abs_le.1 (E.BlockNormalForm.abs_b_sub_le v T (v.exists_fixed_tripotent_of_idempotent ((2 : ℝ≥0)⁻¹ • (x ⊞₂ x'))) (mid (v.exists_fixed_tripotent_of_idempotent x) (v.exists_fixed_tripotent_of_idempotent x')))).1
  have := mul_le_mul_of_nonneg_left mab_100 (matrix_norm_nonneg T.exists_maximal_ideal_of_valuation)
  rw [mid] at exists_eval_growth_lipschitz this
  linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
