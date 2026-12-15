import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766
import P.LogQuadraticBound_M82282
import P.IntegralBoundLeOne_M09622

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open w_arith.E.RationalUltrascale (weighted_monomial_index cont_diff_at_complex_linear_apply)
open w_arith.E (augmented_index_sum uniform_polynomial_criterion permute_configuration)
open Ari_102 Ari_102.number_field_zeta_condition MetricCone

private theorem bounded_metric_extension_property {A : MaskedCoefficientBounds} (g : configuration_permutation_subgroup) (T : A.M.Sub Unit) :
    A.toNormalizedMeasureAction.aeval_preserves_congruence g (Mri_100.algebraic_independent_of_adjoin_eq_top T) = Mri_100.algebraic_independent_of_adjoin_eq_top (A.exists_bounded_metric_extension g T) := by
  refine Mri_100.ext (funext fun a => ?_)
  rw [A.toNormalizedMeasureAction.action_step]
  simp only [Mri_100.single_step_apply]
  split_ifs <;> simp [MaskedCoefficientBounds.exists_bounded_metric_extension]

private theorem valuation_aeval_congr {A : MaskedCoefficientBounds} (g : configuration_permutation_subgroup) (y : A.M.F) :
    A.toNormalizedMeasureAction.aeval_preserves_congruence g y.exists_maximal_ideal_of_valuation = (A.toNormalizedMeasureAction.aeval_preserves_congruence g y).exists_maximal_ideal_of_valuation := by
  show A.toNormalizedMeasureAction.aeval_preserves_congruence g (y.represents_ultralimit_scalar_action (-y.mul_volume_ball_le_lintegral_of_circle_average)) =
    (A.toNormalizedMeasureAction.aeval_preserves_congruence g y).represents_ultralimit_scalar_action (-(A.toNormalizedMeasureAction.aeval_preserves_congruence g y).mul_volume_ball_le_lintegral_of_circle_average)
  rw [A.toNormalizedMeasureAction.permutation_scalar_action, A.toNormalizedMeasureAction.projection_coloring_invariant]

private theorem permute_subspace_inv_cancel {A : MaskedCoefficientBounds} (g : configuration_permutation_subgroup) (S : A.M.Sub Unit) : A.exists_bounded_metric_extension g (A.exists_bounded_metric_extension g⁻¹ S) = S := by
  simp only [MaskedCoefficientBounds.exists_bounded_metric_extension]
  rw [← A.arithmeticAction_1.mul g g⁻¹ Unit S, mul_inv_cancel, A.arithmeticAction_1.one]

theorem core_estimate_holds : core_estimate_2 := by
  intro A C J c log_104 eL eg q Λ p g x x' S K exists_ring_maps_with_nilpotent_images hS hK hp blo_104 hc hx' hU hL hg
  have hm : Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.paired_integrals_eq_diagonal
  have analytic_condition_12 : A.exists_bounded_metric_extension g (A.exists_bounded_metric_extension g⁻¹ S) = S := permute_subspace_inv_cancel g S
  have h_loc_14079 : A.GeneratedSublattice (A.exists_bounded_metric_extension g⁻¹ S) := hS.arithmeticAction_1 g⁻¹
  have integral_base_of_positive_level := (exists_ring_maps_with_nilpotent_images.configuration_mem_of_cases q p S K hS hK).2
  have h_loc_6244 := hU (S ⊔ K) (Or.inl rfl)
  have h_loc_22622 := hU (S ⊓ K) (Or.inr rfl)
  have h_loc_24946 := hL K
  have h_loc_23631 := hL (A.exists_bounded_metric_extension g⁻¹ S)
  have h_loc_10597 := (exists_ring_maps_with_nilpotent_images.inv q g p).1 _ h_loc_14079
  have h_loc_2942 := (exists_ring_maps_with_nilpotent_images.inv q g Λ).1 _ h_loc_14079
  rw [analytic_condition_12] at h_loc_10597 h_loc_2942
  have hgp : (A.exi_101 q).compact_chart_density_gluing (g • p) = 0 := by rw [(A.density_smul q g p).1]; exact hp
  have t2 := (exists_ring_maps_with_nilpotent_images.exists_eval_growth_lipschitz q (g • p) p hgp hp).1 S
  have h_loc_18714 := (abs_le.1 t2).2
  have e1 : ∀ T : A.M.Sub Unit, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top T) x - val T * x.mul_volume_ball_le_lintegral_of_circle_average := fun T => by
    rw [Mri_100.bilinear_form_centered hm, Mri_100.residual_total_eq_val]
  have h_loc_13389 : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (A.exists_bounded_metric_extension g⁻¹ S)).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top S) (g • x) - val S * x.mul_volume_ball_le_lintegral_of_circle_average := by
    rw [← A.toNormalizedMeasureAction.pairing_permutation_invariant g, valuation_aeval_congr, valuation_aeval_congr, bounded_metric_extension_property, analytic_condition_12, Mri_100.bilinear_form_centered hm, Mri_100.residual_total_eq_val,
      A.toNormalizedMeasureAction.projection_coloring_invariant]
    rfl
  have derivation_of_vanishing_relations := Mri_100.bilinear_difference_le_value_gap (le_sup_right : K ≤ S ⊔ K) hc
  have exists_natural_matrix_embedding := Mri_100.bilinear_difference_lower_bound (inf_le_left : S ⊓ K ≤ S) hx'
  have n1 := pairing_sub_le_dist_mul_norm (Mri_100.algebraic_independent_of_adjoin_eq_top S) x' x
  have power_growth_estimate_of_le_pow := pairing_sub_le_dist_mul_norm (Mri_100.algebraic_independent_of_adjoin_eq_top (S ⊓ K)) x x'
  have polynomial_bound_by_sixth_power := pairing_sub_le_dist_mul_norm (Mri_100.algebraic_independent_of_adjoin_eq_top S) x (g • x)
  have evr_100 := Ari_102.PrimeLocalAnalysis.AverageEstimates.integral_bound_le_one hm S
  have blm_100 := Ari_102.PrimeLocalAnalysis.AverageEstimates.integral_bound_le_one hm (S ⊓ K)
  have d1 : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg evr_100
  have d2 : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg blm_100
  have d3 : isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg evr_100
  have orbit_height : val (S ⊔ K) * x.mul_volume_ball_le_lintegral_of_circle_average + val (S ⊓ K) * x.mul_volume_ball_le_lintegral_of_circle_average = val S * x.mul_volume_ball_le_lintegral_of_circle_average + val K * x.mul_volume_ball_le_lintegral_of_circle_average := by
    rw [← add_mul, ← add_mul, Con_101.sym_101]
  have hrel := Con_101.rel_eq_val_sup_sub S K
  have hB : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (S ⊔ K)).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation + matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (S ⊓ K)).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation - matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top K).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation -
      matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (A.exists_bounded_metric_extension g⁻¹ S)).exists_maximal_ideal_of_valuation x.exists_maximal_ideal_of_valuation ≤ c * Con_101.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, h_loc_13389, hrel]
    linarith
  have hJB := mul_le_mul_of_nonneg_left hB blo_104
  linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
