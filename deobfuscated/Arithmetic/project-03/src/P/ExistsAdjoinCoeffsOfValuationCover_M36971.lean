module
public import P.ExistsQuarticDuplicationMatrix_M64471
public import P.HomogeneousPullbackComparison_M21124
public import P.ValuationComparisonOfLinearForms_M58130
public import P.MonicRelationFromPointwiseBounds_M28838
import all P.MonicRelationFromPointwiseBounds_M28838

@[expose] public section

noncomputable section

open w_arith.V.EffectiveForm_1 Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : WeightedRingFiltration R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ} {s : WeightedBasisData}
include hG

private theorem indexed_coordinate_family_condition.exists_adjoin_coeffs_of_valuation_cover (h : indexed_coordinate_family_condition ν (G^[i + 2] b) π ρ) {u v : R} (hu : ν.size u ≤ G^[i] b)
    (wed_100 : ν.size v ≤ G^[i] b) (H : ρ u * ρ v = 1) : π u * π v = 1 := by
  have hk := h.eq hG (i := i + 1) (ν.mat_101 hG hu wed_100) (ν.one_le_log_norm_discr_sum hG) (by rw [map_mul, map_one]; exact H)
  rwa [map_mul, map_one] at hk

theorem indexed_coordinate_family_condition.normalized_scaling_map (h : indexed_coordinate_family_condition ν (G^[i + 60] b) π ρ) (hs : s.UniformBasisBound (G^[i] b)) {t : BranchCoordinateData s R}
    (ht : t.UniformBasisBound ν (G^[i] b)) (H : (t.map_abelian_variety_points ρ).IsNormalizedClassScaling) : (t.map_abelian_variety_points π).IsNormalizedClassScaling := by
  have hp := hs.model.genus_expression_le_iterate_add_three hG
  have hp2 : s.σ.eight_times_genus_sub_one ^ 2 ≤ G^[i + 4] b := by
    rw [pow_two]
    exact hG.mat_101 hp hp
  refine ⟨h.exists_quartic_duplication_matrix hG hs.model ht.core H.core,
    (h.exists_prime_le_of_derivative_det_not_mem hG (i := i + 40) (by omega)).homogeneous_pullback_comparison hG hs.model hs.branch ht.core ht.branch H.branch, fun k => ?_,
    (h.exists_prime_le_of_derivative_det_not_mem hG (by omega)).exists_adjoin_coeffs_of_valuation_cover hG ht.U ht.size_le_2 H.mul_inverse_eq_one, (h.exists_prime_le_of_derivative_det_not_mem hG (by omega)).exists_adjoin_coeffs_of_valuation_cover hG ht.q ht.computable_inv H.mul_inverse,
    fun η => (h.exists_prime_le_of_derivative_det_not_mem hG (i := i + 3) (by omega)).polynomial_condition_descends hG (ht.family_size_le η) (ht.denom η) (H.nonzero η),
    fun η => ?_⟩
  · have hd : k.1 * s.σ.eight_times_genus_sub_one ^ 2 ≤ G^[i + 6] b :=
      hG.mat_101 (hG.up (exponent_le_sum_exponent_of_injective hG hs.model.prime_matrix_condition_of_siegel_geometry k) (by omega)) (hG.up hp2 (by omega))
    exact (h.exists_prime_le_of_derivative_det_not_mem hG (i := i + 6 + 30) (by omega)).theta_differentiability_estimate hG (hs.model.mono (hG.iterate_le_size_add_mul (by omega) le_rfl))
      (fun l => hG.up (ht.core l) (by omega)) hd (fun a q => hG.up (ht.left k a q) (by omega)) (H.independent k)
  · have hm := ValuativeRankOneBounds.local_presentation_monic t.core (s.standard_chart η)
    have hP : ν.energy_gap_le_perturbed_norm_sq.size (t.exists_local_hypersurface_presentation (s.standard_chart η)) ≤ G^[i + 19] b := hG.up (ht.presentation_growth_bound hG hs _) (by omega)
    have hE : ν.energy_gap_le_perturbed_norm_sq.size (t.polynomial_list_entry η * (derivative (t.exists_local_hypersurface_presentation (s.standard_chart η)) ^ s.σ.eight_times_genus_sub_one *
        C (derivative (t.restrict_to_line η))) - C (C (t.exists_nonneg_error_bound η)) * t.auxiliary_bivariate_family η * C ((t.denom η).comp (t.one_or_variable_of_coordinate η))) ≤
        G^[i + 19] b := by
      have hD := ν.map_pow_and_aeval_of_map_mul_right.derivative_size_le_iterate hG (ht.presentation_growth_bound hG hs (s.standard_chart η))
      have hL := ν.map_pow_and_aeval_of_map_mul_right.size_const_le_iterate hG (ν.derivative_size_le_iterate hG (ht.size_restrict_to_line_le_1 hG hs η))
      have hK := ν.map_pow_and_aeval_of_map_mul_right.size_const_le_iterate hG (ν.integral_structure_iteration_bound hG (hG.up (ht.denom η) (by omega)) (ht.size_indexed_relation_le hG hs η))
      have hR := ν.map_pow_and_aeval_of_map_mul_right.size_const_le_iterate hG (ν.size_const_le_iterate hG (ht.error_size_le_iterate hG η))
      refine ν.energy_gap_le_perturbed_norm_sq.functional_sub_le_of_replacement hG (hG.up (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (hG.up (ht.polynomial_list_entry η) (by omega))
        (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (ν.energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG hD (hG.up hp (by omega))) (hG.up hL (by omega)))) (by omega))
        (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (hG.up hR (by omega)) (ht.bivariate_family_size_le_iterate hG hs η)) (hG.up hK (by omega)))
    have hc := H.polynomial_list_entry η
    rw [← BranchCoordinateData.map_bivariate_relation, BranchCoordinateData.hypersurface_presentation_map] at hc
    have hd := (h.exists_prime_le_of_derivative_det_not_mem hG (i := i + 19 + 10) (by omega)).map_dvd_of_size_bound hG hm hP hE hc
    rwa [BranchCoordinateData.map_bivariate_relation, ← BranchCoordinateData.hypersurface_presentation_map] at hd

end w_arith.scalar_extension_condition_1
