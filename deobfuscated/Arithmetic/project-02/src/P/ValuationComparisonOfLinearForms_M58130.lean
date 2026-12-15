module
public import P.PresentationGrowthBound_M92014
public import P.UniformBasisBound_M14239

@[expose] public section

noncomputable section

open w_arith.V.EffectiveForm_1 Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {R : Type} [CommRing R] {ν : WeightedRingFiltration R} {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ} {s : WeightedBasisData}
include hG

namespace BranchCoordinateData.UniformBasisBound

variable {t : BranchCoordinateData s R} (ht : t.UniformBasisBound ν (G^[i] b))
include ht

theorem wei_123 (q : admissible_support_index (Fin s.β.r)) : ν.size (t.tangent_minor_cross_identity q) ≤ G^[i + 2] b := by
  unfold BranchCoordinateData.tangent_minor_cross_identity BranchCoordinateData.value_1 PolynomialDegreeParameters.fin_indexed_coefficient
  exact ν.mat_101 hG (ν.functional_sub_le_of_replacement hG (ht.branch _) (ht.branch _)) (hG.up (ht.branch _) (by omega))

theorem dist_center_le_four (η : s.polynomial_family_index_1) : ν.size (t.exists_balanced_affine_rescaling η) ≤ G^[i] b := by
  cases η with
  | inl c => exact ν.nonneg_of_filtration_level hG
  | inr v => exact ht.branch _

theorem error_size_le_iterate (η : s.polynomial_family_index_1) : ν.size (t.exists_nonneg_error_bound η) ≤ G^[i + 1] b := by
  cases η with
  | inl c => exact ν.one_le_log_norm_discr_sum hG
  | inr v => exact ν.functional_sub_le_of_replacement hG (ht.branch _) (ht.branch _)

theorem indexed_coeff_size_le_iterate (η : s.polynomial_family_index_1) : ν.size (t.polynomial_index_coefficient η) ≤ G^[i] b := by
  cases η with
  | inl c => exact ν.one_le_log_norm_discr_sum hG
  | inr v => exact ht.branch _

variable (hs : s.UniformBasisBound (G^[i] b))
include hs

theorem presentation_growth_bound (c : s.σ.Γ) : ν.energy_gap_le_perturbed_norm_sq.size (t.exists_local_hypersurface_presentation c) ≤ G^[i + 10] b :=
  hs.model.presentation_growth_bound hG ht.core c

theorem auxiliary_transform_iterate_bound (c : s.σ.Γ) (a : s.σ.FilteredRationalSection) : ν.energy_gap_le_perturbed_norm_sq.size (t.auxiliary_variable_polynomial_transform c a) ≤ G^[i + 10] b :=
  hs.model.auxiliary_transform_iterate_bound hG ht.core c a

theorem size_restrict_to_line_le_1 (η : s.polynomial_family_index_1) : ν.map_pow_and_aeval_of_map_mul_right.size (t.restrict_to_line η) ≤ G^[i + 5] b := by
  cases η with
  | inl c => exact hG.up (ν.cubic_coordinate_le hG (i := i)) (by omega)
  | inr v => exact hs.branch.finite_family_polynomial_size_le hG ht.branch

theorem size_indexed_relation_le (η : s.polynomial_family_index_1) : ν.map_pow_and_aeval_of_map_mul_right.size (t.one_or_variable_of_coordinate η) ≤ G^[i + 7] b := by
  unfold BranchCoordinateData.one_or_variable_of_coordinate
  refine ν.map_pow_and_aeval_of_map_mul_right.mat_101 hG (hG.up (ν.size_const_le_iterate hG (ht.indexed_coeff_size_le_iterate hG η)) (by omega)) ?_
  exact ν.map_pow_and_aeval_of_map_mul_right.functional_sub_le_of_replacement hG (ht.size_restrict_to_line_le_1 hG hs η) (hG.up (ν.size_const_le_iterate hG (ht.dist_center_le_four hG η)) (by omega))

theorem bivariate_family_size_le_iterate (η : s.polynomial_family_index_1) : ν.energy_gap_le_perturbed_norm_sq.size (t.auxiliary_bivariate_family η) ≤ G^[i + 16] b := by
  cases η with
  | inl c =>
    simp only [BranchCoordinateData.auxiliary_bivariate_family]
    have hd := ν.map_pow_and_aeval_of_map_mul_right.derivative_size_le_iterate hG (ht.presentation_growth_bound hG hs c)
    exact hG.up (ν.energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG hd (hG.up (hs.model.genus_expression_le_iterate_add_three hG) (by omega))) (by omega)
  | inr v =>
    simp only [BranchCoordinateData.auxiliary_bivariate_family]
    have wed_100 := ν.size_indexed_polynomial_le hG (hG.card_fin_le_iterate (hG.up hs.branch.values (show i ≤ i + 2 by omega)))
      (ht.wei_123 hG) v
    have hc := ν.integral_structure_iteration_bound hG wed_100 (ht.size_indexed_relation_le hG hs (.inr v))
    exact hG.up (ν.map_pow_and_aeval_of_map_mul_right.size_const_le_iterate hG hc) (by omega)

theorem valuation_comparison_of_linear_forms {sc : dimension_indexed_polynomial_indices s.σ.g → R} (aev_102 : ∀ c, ν.size (sc c) ≤ G^[i] b) (η : s.polynomial_family_index_1) :
    (t.valuation_comparison_of_linear_forms sc η).UniformBasisBound ν (G^[i + 20] b) where
  exists_local_hypersurface_presentation := hG.up (ht.presentation_growth_bound hG hs _) (by omega)
  poly := hG.up (ht.size_restrict_to_line_le_1 hG hs η) (by omega)
  centre := hG.up (ht.dist_center_le_four hG η) (by omega)
  radius := hG.up (ht.error_size_le_iterate hG η) (by omega)
  polynomial_index_coefficient := hG.up (ht.indexed_coeff_size_le_iterate hG η) (by omega)
  denom := hG.up (ht.denom η) (by omega)
  num c := by
    have hC : ν.energy_gap_le_perturbed_norm_sq.size (C (C (sc c))) ≤ G^[i + 17] b :=
      hG.up (ν.map_pow_and_aeval_of_map_mul_right.size_const_le_iterate hG (ν.size_const_le_iterate hG (aev_102 c))) (by omega)
    refine hG.up (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG hC ?_) (show i + 18 ≤ i + 20 by omega)
    rcases c with k | _ | _
    · have hw : k.1.1 ≤ G^[i + 10] b := hG.up (exponent_le_sum_exponent_of_injective hG hs.model.prime_matrix_condition_of_siegel_geometry k.1) (by omega)
      have hp := ν.energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG (hG.up (ht.polynomial_list_entry η) (show i ≤ i + 10 by omega)) hw
      exact hG.up (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (hG.up (ht.auxiliary_transform_iterate_bound hG hs _ _) (by omega)) hp) (by omega)
    · exact hG.up (ν.map_pow_and_aeval_of_map_mul_right.cubic_coordinate_le hG (i := i)) (by omega)
    · exact hG.up (ht.bivariate_family_size_le_iterate hG hs η) (by omega)
  weight c := hG.up (hs.coefficient_bound_le_iterate hG c) (by omega)

end BranchCoordinateData.UniformBasisBound

theorem FiberLineRelation.UniformBasisBound.size_indexed_relation_le {κ : Type} {L : FiberLineRelation κ R} (h : L.UniformBasisBound ν (G^[i] b)) :
    ν.map_pow_and_aeval_of_map_mul_right.size L.one_or_variable_of_coordinate ≤ G^[i + 2] b := by
  unfold FiberLineRelation.one_or_variable_of_coordinate
  exact ν.map_pow_and_aeval_of_map_mul_right.mat_101 hG (hG.up (ν.size_const_le_iterate hG h.polynomial_index_coefficient) (by omega)) (ν.map_pow_and_aeval_of_map_mul_right.functional_sub_le_of_replacement hG h.poly (ν.size_const_le_iterate hG h.centre))

theorem PrimitiveElementDerivationData.UniformBasisBound.auxiliary_poly_size_le {P : PrimitiveElementDerivationData R} (h : P.UniformBasisBound ν (G^[i] b)) :
    ν.map_pow_and_aeval_of_map_mul_right.size P.auxiliary_poly ≤ G^[i + 2] b := by
  unfold PrimitiveElementDerivationData.auxiliary_poly
  exact ν.map_pow_and_aeval_of_map_mul_right.mat_101 hG (hG.up (ν.size_const_le_iterate hG h.lcInv) (by omega)) (ν.map_pow_and_aeval_of_map_mul_right.exp_bound_of_scale_separation hG h.eqn 0)

end w_arith.scalar_extension_condition_1
