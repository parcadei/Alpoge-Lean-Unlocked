module

public import P.SquareCornerBounds_M08298
import P.DistNormalizeLeOfZero_M88122

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.MeasureSum

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

theorem siegel_family_coordinate_bound {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ}
    (exists_ad_nilpotent_eigenvector_of_row_pairings : FiniteIndexData.lattice_point_condition ν pt) {t : ℝ≥0} (ht : 0 < t) (R : ℕ) (z : Fin k → Inv_100 w Γ) (X : characteristic_locus → Γ)
    (y : w.A.M.F) (hy : y.mul_volume_ball_le_lintegral_of_circle_average = 0) :
    ((k : ℝ) * t)⁻¹ * ∑ v, matrix_family_bilinear_form (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (z v).Y X)) y ≤ matrix_family_bilinear_form ((FiniteIndexData.has_100 hν pt t R z).Y X) y := by
  classical
  set D := FiniteIndexData.wei_102 hν t R z X with hD
  let nd : Fin k → OnePoint ℚ := fun v => ((ν v : ℚ) : OnePoint ℚ)
  have h_inj_25 : Function.Injective nd := by
    intro a b h
    apply hν
    have h' : ((ν a : ℚ)) = (ν b : ℚ) := OnePoint.coe_injective h
    exact_mod_cast h'
  let N : Finset (OnePoint ℚ) := Finset.univ.image nd
  let adjoint_conjugate_bracket_coordinates : OnePoint ℚ → w.A.M.F := fun u => if h : ∃ v, nd v = u then D.z h.choose else 0
  have h_loc_20426 : ∀ v, D.z v = adjoint_conjugate_bracket_coordinates (nd v) := by
    intro v
    have h : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [adjoint_conjugate_bracket_coordinates, h, dite_true]
    rw [h_inj_25 h.choose_spec]
  have hN : ∀ u, u ∈ N ↔ u ∈ Set.range nd := by
    intro u
    simp [N]
  have coefficient_linear_map_3 : ∀ v, D.polynomial_expression_bound_map_of_monomials v (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)) = 0 := by
    intro v
    simp [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, D, FiniteIndexData.wei_102, com_125.unimodular_family_construction, FiniteIndexData.projective_point_matrix, weighted_atlas_transform.field_range_le_of_ratios_generate, nd]
  let Λ := weighted_atlas_transform.ThresholdIndexedPath.tendsto_of_flat_valuation_transfer ℚ
  have hHN := D.constant_coordinate_relation Λ N adjoint_conjugate_bracket_coordinates nd hN coefficient_linear_map_3 h_loc_20426
  have h1 := hHN.le (weighted_atlas_transform.TranscendentalParameter.algebraic_relation_of_cofinite_specializations Λ y) (by
    unfold weighted_atlas_transform.TranscendentalParameter.transcendental_parameter_condition
    rw [weighted_atlas_transform.TranscendentalParameter.specialization_relation_vanishes]
    simp)
  rw [weighted_atlas_transform.TranscendentalParameter.pairing_eq_sum_local_pairings] at h1
  have hoff : D.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin pt) := by
    refine com_125.coprime_pair_unimodular_family _ _ (Int.isCoprime_iff_gcd_eq_one.2 exists_ad_nilpotent_eigenvector_of_row_pairings.1) (fun v => ?_) _ R _
    have := exists_ad_nilpotent_eigenvector_of_row_pairings.2 v
    simp only [FiniteIndexData.projective_point_matrix]
    simp
    intro h
    apply this
    linarith
  obtain ⟨s, c, hc, hs⟩ := weighted_atlas_transform.projective_sequence_ultrafilter_bound hoff.1
  have h2 := weighted_atlas_transform.TranscendentalParameter.bilinear_form_le_specialization (weighted_atlas_transform.TranscendentalParameter.algebraic_relation_of_cofinite_specializations Λ y) (D.exi_107.backward_orbit_parameter Λ 0) s
  rw [weighted_atlas_transform.TranscendentalParameter.recover_lattice_coordinate, weighted_atlas_transform.FixedPairDecomposition.specialization_field_range, weighted_atlas_transform.ThresholdIndexedPath.specialization_zero_identity] at h2
  have h3 : D.exi_107.exi_113 (weighted_atlas_transform.field_range_le_of_ratios_generate s) = D.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin pt) := by
    rw [com_125.finite_fiber_map_eq D (weighted_atlas_transform.one_point_factor_ne_zero s) hoff (by rw [hs]; simp; ring), weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion D hoff]
  have hsum : ∑ u ∈ N, matrix_family_bilinear_form (adjoint_conjugate_bracket_coordinates u) y = ∑ v, matrix_family_bilinear_form (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (z v).Y X)) y := by
    rw [Finset.sum_image (fun a _ b _ h => h_inj_25 h)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← h_loc_20426]
    rfl
  have hyc : y.exists_maximal_ideal_of_valuation = y := by
    unfold Mri_100.exists_maximal_ideal_of_valuation
    rw [hy, neg_zero, Mri_100.scalar_action_zero]
  have h_mem_2130 : matrix_family_bilinear_form (D.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin pt)).exists_maximal_ideal_of_valuation y = matrix_family_bilinear_form (D.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin pt)) y := by
    have e := Mri_100.bilinear_form_centered (L := w.A.M.Sub Unit) (by exact w.A.mass) (D.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin pt)) y
    rw [hyc, hy, mul_zero, sub_zero] at e
    exact e
  have key : ∑ v, matrix_family_bilinear_form (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (z v).Y X)) y ≤ matrix_family_bilinear_form (D.exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin pt)).exists_maximal_ideal_of_valuation y := by
    rw [h_mem_2130, matrix_family_pairing_comm, ← h3, ← hsum]
    exact h1.trans h2
  show ((k : ℝ) * t)⁻¹ * _ ≤ matrix_family_bilinear_form (((k : ℝ≥0) * t)⁻¹ • (D.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))).exists_maximal_ideal_of_valuation) y
  rw [bilinear_form_smul_left]
  push_cast
  exact mul_le_mul_of_nonneg_left key (by positivity)

end ExtendedRiemannHypothesis_1.Filter.MeasureSum
