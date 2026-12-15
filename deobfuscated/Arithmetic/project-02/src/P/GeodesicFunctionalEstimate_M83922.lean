module

public import P.UniformTestBounds_M33961
public import P.ExistsResidueSpecialization_M66984
import P.EvalDetMulDet_M40034
import P.ChartComparisonOfGradedGenerators_M38698
import P.CyclicQuotientProjectionApply_M01694
import P.ProjectiveRepresentativeProperty_M59765

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 weighted_atlas_transform Matrix
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K}

omit [Infinite K] in
theorem GradedOperatorFamilies.projective_pair_bound (S : GradedOperatorFamilies M) : ∃ S' : SpecialLinearAction M, S'.toGradedOperatorFamilies = S := by
  obtain ⟨ρ, hu, wed_100, ht⟩ := S.differential_cover_transform
  exact ⟨⟨S, ρ, fun α => congrArg _ (hu α), fun β => congrArg _ (wed_100 β), fun t => congrArg _ (ht t)⟩, rfl⟩
theorem GradedOperatorFamilies.exists_finite_measure_of_tail (S : GradedOperatorFamilies M) {ε : ℝ} (hε : 0 < ε) : ∃ (O : M.Sub Unit) (n : ℕ), S.UniformTestBounds O ∧
    Fin_101.eta_100 O ≤ ε ∧ S.toSquareSummableGrading.finrank_le_sum_local_contributions n ≤ O ∧ S.toSquareSummableGrading.weight_lt_of_boundary_bound (-n) ≤ O := by
  obtain ⟨N, hN⟩ := S.exists_chart_measure_le hε
  exact ⟨S.chart_comparison_of_graded_generators N, N, S.uniform_test_bounds_infinite N, hN, S.positive_piece_le_chart N, S.negative_piece_le_chart N⟩
namespace SpecialLinearAction
variable (S : SpecialLinearAction M)
omit [Infinite K]
theorem stabilizes_of_uniform_bounds {T : M.Sub Unit} (h : S.UniformTestBounds T) (g : SpecialLinearGroup (Fin 2) K) : Stab (S.ρ g).1 T := by
  have hg : g ∈ Subgroup.closure (Set.range (special_linear_element (A := K)) ∪ Set.range elementary_sl_matrix) :=
    special_linear_generators_closure (A := K) ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨α, rfl⟩ | ⟨β, rfl⟩
    · exact S.representation_eq_sum_smul α ▸ h.stab_upper_unipotent α
    · exact S.unipotent_expansion β ▸ h.stab_lower_unipotent β
  | one => simpa using Stab.tendsto_of_flat_valuation_transfer T
  | mul g g' _ _ hg hg' => simpa using hg.mul hg'
  | inv g _ hg => simpa only [map_inv] using hg.exi_104
theorem valuation_family_zero_eq_weight : S.exists_compatible_valuation_family (0 : K) = S.toSquareSummableGrading.coordinate_weight :=
  fixed_of_stabilizes_steps fun _ => ((S.representation_eq_sum_smul 0).trans S.graded_shift_relations_of_family.mul_bad_place_weight_le_height).symm ▸ Stab.tendsto_of_flat_valuation_transfer _
theorem valuation_family_infty : S.exists_compatible_valuation_family OnePoint.infty = S.toSquareSummableGrading.w' := by
  have hu : ∀ α, S.ρ (special_linear_element α) = S.eva_110 α := fun α => Units.ext (S.representation_eq_sum_smul α)
  have wed_100 : ∀ β, S.ρ (elementary_sl_matrix β) = S.elliptic_quotient_parameter β := fun β => Units.ext (S.unipotent_expansion β)
  have e : S.ρ (projective_point_representative OnePoint.infty) = exists_uniform_distance_coefficient S.eva_110 S.elliptic_quotient_parameter 1 := by simp only [projective_representative_infty, exists_uniform_distance_coefficient, map_mul, hu, wed_100]
  refine Mri_100.ext (funext fun a => ?_)
  rw [exists_compatible_valuation_family, step_transform, e]
  exact congrFun (S.period_coefficient_smul_eq one_ne_zero) _
theorem step_one_eq_transformed_ceiling (a : ℝ) : (S.exists_compatible_valuation_family (1 : K)).step a = (S.toSquareSummableGrading.finrank_le_sum_local_contributions ⌈a - 1 / 2⌉).transform_submodule (S.u 1) := by
  rw [exists_compatible_valuation_family, step_transform, ← S.representation_eq_sum_smul]
  rfl
theorem coordinate_weight_eq_minor_valuation (g : SpecialLinearGroup (Fin 2) K) : exists_generic_factorization (S.ρ g) S.toSquareSummableGrading.coordinate_weight = S.exists_compatible_valuation_family (tangent_minor_cross_identity (g 0 0) (g 1 0)) := by
  obtain ⟨t, β, e⟩ := upper_triangular_sl_factorization _ (representative_inv_mul_lower_left g)
  have fix : exists_generic_factorization (S.ρ (diagonal_unit t * elementary_sl_matrix β)) S.toSquareSummableGrading.coordinate_weight = S.toSquareSummableGrading.coordinate_weight := fixed_of_stabilizes_steps fun a => by
    rw [map_mul, Units.val_mul, S.torus_weight_expansion, S.unipotent_expansion]
    exact (S.toSquareSummableGrading.integer_family_stable _ _).mul ((S.equivariant_theta_map_of_parameter β).trace_span_of_paired_scalars _)
  rw [exists_compatible_valuation_family, ← congrArg (exists_generic_factorization (S.ρ (projective_point_representative _))) fix, ← unit_action_mul, ← map_mul, ← e, mul_inv_cancel_left]
private theorem geodesic_functional_estimate {s s' : OnePoint K} (h : s ≠ s') : ∃ g : SpecialLinearGroup (Fin 2) K,
    S.exists_compatible_valuation_family s = exists_generic_factorization (S.ρ g) S.toSquareSummableGrading.coordinate_weight ∧ S.exists_compatible_valuation_family s' = exists_generic_factorization (S.ρ g) S.toSquareSummableGrading.w' := by
  obtain ⟨g, rfl, rfl⟩ := exists_matrix_with_projective_columns h
  refine ⟨g, (S.coordinate_weight_eq_minor_valuation g).symm, ?_⟩
  have e := S.coordinate_weight_eq_minor_valuation (g * projective_point_representative OnePoint.infty)
  rw [map_mul, unit_action_mul, ← exists_compatible_valuation_family, S.valuation_family_infty] at e
  simpa [projective_representative_property, Matrix.mul_apply, Fin.sum_univ_two] using e.symm
theorem valuation_family_comparison {s s' : OnePoint K} (h : s ≠ s') : Mri_100.compatible_ring_filtrations (S.exists_compatible_valuation_family s) (S.exists_compatible_valuation_family s') := by
  obtain ⟨g, e, e'⟩ := S.geodesic_functional_estimate h
  rw [e, e']
  exact compatible_pair_unit_action _ S.toSquareSummableGrading.paired_weights_add_eq_zero
theorem truncated_valuation_family_comparison {T : M.Sub Unit} (hT : S.UniformTestBounds T) {s s' : OnePoint K} (h : s ≠ s') :
    Mri_100.filtration_pair_compatible_1 (S.exists_compatible_valuation_family s) (S.exists_compatible_valuation_family s') T := by
  obtain ⟨g, e, e'⟩ := S.geodesic_functional_estimate h
  rw [e, e']
  exact filtration_pair_compatible_unit_action (S.stabilizes_of_uniform_bounds hT g) ((S.toSquareSummableGrading.com_101 T).2 hT.1)
theorem compatible_family_eq_expansion {O : M.Sub Unit} (hO : S.UniformTestBounds O) {n : ℕ} (h₁ : S.toSquareSummableGrading.finrank_le_sum_local_contributions n ≤ O) (h₂ : S.toSquareSummableGrading.weight_lt_of_boundary_bound (-n) ≤ O) :
    ∃ S' : SpecialLinearAction (sq_le_sum_norm_pow_sq ⊤ O le_top), S'.toSquareSummableGrading.DifferentialComparisonFamily n ∧ (∀ s, S'.exists_compatible_valuation_family s = constant_coeff_mem_range_of_expansion ⊤ O le_top (S.exists_compatible_valuation_family s)) ∧
      ∀ T, S.UniformTestBounds T → S'.UniformTestBounds (exists_residue_specialization ⊤ O le_top Unit T) :=
  ⟨S.exists_factor_cyclic_quotient hO (S.stabilizes_of_uniform_bounds hO), S.toSquareSummableGrading.cyclic_quotient_comparison hO.1 h₁ h₂, S.expansion_coeff_specialization hO _, fun _ => hO.exists_factor_cyclic_quotient⟩
end SpecialLinearAction
end Ari_102.PrimeLocalAnalysis
