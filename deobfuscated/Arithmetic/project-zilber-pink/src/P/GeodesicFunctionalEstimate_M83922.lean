module

public import P.UniformTestBounds_M33961
public import P.ExistsResidueSpecialization_M66984
import P.EvalDetMulDet_M40034
import P.ChartComparisonOfGradedGenerators_M38698
import P.CyclicQuotientProjectionApply_M01694
import P.ProjectiveRepresentativeProperty_M59765

@[expose] public section

noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 weighted_atlas_transform Matrix
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K}

omit [Infinite K] in
theorem GradedOperatorFamilies.projective_pair_bound (S : GradedOperatorFamilies M) : ∃ S' : SpecialLinearAction M, S'.toGradedOperatorFamilies = S := by
  obtain ⟨ρ, hu, wed_100, hd⟩ := S.differential_cover_transform
  exact ⟨⟨S, ρ, fun α => congrArg Units.val (hu α), fun β => congrArg Units.val (wed_100 β),
    fun t => congrArg Units.val (hd t)⟩, rfl⟩

theorem GradedOperatorFamilies.exists_finite_measure_of_tail (S : GradedOperatorFamilies M) {ε : ℝ} (hε : 0 < ε) : ∃ (O : M.Sub Unit) (n : ℕ),
    S.UniformTestBounds O ∧ Fin_101.eta_100 O ≤ ε ∧ S.toSquareSummableGrading.finrank_le_sum_local_contributions n ≤ O ∧ S.toSquareSummableGrading.weight_lt_of_boundary_bound (-n) ≤ O := by
  obtain ⟨N, hN⟩ := S.exists_chart_measure_le hε
  exact ⟨S.chart_comparison_of_graded_generators N, N, S.uniform_test_bounds_infinite N, hN, S.positive_piece_le_chart N, S.negative_piece_le_chart N⟩

namespace SpecialLinearAction
variable (S : SpecialLinearAction M)
omit [Infinite K]

private theorem representation_special_linear (α : K) : S.ρ (special_linear_element α) = S.eva_110 α := Units.ext (S.representation_eq_sum_smul α)
private theorem representation_elementary (β : K) : S.ρ (elementary_sl_matrix β) = S.elliptic_quotient_parameter β := Units.ext (S.unipotent_expansion β)
private theorem factorization_fixes_coordinate_weight {u : M.toint_102.admissible_endomorphismsˣ} (h : u • S.toSquareSummableGrading.w₀ = S.toSquareSummableGrading.w₀) :
    exists_generic_factorization u S.toSquareSummableGrading.coordinate_weight = S.toSquareSummableGrading.coordinate_weight := fixed_of_stabilizes_steps fun a => (congrFun h ⌈a - 1 / 2⌉).le

theorem stabilizes_of_uniform_bounds {T : M.Sub Unit} (h : S.UniformTestBounds T) (g : SpecialLinearGroup (Fin 2) K) :
    Stab (S.ρ g).1 T := by
  refine (Subgroup.closure_induction (p := fun x _ => Stab (S.ρ x).1 T ∧ Stab (S.ρ x⁻¹).1 T)
    ?_ (by simp [Stab.tendsto_of_flat_valuation_transfer]) (fun x y _ _ hx hy => ?_) (fun x _ hx => ?_)
    (special_linear_generators_closure (A := K) ▸ Subgroup.mem_top g)).1
  · rintro _ (⟨α, rfl⟩ | ⟨α, rfl⟩) <;>
      simp only [map_inv, representation_special_linear, representation_elementary, GradedOperatorFamilies.eva_110, GradedOperatorFamilies.elliptic_quotient_parameter, ← GradedShiftRelations.coordinate_neg_eq_inv]
    exacts [⟨h.stab_upper_unipotent α, h.stab_upper_unipotent (-α)⟩, ⟨h.stab_lower_unipotent α, h.stab_lower_unipotent (-α)⟩]
  · simpa only [_root_.mul_inv_rev, map_mul] using ⟨hx.1.mul hy.1, hy.2.mul hx.2⟩
  · simpa only [inv_inv] using hx.symm

theorem valuation_family_zero_eq_weight : S.exists_compatible_valuation_family (0 : K) = S.toSquareSummableGrading.coordinate_weight :=
  (congrArg (exists_generic_factorization · _) (S.representation_special_linear 0)).trans (S.factorization_fixes_coordinate_weight (S.zero_determinant_action _))

theorem valuation_family_infty : S.exists_compatible_valuation_family OnePoint.infty = S.toSquareSummableGrading.w' := Mri_100.ext (funext fun a => by
  rw [exists_compatible_valuation_family, step_transform, projective_representative_infty]
  simp only [exists_uniform_distance_coefficient, map_mul, representation_special_linear, representation_elementary]
  exact congrFun (S.period_coefficient_smul_eq one_ne_zero) _)

theorem step_one_eq_transformed_ceiling (a : ℝ) : (S.exists_compatible_valuation_family (1 : K)).step a = (S.toSquareSummableGrading.finrank_le_sum_local_contributions ⌈a - 1 / 2⌉).transform_submodule (S.u 1) := by
  rw [exists_compatible_valuation_family, step_transform]; exact congrArg (int_102.Sub.transform_submodule · _) (S.representation_eq_sum_smul 1)

theorem coordinate_weight_eq_minor_valuation (g : SpecialLinearGroup (Fin 2) K) :
    exists_generic_factorization (S.ρ g) S.toSquareSummableGrading.coordinate_weight = S.exists_compatible_valuation_family (tangent_minor_cross_identity (g 0 0) (g 1 0)) := by
  obtain ⟨t, β, hb⟩ := upper_triangular_sl_factorization _ (representative_inv_mul_lower_left g)
  have hd : S.ρ (diagonal_unit t) = S.toSquareSummableGrading.tor (fun i => -2 * i - 1) t := Units.ext (S.torus_weight_expansion t)
  conv_lhs => rw [← mul_inv_cancel_left (projective_point_representative (tangent_minor_cross_identity (g 0 0) (g 1 0))) g, map_mul, unit_action_mul]
  rw [S.factorization_fixes_coordinate_weight (by rw [hb, map_mul, mul_smul, representation_elementary, S.elliptic_parameter_fixes_base_vector, hd, SquareSummableGrading.torus_fixes_base_vector]), exists_compatible_valuation_family]

private theorem geodesic_functional_estimate {s s' : OnePoint K} (h : s ≠ s') : ∃ g : SpecialLinearGroup (Fin 2) K,
    S.exists_compatible_valuation_family s = exists_generic_factorization (S.ρ g) S.toSquareSummableGrading.coordinate_weight ∧ S.exists_compatible_valuation_family s' = exists_generic_factorization (S.ρ g) S.toSquareSummableGrading.w' := by
  obtain ⟨g, hs, hs'⟩ := exists_matrix_with_projective_columns h
  refine ⟨g, by rw [coordinate_weight_eq_minor_valuation, hs], ?_⟩
  let g' : SpecialLinearGroup (Fin 2) K := g * projective_point_representative OnePoint.infty
  have e : tangent_minor_cross_identity (g' 0 0) (g' 1 0) = s' := by
    rw [← hs']; congr 1 <;> simp [g', projective_representative_property, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← e, ← coordinate_weight_eq_minor_valuation, map_mul, unit_action_mul]; exact congrArg _ S.valuation_family_infty

theorem valuation_family_comparison {s s' : OnePoint K} (h : s ≠ s') : Mri_100.compatible_ring_filtrations (S.exists_compatible_valuation_family s) (S.exists_compatible_valuation_family s') := by
  obtain ⟨g, hs, hs'⟩ := S.geodesic_functional_estimate h
  rw [hs, hs']; exact compatible_pair_unit_action _ S.toSquareSummableGrading.paired_weights_add_eq_zero

theorem truncated_valuation_family_comparison {T : M.Sub Unit} (hT : S.UniformTestBounds T) {s s' : OnePoint K} (h : s ≠ s') :
    Mri_100.filtration_pair_compatible_1 (S.exists_compatible_valuation_family s) (S.exists_compatible_valuation_family s') T := by
  obtain ⟨g, hs, hs'⟩ := S.geodesic_functional_estimate h
  rw [hs, hs']; exact filtration_pair_compatible_unit_action (S.stabilizes_of_uniform_bounds hT g) ((S.toSquareSummableGrading.com_101 T).2 hT.1)

theorem compatible_family_eq_expansion {O : M.Sub Unit} (hO : S.UniformTestBounds O) {n : ℕ} (h₁ : S.toSquareSummableGrading.finrank_le_sum_local_contributions n ≤ O)
    (h₂ : S.toSquareSummableGrading.weight_lt_of_boundary_bound (-n) ≤ O) :
    ∃ S' : SpecialLinearAction (sq_le_sum_norm_pow_sq ⊤ O le_top), S'.toSquareSummableGrading.DifferentialComparisonFamily n ∧ (∀ s, S'.exists_compatible_valuation_family s = constant_coeff_mem_range_of_expansion ⊤ O le_top (S.exists_compatible_valuation_family s)) ∧
      ∀ T, S.UniformTestBounds T → S'.UniformTestBounds (exists_residue_specialization ⊤ O le_top Unit T) :=
  ⟨S.exists_factor_cyclic_quotient hO (S.stabilizes_of_uniform_bounds hO), S.toSquareSummableGrading.cyclic_quotient_comparison hO.1 h₁ h₂, S.expansion_coeff_specialization hO (S.stabilizes_of_uniform_bounds hO),
    fun _ hT => GradedOperatorFamilies.UniformTestBounds.exists_factor_cyclic_quotient hO hT⟩

end SpecialLinearAction
end Ari_102.PrimeLocalAnalysis
