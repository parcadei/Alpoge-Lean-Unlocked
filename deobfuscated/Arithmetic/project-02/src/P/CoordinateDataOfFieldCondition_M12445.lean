module
public import P.NestedAevalEqMapEval_M13499
public import P.BoundedResidueCoordinatesUnique_M47451
public import P.SpecializationGeneratorIdentities_M70769

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace LocalPolynomialData.GaloisRestrictionWitness

variable {s : WeightedBasisData} {d : ℕ} {la : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d} {X : ApproximateRootTranslations s.σ.g d}
  {e : Fin (dimension_degree_bound s.σ.g d) → X.K} {C : LocalPolynomialData la X e} {f : chart_finite_index s.σ.g → X.K} {b : BranchCoordinateData s X.F}
  (h : C.GaloisRestrictionWitness f b) (sc : dimension_indexed_polynomial_indices s.σ.g → X.F) (η : s.polynomial_family_index_1)
include h

theorem supremum_eq_max_value {q : admissible_support_index (Fin s.β.r)} (hq : q.2.2.1 ≠ q.2.2.2) : b.tangent_minor_cross_identity q = FramePoleData.cross_ratio C.a q := by
  rw [BranchCoordinateData.supremum_eq_max_value h.polynomial_condition_of_genus_bound.branch hq, h.value]

private theorem plane_function_field_presentation :
    PlaneFunctionFieldPresentation (C.x_coord (s.standard_chart η)) (C.affine_y (s.standard_chart η)) (b.exists_local_hypersurface_presentation (s.standard_chart η)) := by
  rw [h.exists_local_hypersurface_presentation]
  exact (C.smooth_coordinates_of_affine_open _).coordinate_data_of_field_condition

theorem coordinate_data_of_field_condition : PlaneFunctionFieldPresentation (C.x_coord (s.standard_chart η)) (C.affine_y (s.standard_chart η)) (b.valuation_comparison_of_linear_forms sc η).G :=
  h.plane_function_field_presentation η

theorem comparison_polynomial_units : (b.valuation_comparison_of_linear_forms sc η).PolynomialUnitConditions s.σ.eight_times_genus_sub_one (s.polynomial_index_degree η) :=
  BranchCoordinateData.polynomial_index_degree_conditions h.polynomial_condition_of_genus_bound.branch sc η

theorem common_denominator_nonzero : (b.valuation_comparison_of_linear_forms sc η).D ≠ 0 := by
  intro h0
  have h1 := h.polynomial_condition_of_genus_bound.nonzero η
  change b.denom η = 0 at h0
  rw [polynomial_degree_relation, h0, mul_zero, coeff_zero] at h1
  exact zero_ne_one h1

private theorem eval_indexed_relation_polynomial : aeval (C.x_coord (s.standard_chart η)) (b.one_or_variable_of_coordinate η) = C.normalized_coordinate_value η := by
  rcases η with c | v
  · simp [BranchCoordinateData.one_or_variable_of_coordinate, BranchCoordinateData.polynomial_index_coefficient, BranchCoordinateData.restrict_to_line, BranchCoordinateData.exists_balanced_affine_rescaling, LocalPolynomialData.normalized_coordinate_value,
      WeightedBasisData.standard_chart]
  · rw [BranchCoordinateData.branch_value_ratio h.polynomial_condition_of_genus_bound.branch, h.poly, h.value]
    rfl

theorem bounded_residue_coordinates_unique : (b.valuation_comparison_of_linear_forms sc η).exists_geometric_bound_of_generators (C.x_coord (s.standard_chart η)) = C.normalized_coordinate_value η :=
  h.eval_indexed_relation_polynomial η

private theorem eval_auxiliary_eq_frame_pole_value :
    aevalAeval (C.x_coord (s.standard_chart η)) (C.affine_y (s.standard_chart η)) (b.auxiliary_bivariate_family η) = C.frame_pole_value η := by
  rcases η with c | v
  · simp only [BranchCoordinateData.auxiliary_bivariate_family, map_pow, LocalPolynomialData.frame_pole_value, LocalPolynomialData.regular_away_from_pole_criterion, WeightedBasisData.standard_chart, Sum.elim_inl,
      id, h.exists_local_hypersurface_presentation]
  · rw [BranchCoordinateData.tangent_relation_identity, BranchCoordinateData.indexed_polynomial_cross_ratio h.polynomial_condition_of_genus_bound.branch, h.value,
      h.eval_indexed_relation_polynomial]
    rfl

theorem value_eq_sum_over_extensions (c : dimension_indexed_polynomial_indices s.σ.g) :
    (b.valuation_comparison_of_linear_forms sc η).value_1 (C.x_coord (s.standard_chart η)) (C.affine_y (s.standard_chart η)) c = sc c • C.transformed_coordinate_bound f η c := by
  rcases c with i | _ | _
  · have hx := h.plane_function_field_presentation η
    have hG : aevalAeval (C.x_coord (s.standard_chart η)) (C.affine_y (s.standard_chart η))
        (derivative (b.exists_local_hypersurface_presentation (s.standard_chart η))) ≠ 0 := by
      have hm := C.frame_pole_value_ne_zero (.inl (s.standard_chart η))
      simp only [LocalPolynomialData.frame_pole_value, LocalPolynomialData.regular_away_from_pole_criterion] at hm
      rw [h.exists_local_hypersurface_presentation]
      exact ne_zero_pow (by have := ValuativeRankOneBounds.eight_le_genus_bound s.σ; omega) hm
    have hnum := h.auxiliary_variable_polynomial_transform (s.standard_chart η) i
    simp only [LocalPolynomialData.regular_away_from_pole_criterion, ← h.exists_local_hypersurface_presentation] at hnum
    have key := h.polynomial_condition_of_genus_bound.derivation_basis_transform (sc := sc) hx hG (rat_func_derivation X.F X.x) i hnum
    rw [h.eval_indexed_relation_polynomial, h.eval_auxiliary_eq_frame_pole_value] at key
    obtain ⟨-, hinv⟩ := C.normalized_derivation_mul_eq_one η
    have hw : (rat_func_derivation X.F (C.normalized_coordinate_value η) X.x * rat_func_derivation X.F X.x (C.normalized_coordinate_value η)) ^ i.1.1 = 1 := by
      rw [hinv, one_pow]
    simp only [LocalPolynomialData.transformed_coordinate_bound, Frame.triv, LocalPolynomialData.valuation_comparison_of_linear_forms, LinearMap.mulRight_apply, Algebra.smul_def]
    linear_combination
      (-(b.valuation_comparison_of_linear_forms sc η).value_1 (C.x_coord (s.standard_chart η)) (C.affine_y (s.standard_chart η)) (.inl i)) * hw +
        rat_func_derivation X.F (C.normalized_coordinate_value η) X.x ^ i.1.1 * key
  · rw [BranchCoordinateData.linear_form_false_coordinate, Algebra.smul_def]
    rfl
  · rw [BranchCoordinateData.eval_true_coordinate, h.eval_auxiliary_eq_frame_pole_value, Algebra.smul_def]
    rfl

end LocalPolynomialData.GaloisRestrictionWitness

end w_arith.scalar_extension_condition_1
