module
public import P.MonicRelationFromPointwiseBounds_M28838
public import P.BoundedResidueCoordinatesUnique_M47451

@[expose] public section

noncomputable section

open Polynomial IntermediateField
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {s : WeightedBasisData} {k K : Type} [Field k] [Field K] [Algebra k K] {b : BranchCoordinateData s k} {η : s.polynomial_family_index_1} {x y : K}
  {sc : dimension_indexed_polynomial_indices s.σ.g → k}

namespace BranchCoordinateData

theorem exists_diagonal_derivative_element (b : BranchCoordinateData s k) (sc : dimension_indexed_polynomial_indices s.σ.g → k) (η : s.polynomial_family_index_1) (x : K) :
    (b.valuation_comparison_of_linear_forms sc η).exists_geometric_bound_of_generators x = aeval x (b.one_or_variable_of_coordinate η) := rfl

theorem eval_true_coordinate : (b.valuation_comparison_of_linear_forms sc η).value_1 x y (.inr true) =
    algebraMap k K (sc (.inr true)) * aevalAeval x y (b.auxiliary_bivariate_family η) := by
  simp [FiberLineRelation.value_1, valuation_comparison_of_linear_forms, WeightedBasisData.polynomial_index_weight_1]

theorem linear_form_false_coordinate : (b.valuation_comparison_of_linear_forms sc η).value_1 x y (.inr false) = algebraMap k K (sc (.inr false)) * y := by
  simp [FiberLineRelation.value_1, valuation_comparison_of_linear_forms, WeightedBasisData.polynomial_index_weight_1]

theorem derivation_line_restriction (D : Derivation k K K) : D (aeval x (b.one_or_variable_of_coordinate η)) =
    algebraMap k K (b.polynomial_index_coefficient η) * aeval x (derivative (b.restrict_to_line η)) * D x := by
  rw [Derivation.map_aeval, one_or_variable_of_coordinate, derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub,
    derivative_C, sub_zero, map_mul, aeval_C, smul_eq_mul]

theorem supremum_eq_max_value (h : PolynomialDegreeParameters.PolynomialIdentityWitness b.branch b.core) {q : admissible_support_index (Fin s.β.r)} (hq : q.2.2.1 ≠ q.2.2.2) :
    b.tangent_minor_cross_identity q = FramePoleData.cross_ratio b.value_1 q := by
  have hi := h.inverse _ _ hq
  have eva_108 : b.value_1 q.2.2.1 - b.value_1 q.2.2.2 ≠ 0 := left_ne_zero_of_mul_eq_one hi
  rw [tangent_minor_cross_identity, FramePoleData.cross_ratio, eq_div_iff eva_108, mul_assoc, mul_comm (b.branch _), value_1, value_1, hi, mul_one]

theorem indexed_polynomial_cross_ratio (h : PolynomialDegreeParameters.PolynomialIdentityWitness b.branch b.core) (v : polynomial_index_space (Fin s.β.r)) :
    polynomial_of_indexed_coefficients b.tangent_minor_cross_identity v = polynomial_of_indexed_coefficients (FramePoleData.cross_ratio b.value_1) v := by
  obtain ⟨⟨T, i, j⟩, hij, h_mem_2404, h_loc_10535⟩ := v
  simp only [polynomial_of_indexed_coefficients, FramePoleData.witt_auxiliary_polynomial_1, FramePoleData.indexed_coefficient_poly]
  refine Finset.prod_congr rfl fun l _ => ?_
  split_ifs with hl
  · rw [supremum_eq_max_value h (Ne.symm hij)]
  · rw [supremum_eq_max_value h (q := (j, i, l, i)) fun e => hl (by rw [show l = i from e]; exact h_mem_2404)]

theorem branch_value_ratio (h : PolynomialDegreeParameters.PolynomialIdentityWitness b.branch b.core) (v : polynomial_index_space (Fin s.β.r)) (x : K) :
    aeval x (b.one_or_variable_of_coordinate (.inr v)) = (aeval x (PolynomialDegreeParameters.finite_family_polynomial b.branch) - algebraMap k K (b.value_1 v.1.2.1)) /
      algebraMap k K (b.value_1 v.1.2.2 - b.value_1 v.1.2.1) := by
  have hi := h.inverse _ _ (Ne.symm v.2.1)
  have eva_108 : b.value_1 v.1.2.2 - b.value_1 v.1.2.1 ≠ 0 := left_ne_zero_of_mul_eq_one hi
  rw [eq_div_iff ((_root_.map_ne_zero _).2 eva_108), one_or_variable_of_coordinate, map_mul, aeval_C, map_sub, aeval_C]
  simp only [polynomial_index_coefficient, exists_balanced_affine_rescaling, restrict_to_line, Sum.elim_inr]
  rw [mul_comm, ← mul_assoc, ← map_mul, value_1, value_1, hi, map_one, one_mul]

theorem tangent_relation_identity (v : polynomial_index_space (Fin s.β.r)) (x y : K) :
    aevalAeval x y (b.auxiliary_bivariate_family (.inr v)) = aeval (aeval x (b.one_or_variable_of_coordinate (.inr v))) (polynomial_of_indexed_coefficients b.tangent_minor_cross_identity v) := by
  rw [auxiliary_bivariate_family, aevalAeval_C, aeval_comp]

private theorem IsNormalizedClassScaling.common_denominator_nonzero (hb : b.IsNormalizedClassScaling) : b.denom η ≠ 0 := by
  intro h0
  have h1 := hb.nonzero η
  rw [polynomial_degree_relation, h0, mul_zero, coeff_zero] at h1
  exact zero_ne_one h1

variable (hb : b.IsNormalizedClassScaling) (hxy : PlaneFunctionFieldPresentation x y (b.exists_local_hypersurface_presentation (s.standard_chart η)))
  (hG : aevalAeval x y (derivative (b.exists_local_hypersurface_presentation (s.standard_chart η))) ≠ 0)
include hb hxy

theorem IsNormalizedClassScaling.transcendental_plane_coordinate : Transcendental k (aeval x (b.one_or_variable_of_coordinate η)) :=
  (polynomial_index_degree_conditions hb.branch (fun _ => 0) η).transcendental_plane_coordinate (s.polynomial_index_degree_pos η) hxy

theorem IsNormalizedClassScaling.denominator_eval_ne_zero_1 : aeval (aeval x (b.one_or_variable_of_coordinate η)) (b.denom η) ≠ 0 := fun h0 =>
  hb.common_denominator_nonzero (transcendental_iff.1 (hb.transcendental_plane_coordinate hxy) _ h0)

theorem IsNormalizedClassScaling.statement_proved_2 {t : AdjoinedPolynomialFamily (dimension_indexed_polynomial_indices s.σ.g) s.scaled_genus_degree_succ k}
    (ht : t.MonicRelationCertificate (b.valuation_comparison_of_linear_forms sc η) s.σ.eight_times_genus_sub_one (s.polynomial_index_degree η)) :
    t.PolynomialTraceRealization (aeval x (b.one_or_variable_of_coordinate η)) ((b.valuation_comparison_of_linear_forms sc η).value_1 x y) :=
  ((AdjoinedPolynomialFamily.polynomial_trace_realization (polynomial_index_degree_conditions hb.branch sc η) (by have := ValuativeRankOneBounds.eight_le_genus_bound s.σ; omega)
    (s.polynomial_index_degree_pos η) hxy (hb.common_denominator_nonzero)).1 ht).2

private theorem IsNormalizedClassScaling.auxiliary_bivariate_evaluation_identity :
    aevalAeval x y (b.polynomial_list_entry η) * (aevalAeval x y (derivative (b.exists_local_hypersurface_presentation (s.standard_chart η))) ^ s.σ.eight_times_genus_sub_one *
      aeval x (derivative (b.restrict_to_line η))) = algebraMap k K (b.exists_nonneg_error_bound η) * aevalAeval x y (b.auxiliary_bivariate_family η) *
        aeval (aeval x (b.one_or_variable_of_coordinate η)) (b.denom η) := by
  have h := map_dvd (aevalAeval x y) (hb.polynomial_list_entry η)
  rw [hxy.aeval_eq_zero, zero_dvd_iff, map_sub, sub_eq_zero] at h
  simpa only [map_mul, map_pow, aevalAeval_C, aeval_C, aeval_comp] using h

include hG

theorem IsNormalizedClassScaling.auxiliary_bivariate_eval_ne_zero : aevalAeval x y (b.auxiliary_bivariate_family η) ≠ 0 := by
  rcases η with c | v
  · show aevalAeval x y (derivative (b.exists_local_hypersurface_presentation c) ^ s.σ.eight_times_genus_sub_one) ≠ 0
    rw [map_pow]
    exact pow_ne_zero _ hG
  · rw [tangent_relation_identity]
    refine fun h0 => ?_
    have hp := transcendental_iff.1 (hb.transcendental_plane_coordinate hxy) _ h0
    simp only [polynomial_of_indexed_coefficients, FramePoleData.witt_auxiliary_polynomial_1, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and] at hp
    obtain ⟨l, hl⟩ := hp
    unfold FramePoleData.indexed_coefficient_poly at hl
    split_ifs at hl
    · exact X_sub_C_ne_zero _ hl
    · have := congrArg (coeff · 0) hl
      simp at this

theorem IsNormalizedClassScaling.deriv_indexed_polynomial_ne_zero {D : Derivation k K K} (hD : D x ≠ 0) :
    D (aeval x (b.one_or_variable_of_coordinate η)) ≠ 0 := by
  have hunit : b.exists_nonneg_error_bound η * b.polynomial_index_coefficient η = 1 := (polynomial_index_degree_conditions hb.branch (fun _ => 0) η).unit
  have hρ : b.exists_nonneg_error_bound η ≠ 0 := left_ne_zero_of_mul_eq_one hunit
  have h_integrable_55 : b.polynomial_index_coefficient η ≠ 0 := right_ne_zero_of_mul_eq_one hunit
  have hr : aevalAeval x y (b.polynomial_list_entry η) * (aevalAeval x y (derivative (b.exists_local_hypersurface_presentation (s.standard_chart η))) ^
      s.σ.eight_times_genus_sub_one * aeval x (derivative (b.restrict_to_line η))) ≠ 0 := by
    rw [hb.auxiliary_bivariate_evaluation_identity hxy]
    exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).2 hρ) (hb.auxiliary_bivariate_eval_ne_zero hxy hG))
      (hb.denominator_eval_ne_zero_1 hxy)
  rw [derivation_line_restriction]
  exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).2 h_integrable_55) (right_ne_zero_of_mul (right_ne_zero_of_mul hr))) hD

theorem IsNormalizedClassScaling.derivation_basis_transform (D : Derivation k K K) (i : chart_finite_index s.σ.g) {h : K}
    (hh : aevalAeval x y (b.auxiliary_variable_polynomial_transform (s.standard_chart η) (s.basis i)) * D x ^ i.1.1 =
      h * aevalAeval x y (derivative (b.exists_local_hypersurface_presentation (s.standard_chart η))) ^ (i.1.1 * s.σ.eight_times_genus_sub_one)) :
    (b.valuation_comparison_of_linear_forms sc η).value_1 x y (.inl i) * D (aeval x (b.one_or_variable_of_coordinate η)) ^ i.1.1 =
      algebraMap k K (sc (.inl i)) * h * aevalAeval x y (b.auxiliary_bivariate_family η) ^ i.1.1 := by
  have hunit : b.exists_nonneg_error_bound η * b.polynomial_index_coefficient η = 1 := (polynomial_index_degree_conditions hb.branch (fun _ => 0) η).unit
  have h_le_2598 := hb.denominator_eval_ne_zero_1 hxy (η := η)
  have he := hb.auxiliary_bivariate_evaluation_identity hxy
  set DomainScaleBound := aeval (aeval x (b.one_or_variable_of_coordinate η)) (b.denom η)
  set PolynomialMatrixConditions := aevalAeval x y (derivative (b.exists_local_hypersurface_presentation (s.standard_chart η)))
  set cof := aevalAeval x y (b.polynomial_list_entry η)
  set P := aeval x (derivative (b.restrict_to_line η))
  set μ := aevalAeval x y (b.auxiliary_bivariate_family η)
  have key : PolynomialMatrixConditions ^ s.σ.eight_times_genus_sub_one * (cof * algebraMap k K (b.polynomial_index_coefficient η) * P / DomainScaleBound) = μ := by
    rw [← mul_div_assoc, div_eq_iff h_le_2598]
    calc PolynomialMatrixConditions ^ s.σ.eight_times_genus_sub_one * (cof * algebraMap k K (b.polynomial_index_coefficient η) * P)
        = algebraMap k K (b.polynomial_index_coefficient η) * (cof * (PolynomialMatrixConditions ^ s.σ.eight_times_genus_sub_one * P)) := by ring
      _ = algebraMap k K (b.exists_nonneg_error_bound η * b.polynomial_index_coefficient η) * μ * DomainScaleBound := by rw [he, map_mul]; ring
      _ = μ * DomainScaleBound := by rw [hunit, map_one, one_mul]
  have wed_100 : (b.valuation_comparison_of_linear_forms sc η).value_1 x y (.inl i) =
      algebraMap k K (sc (.inl i)) * aevalAeval x y (b.auxiliary_variable_polynomial_transform (s.standard_chart η) (s.basis i)) * cof ^ i.1.1 /
        DomainScaleBound ^ i.1.1 := by
    rw [FiberLineRelation.value_1, exists_diagonal_derivative_element]
    simp [valuation_comparison_of_linear_forms, WeightedBasisData.polynomial_index_weight_1, DomainScaleBound, cof, mul_assoc]
  rw [wed_100, derivation_line_restriction, ← key]
  calc algebraMap k K (sc (.inl i)) * aevalAeval x y (b.auxiliary_variable_polynomial_transform (s.standard_chart η) (s.basis i)) * cof ^ i.1.1 /
        DomainScaleBound ^ i.1.1 * (algebraMap k K (b.polynomial_index_coefficient η) * P * D x) ^ i.1.1
      = algebraMap k K (sc (.inl i)) * (aevalAeval x y (b.auxiliary_variable_polynomial_transform (s.standard_chart η) (s.basis i)) * D x ^ i.1.1) *
          (cof * algebraMap k K (b.polynomial_index_coefficient η) * P / DomainScaleBound) ^ i.1.1 := by ring
    _ = _ := by rw [hh, mul_comm (i.1.1 : ℕ), pow_mul]; ring

end BranchCoordinateData

end w_arith.scalar_extension_condition_1
