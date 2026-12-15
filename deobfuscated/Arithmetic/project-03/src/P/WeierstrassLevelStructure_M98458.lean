module
public import P.SpecializationGeneratorIdentities_M70769
public import P.ValuationExponentPow_M25117
public import P.FiniteConditionOfCore_M20197

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

structure WeierstrassLevelStructure {σ : ValuativeRankOneBounds} {k : Type} [Field k] [IsAlgClosed k] (x : σ.ChartCoefficientIndex → k) : Type 1 where
  K : Type
  [field : Field K]
  [algebra : Algebra k K]
  [fn : Mie_100 k K]
  ξ : K
  υ : K
  finite_condition_of_core : ValuativeRankOneBounds.PolynomialValueReconstruction x ξ υ

attribute [instance] WeierstrassLevelStructure.field WeierstrassLevelStructure.algebra WeierstrassLevelStructure.fn

variable {k : Type} [Field k] [IsAlgClosed k]

instance {σ : ValuativeRankOneBounds} {x : σ.ChartCoefficientIndex → k} (C : WeierstrassLevelStructure x) (p : ℕ) [CharP k p] : CharP C.K p :=
  charP_of_injective_algebraMap (algebraMap k C.K).injective p

theorem ValuativeRankOneBounds.Core.nonempty_weierstrass_level_structure {σ : ValuativeRankOneBounds} {x : σ.ChartCoefficientIndex → k} (h : ValuativeRankOneBounds.Core x)
    (hk : polynomial_ring_condition k σ.eight_times_genus_sub_one) : Nonempty (WeierstrassLevelStructure x) := by
  obtain ⟨K, _, _, _, ξ, υ, hc⟩ := h.exists_eventual_residue_bound hk
  exact ⟨{ K := K, ξ := ξ, υ := υ, finite_condition_of_core := h.finite_condition_of_core hk hc }⟩

theorem polynomial_condition_of_lt_char (k : Type) [Field k] {p c : ℕ} [CharP k p] (h : c < p) : polynomial_ring_condition k c := by
  intro i hi hic h0
  rw [CharP.cast_eq_zero_iff k p] at h0
  have := Nat.le_of_dvd hi h0
  omega

namespace BranchCoordinateData

variable {s : WeightedBasisData} (b : BranchCoordinateData s k) (C : WeierstrassLevelStructure b.core)

def polynomial_coordinate (i : chart_finite_index s.σ.g) : C.K :=
  s.σ.section_value C.ξ C.υ (ValuativeRankOneBounds.exists_local_hypersurface_presentation b.core) (ValuativeRankOneBounds.section_polynomial b.core) (s.basis i)

abbrev point_x_coord (c : s.σ.Γ) : C.K := s.σ.x_coord C.ξ C.υ (ValuativeRankOneBounds.exists_local_hypersurface_presentation b.core) (ValuativeRankOneBounds.section_polynomial b.core) c

abbrev point_y (c : s.σ.Γ) : C.K := s.σ.affine_y C.ξ C.υ (ValuativeRankOneBounds.exists_local_hypersurface_presentation b.core) (ValuativeRankOneBounds.section_polynomial b.core) c

def normalized_coordinate_value (η : s.polynomial_family_index_1) : C.K := aeval (b.point_x_coord C (s.standard_chart η)) (b.one_or_variable_of_coordinate η)

def frame_pole_value (η : s.polynomial_family_index_1) : C.K :=
  aevalAeval (b.point_x_coord C (s.standard_chart η)) (b.point_y C (s.standard_chart η)) (b.auxiliary_bivariate_family η)

def transformed_coordinate_bound (sc : dimension_indexed_polynomial_indices s.σ.g → k) (η : s.polynomial_family_index_1) : dimension_indexed_polynomial_indices s.σ.g → C.K :=
  (b.valuation_comparison_of_linear_forms sc η).value_1 (b.point_x_coord C (s.standard_chart η)) (b.point_y C (s.standard_chart η))

abbrev coordinate_element : C.K := aeval C.ξ (PolynomialDegreeParameters.finite_family_polynomial b.branch)

theorem valuation_condition_of_reconstruction : valuation_tuple_condition k C.ξ :=
  C.finite_condition_of_core.toPolynomialReconstructionConditions.polynomial_data_of_core.presentation_derivative_ne_zero.2.1

theorem curve_polynomial_of_transcendental : 2 ≤ prime_matrix_condition_of_siegel_geometry k C.K :=
  C.finite_condition_of_core.integral_basis_comparison ▸ s.σ.two_le

theorem function_field_presentation_of_point (c : s.σ.Γ) : PlaneFunctionFieldPresentation (b.point_x_coord C c) (b.point_y C c) (b.exists_local_hypersurface_presentation c) :=
  (C.finite_condition_of_core.exists_chart_for_parameter_fiber c).energy_gap_le_perturbed_norm_sq

theorem hypersurface_derivative_ne_zero (c : s.σ.Γ) : aevalAeval (b.point_x_coord C c) (b.point_y C c) (derivative (b.exists_local_hypersurface_presentation c)) ≠ 0 :=
  (b.function_field_presentation_of_point C c).derivative_ne_zero_iff.2 (C.finite_condition_of_core.exists_chart_for_parameter_fiber c).valuation_growth_of_transcendental

theorem coefficient_mem_power_span (i : chart_finite_index s.σ.g) : b.polynomial_coordinate C i ∈ power_span_1 k C.ξ i.1.1 := by
  have hm := C.finite_condition_of_core.mem (s.basis i)
  rw [s.weight_basis i] at hm
  exact hm

theorem coordinate_pow_eq_mul_derivative (c : s.σ.Γ) (i : chart_finite_index s.σ.g) :
    aevalAeval (b.point_x_coord C c) (b.point_y C c) (b.auxiliary_variable_polynomial_transform c (s.basis i)) * rat_func_derivation k C.ξ (b.point_x_coord C c) ^ i.1.1 =
      b.polynomial_coordinate C i *
        aevalAeval (b.point_x_coord C c) (b.point_y C c) (derivative (b.exists_local_hypersurface_presentation c)) ^ (i.1.1 * s.σ.eight_times_genus_sub_one) := by
  have wed_100 := C.finite_condition_of_core.value c (s.basis i)
  rw [s.weight_basis i] at wed_100
  have h0 := b.hypersurface_derivative_ne_zero C c
  simp only [polynomial_coordinate, wed_100, ValuativeRankOneBounds.weighted_bivariate_value, bivariate_eval_term]
  field_simp

theorem transformed_coordinate_eq_scaled_pole (sc : dimension_indexed_polynomial_indices s.σ.g → k) (η : s.polynomial_family_index_1) :
    b.transformed_coordinate_bound C sc η (.inr true) = algebraMap k C.K (sc (.inr true)) * b.frame_pole_value C η :=
  eval_true_coordinate

variable {b} (hb : b.IsNormalizedClassScaling)
include hb

private theorem power_span_basis (w : ValuationUnitChart s.σ.g) :
    (LinearIndependent k fun a => b.polynomial_coordinate C ⟨w, a⟩) ∧
      Submodule.span k (Set.range fun a => b.polynomial_coordinate C ⟨w, a⟩) = power_span_1 k C.ξ w.1 :=
  C.finite_condition_of_core.exists_integer_basis_of_coeff_bound (hb.independent w) (by have := (Finset.mem_Icc.1 w.2).1; omega)
    (fun a => s.weight_basis ⟨w, a⟩) (Fintype.card_fin _)

theorem IsNormalizedClassScaling.power_span_le_span (w : ValuationUnitChart s.σ.g) :
    power_span_1 k C.ξ w.1 ≤ Submodule.span k (Set.range fun a => b.polynomial_coordinate C ⟨w, a⟩) :=
  (power_span_basis C hb w).2.ge

theorem IsNormalizedClassScaling.branch_polynomial_ne_zero (i : chart_finite_index s.σ.g) : b.polynomial_coordinate C i ≠ 0 := by
  obtain ⟨w, a⟩ := i
  exact (power_span_basis C hb w).1.ne_zero a

theorem IsNormalizedClassScaling.normalized_coordinate_valuation_condition (η : s.polynomial_family_index_1) : valuation_tuple_condition k (b.normalized_coordinate_value C η) := by
  have hX := (C.finite_condition_of_core.exists_chart_for_parameter_fiber (s.standard_chart η)).valuation_growth_of_transcendental
  refine (parameter_iff_derivation_ne_zero hX).2 ?_
  exact hb.deriv_indexed_polynomial_ne_zero (b.function_field_presentation_of_point C _) (b.hypersurface_derivative_ne_zero C _)
    (by rw [rat_func_derivation_self_1 hX]; exact one_ne_zero)

theorem IsNormalizedClassScaling.frame_pole_value_ne_zero (η : s.polynomial_family_index_1) : b.frame_pole_value C η ≠ 0 :=
  hb.auxiliary_bivariate_eval_ne_zero (b.function_field_presentation_of_point C _) (b.hypersurface_derivative_ne_zero C _)

theorem IsNormalizedClassScaling.transformed_coordinate_inl_mul_den (sc : dimension_indexed_polynomial_indices s.σ.g → k) (η : s.polynomial_family_index_1) (i : chart_finite_index s.σ.g) :
    b.transformed_coordinate_bound C sc η (.inl i) * rat_func_derivation k C.ξ (b.normalized_coordinate_value C η) ^ i.1.1 =
      algebraMap k C.K (sc (.inl i)) * b.polynomial_coordinate C i * b.frame_pole_value C η ^ i.1.1 :=
  hb.derivation_basis_transform (b.function_field_presentation_of_point C _) (b.hypersurface_derivative_ne_zero C _) (rat_func_derivation k C.ξ) i
    (b.coordinate_pow_eq_mul_derivative C _ i)

theorem IsNormalizedClassScaling.local_trace_normalized_coordinates {sc : dimension_indexed_polynomial_indices s.σ.g → k} {η : s.polynomial_family_index_1}
    {t : AdjoinedPolynomialFamily (dimension_indexed_polynomial_indices s.σ.g) s.scaled_genus_degree_succ k} (ht : t.MonicRelationCertificate (b.valuation_comparison_of_linear_forms sc η) s.σ.eight_times_genus_sub_one (s.polynomial_index_degree η)) :
    t.PolynomialTraceRealization (b.normalized_coordinate_value C η) (b.transformed_coordinate_bound C sc η) :=
  hb.statement_proved_2 (b.function_field_presentation_of_point C _) ht

theorem IsNormalizedClassScaling.polynomial_coefficient_relation : s.β.DistinctSpecializationData C.ξ
    (s.σ.section_value C.ξ C.υ (ValuativeRankOneBounds.exists_local_hypersurface_presentation b.core) (ValuativeRankOneBounds.section_polynomial b.core)) (PolynomialDegreeParameters.finite_family_polynomial b.branch)
    b.value_1 :=
  hb.branch.polynomial_coefficient_relation C.finite_condition_of_core

theorem IsNormalizedClassScaling.normalized_coordinate_eq_ratio (v : polynomial_index_space (Fin s.β.r)) : b.normalized_coordinate_value C (.inr v) =
    (b.coordinate_element C - algebraMap k C.K (b.value_1 v.1.2.1)) / algebraMap k C.K (b.value_1 v.1.2.2 - b.value_1 v.1.2.1) := by
  have hx : b.point_x_coord C (s.standard_chart (.inr v)) = C.ξ := C.finite_condition_of_core.inherited_polynomial_eq
  rw [normalized_coordinate_value, hx, branch_value_ratio hb.branch]

theorem IsNormalizedClassScaling.cross_ratio_polynomial_evaluation (v : polynomial_index_space (Fin s.β.r)) :
    b.frame_pole_value C (.inr v) = aeval (b.normalized_coordinate_value C (.inr v)) (polynomial_of_indexed_coefficients (FramePoleData.cross_ratio b.value_1) v) := by
  rw [frame_pole_value, tangent_relation_identity, indexed_polynomial_cross_ratio hb.branch, normalized_coordinate_value]

end BranchCoordinateData

end w_arith.scalar_extension_condition_1
