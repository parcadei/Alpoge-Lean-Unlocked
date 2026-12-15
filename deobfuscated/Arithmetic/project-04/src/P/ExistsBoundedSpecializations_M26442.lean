import P.ScaleDominates_M61470
import P.TrdegOfIndependentCoordinatePolynomial_M08700
set_option autoImplicit false

namespace UniformPoints_1.EffectiveEncoding.C
theorem exists_bounded_specializations (uniform_points_of_dehomogenization : UniformPoints_1.C.integer_relation_log_derivatives) (valuation_bound_of_finset_bound : UniformPoints_1.C.local_valuation_representation_spec) (uniform_point_valuation_bound : UniformPoints_1.C.derivation_order_representation_spec) (uniform_points_of_polynomial_bounds : UniformPoints_1.C.intermediate_field_valuation_condition_43) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (exists_monic_division_degree_bound : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) : UniformPoints_1.C.projective_box_power_comparison := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E exists_valuation_comparison_family sum_vanishes_iff_on_uniqueness_sets even_coordinate_form μ c m0 al
  obtain ⟨𝒱, I, polynomial_family_relation_of_det_bound, un, hU⟩ := valuation_bound_of_finset_bound k K M σ z D y E exists_valuation_comparison_family sum_vanishes_iff_on_uniqueness_sets even_coordinate_form μ
  have rr := (uniform_points_of_polynomial_bounds k K exists_valuation_comparison_family.fg σ z D exists_valuation_comparison_family).1 μ
  have := (polynomial_family_relation_of_det_bound I (.inl rfl)).1.1
  obtain ⟨m, l, p, q, r⟩ := exists_quartic_duplication_matrix (R := UniformPoints_1.C.valuation_filtration_piece D μ) exists_valuation_comparison_family even_coordinate_form exists_homogeneous_of_bounded_polynomial exists_monic_division_degree_bound (fun O h => (polynomial_family_relation_of_det_bound O (.inr h)).2)
    (fun a g => ⟨fun h => ((hU a _).1 (Submodule.subset_span ⟨a, le_rfl, g, h, rfl⟩)).1, fun h => (embedding_norm_bound_of_galois_bounds un _).elim fun n w => weighted_sum_on_count_fibre (lie_projection_bound_mono exists_valuation_comparison_family even_coordinate_form) ((hU n _).2 ⟨h, w⟩)⟩)
    (fun w h g a => (uniform_point_valuation_bound k K M σ z D y E exists_valuation_comparison_family sum_vanishes_iff_on_uniqueness_sets even_coordinate_form w h).1 g ((rr w).2.2.1 m0 g a)) (uniform_points_of_dehomogenization k M even_coordinate_form.fg _) al
  exact ⟨m, l, (rr m).2.2.2 p q r⟩
end UniformPoints_1.EffectiveEncoding.C
