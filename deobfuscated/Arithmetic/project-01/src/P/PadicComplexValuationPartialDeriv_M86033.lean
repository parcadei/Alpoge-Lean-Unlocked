import P.ValuationGrowthOfAuxiliaryBounds_M81417
import P.ReductionAndAtlasHypotheses_M18148

namespace ProjectiveVarieties_1

theorem valuation_axioms_hold : SmoothHypersurfaces_1.ValuationExtensionAxioms ∧ translated_threshold_valuation_condition :=
  have z := SmoothHypersurfaces_1.explicit_bounds
  have y := SmoothHypersurfaces_1.atlas_reduction
  have f := SmoothHypersurfaces_1.radical_properties
  have ev := y.matrix_submodule_structure z.local_trivialization_of_constant_fibers z.analytic_measure_law z.continuous_polynomial_condition_33 z.polynomial_condition_8 f.smooth_hypersurface_condition_1
  have be := y.below z.base_condition_25 z.initial_condition_6 (y.exists_bounded_rational_representation z.auxiliary_condition_26)
  ⟨⟨y.hypersurface_valuation_condition_4 z.compactness, y.hypersurface_valuation_condition_2 z.intermediate_field_polynomial_law,
    y.number_field_valuation_condition_18 z.bombieri_lang_condition_holds_3 (y.reg z.evaluation f.smooth_hypersurface_condition_1) y.field_valuation_condition_10, y.chart_submodule_1 z.scheme_criterion_1 f.smooth_hypersurface_condition_1,
    y.finite_valuation_condition_15 z.dominating_transcendence_basis_holds z.auxiliary_condition_2 ev (y.log_continuity_1 z.analytic_matrix_condition_11) be y.bounded_forms⟩,
    atlas_reduction.finite_valuation_condition_15 z.dominating_transcendence_basis_holds z.auxiliary_condition_2 ev (atlas_reduction.log_continuity_1 z.analytic_matrix_condition_11) be y.bounded_forms⟩

theorem padic_complex_valuation_partial_deriv : ReductionAndAtlasHypotheses := reduction_atlas_of_radical_derivations SmoothHypersurfaces_1.radical_properties valuation_axioms_hold.1 (SmoothHypersurfaces_1.centralizes_rational_vector.continuity_of_analytic_condition SmoothHypersurfaces_1.centralizes_rational_vector.analytic_derivative_closure_properties) valuation_axioms_hold.2 radical_ideal_criterion radical_properties radical_derivation_hypotheses

end ProjectiveVarieties_1
