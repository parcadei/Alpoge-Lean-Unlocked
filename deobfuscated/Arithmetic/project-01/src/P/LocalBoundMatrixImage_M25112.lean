import P.IntegralValuationPresentation_M93984
import P.EvalSumElimEqAlgebraMapMul_M46567
import P.ExistsValuationComparisonFamily_M79693

set_option autoImplicit false

theorem ProjectiveVarieties_1.B.finite_complex_tuple_condition.local_bound_matrix_image : ProjectiveVarieties_1.B.finite_complex_tuple_condition.AutomorphyMetricCompatibility := by
  intro k L A _ _ _ _ _ _ σ P β j z φ w h1 h2 z0 wei_121 h Q entry_condition
  obtain ⟨s, f, f1, f2⟩ := ProjectiveVarieties_1.AnalyticExtension_3.exists_homogeneous_substitution h1 h2 Q
  exact (mul_eq_zero.1 ((f2 ℂ _ w wei_121).trans (h f _ f1 ((f2 L _ z z0).symm.trans (mul_eq_zero_of_left entry_condition _))))).resolve_right (pow_ne_zero _ wei_121)

theorem ProjectiveVarieties_1.B.projective_valuation_of_theta : ProjectiveVarieties_1.B.ArithmeticAtlasHypotheses → ProjectiveVarieties_1.B.BoundedArithmeticTheta → ProjectiveVarieties_1.B.form_valuation_extension_condition := fun o => ProjectiveVarieties_1.B.finite_complex_tuple_condition.exists_quartic_duplication_matrix o.finite_field_of_ideal_conditions o.smooth_hypersurface_condition_1 o.frobenius_lift_approximation o.finite_ring_of_reduction o.cramer ProjectiveVarieties_1.B.finite_complex_tuple_condition.local_bound_matrix_image
