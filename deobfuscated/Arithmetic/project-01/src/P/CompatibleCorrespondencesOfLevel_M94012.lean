import P.ExistsQuarticDuplicationMatrix_M82657
import P.MeasureEstimateOfContinuousGraph_M74162

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P
open finite_place_sum.ControlledFiberMap PolynomialMatrix_4

theorem compatible_correspondences_of_level (int_matrix_to_rat : multivariate_polynomial_condition_3) : geometric_field_property := by
  rintro K _ A - e g Φ R ⟨F, hj, hρ, -⟩ definable_vector_combination l
  obtain rfl := F.dim_eq
  obtain ⟨ε, hε⟩ := finite_place_sum.K.exists_algebraic_lift_ex e
  obtain ⟨_, _, X, π, b⟩ := torsion_uniformization (g := Eff_100.dim (measure_estimate_of_continuous_graph A)) (commuting_span_involution_bound (measure_estimate_of_continuous_graph A)) hε rfl
  obtain ⟨W, φ, n, -, -, z, affine_lie_morphism_of_torsion_fixed, -⟩ := exists_period_isogeny_data_1 (n := Fin (8 * Eff_100.dim (measure_estimate_of_continuous_graph A))) b (Fintype.equivOfCardEq (by simp))
  obtain ⟨k, f, d, m, fx⟩ := FiniteMatrixFamily_1.field (A := commuting_span_involution_bound (measure_estimate_of_continuous_graph A)) (g := Eff_100.dim (measure_estimate_of_continuous_graph A)) hε rfl
  refine ⟨k, f, d.trans (Nat.mul_le_mul_right _ (valuation_comparison_of_relations definable_vector_combination (Le.mul (Le.norm_group_error_le (Le.pow Le.exists_exponential_counting_parameters (Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero l))))
    Le.exists_exponential_counting_parameters))), m, fun k' le r hr => ?_⟩
  have x := F.exp_parameter_spec
  refine FiniteMatrixFamily_1.exists_quartic_duplication_matrix (A := commuting_span_involution_bound (measure_estimate_of_continuous_graph A)) (e := e) (P := F.period) (v := F.exp) (t := F.torsion) int_matrix_to_rat z (Φ.L.exi_108 r)
    ⟨by have := F.flat_graded_frame.1; rw [← hj] at this; exact this, F.flat_graded_frame.2.1,
    fun z => (F.kernel z).1, F.map_torsion, fun U s u y => NumberFieldEmbeddings_1.abelian_exponential_compatibility (A := commuting_span_involution_bound (measure_estimate_of_continuous_graph A)) (v := F.exp) y
      ⟨x.1, x.2, x.3, x.4⟩,
    by simp⟩ (by simp; omega) (fun σ => ⟨(exists_independent_descent (r σ)).1, (exists_independent_descent (r σ)).2⟩) hr (fun σ => affine_lie_morphism_of_torsion_fixed _ (fx _ fun x m => e.injective
      ((hr σ x).trans (σ.2 ⟨_, le m⟩)))) fun σ N m m' q => ?_
  have := (F.exponent_comparison (exists_independent_descent (r σ)) N m m').1 q
  rw [← hρ] at this
  exact this

end TorsionPoints_1.P
