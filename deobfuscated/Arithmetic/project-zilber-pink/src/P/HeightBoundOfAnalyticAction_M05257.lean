import P.ExistsIntegralRegularRepresentation_M83219
import P.ComparisonMapLie_M38028
import P.TrdegOfIndependentCoordinatePolynomial_M64878

set_option autoImplicit false
namespace ArithmeticMatrix.Sc
open finite_scale_index ArithmeticMatrix.ZeroFreePolydisc ArithmeticMatrix.exponential_coordinate_list Set
theorem height_bound_of_analytic_action (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (analytic_action_of_algebraic_data : AnalyticActionHypotheses) (d : form_zero_locus_characterization) (t : hypersurface_action_compatibility) (lc : analytic_polynomial_condition_11) (period_lattice_transform : arithmetic_height_compatibility) (al : arithmetic_polynomial_degree_condition_2) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (gp : even_theta_relations_condition_5)
    (exi_145 : intermediate_field_polynomial_condition_5) (fx : intermediate_field_valuation_condition_20) (im : polynomial_relation_condition_15) (zero_free_polydisc_iff_ring_bifiltration : analytic_matrix_condition_4) (em : tagged_matrix_analytic_condition) : matrix_hypothesis_1 := by
  rintro n D μ₀ h₀ Γ _ ar ⟨U, μ, m, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, rfl⟩
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := em n D μ₀ h₀
  obtain ⟨l, galois_valuation_estimate, -, weighted_idempotent_presentation⟩ := BoundedLatticePairs.matrix_submodule_criterion_5 a n D μ₀ h₀ g r B 𝔲 e U μ m u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero
  refine translation_bound_of_arithmetic a y analytic_action_of_algebraic_data d t lc period_lattice_transform al weighted_projectors_mul_inverse gp exi_145 fx im zero_free_polydisc_iff_ring_bifiltration h₀ e galois_valuation_estimate (fun _ u => u.1) weighted_idempotent_presentation ⟨μ, m, by simp⟩
    (fun s u p v => ⟨((weighted_projectors_mul_inverse n D μ₀ h₀).2.1 p v.1).1 s (mem_invariant_space_of_span u), ?_⟩) ar
  rw [vanishing_of_many_curve_points_2.trdeg_of_independent_coordinate_polynomials v.1 u, add_sub_right_comm]
  exact add_mem v.2 (Submodule.span_mono (image_mono mem_subfield_of_algebraic_sequence) u)
end ArithmeticMatrix.Sc
