import P.FieldRangeLeOfRatiosGenerate_M86899
import P.ExistsRightInverseMinorBound_M81824

set_option autoImplicit false
namespace UniformPoints_1.PrimeIdealExtensions
open Filter SmoothHypersurfaces_1.EffectiveForm_1

theorem exists_nonzero_specialization_factor : UniformPoints_1.valuative_field_condition_2 := by
  intro E K _ _ Ω _ _ h eta_100 b m p c τ u f ⟨p0, p1, p2, projection_eq_of_bracket_eq_zero, fr, pair_eq_code_of_equality, t0, v, r, commuting_span_involution_bound⟩
  classical
  obtain ⟨ψ, a⟩ := exists_eventually_ring_hom h
  obtain ⟨S, ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound, definable_determinant_product_equations⟩, z, o, h_loc_15742, definable_exists_det_product⟩ := (((a.exists_embedding_transcendental_image fr).and ((a.eval_ne_zero_iff_eventually pair_eq_code_of_equality).and ((eventually_all.2 fun i => a.eval_ne_zero_iff_eventually (t0 i)).and
    ((eventually_all.2 fun j => (a.eval_ne_zero_iff_eventually (r j).1).and (a.exists_section_derivative_matrix (u j) (v j))).and ((eventually_all.2 fun j => eventually_all.2 fun i => a.coordinate_derivative_of_simple_root ((r j).2 i)).and
      (a.local_orbit_comparison commuting_span_involution_bound)))))).and (a.exists_bounded_local_ideal_expansion.and (a.tendsto_of_flat_valuation_transfer.and ((eventually_all.2 fun j => (a.hol_100 (exists_section_derivative_matrix (u j) (v j) ^ m) f).and (a.pow (exists_section_derivative_matrix (u j) (v j)) m)).and
        (eventually_all.2 fun j => eventually_all.2 fun k => a.exi_138 (exists_section_derivative_matrix (u j) (v j) ^ m / f) τ (u j) 1 k))))).exists
  refine eta_100 b m p c (fun i => ψ S (τ i)) (fun j i => ψ S (u j i)) (ψ S f) ⟨p0, p1, p2, projection_eq_of_bracket_eq_zero, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, fun j i i' => ψ S (v j i i'),
    fun j => ⟨(definable_exists_finite_coefficient_data j).2 ▸ (definable_exists_finite_coefficient_data j).1, normal_level_polynomial_bound j⟩, ?_⟩
  simp only [definable_exists_det_product, z, o, fun j => (h_loc_15742 j).1, fun j => (h_loc_15742 j).2, fun j => (definable_exists_finite_coefficient_data j).2] at definable_determinant_product_equations
  exact definable_determinant_product_equations

end UniformPoints_1.PrimeIdealExtensions
