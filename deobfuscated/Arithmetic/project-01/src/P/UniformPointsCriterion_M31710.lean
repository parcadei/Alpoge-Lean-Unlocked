import P.FieldRangeLeOfRatiosGenerate_M86899
import P.ExistsAlgClosedValuationExtension_M60451

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.FieldOfDefinition
open MvPolynomial IntermediateField Set
open ValuedFieldExtensions_3.DifferentialGeneratingSystem.J (eval_complexity_bound eval_le_of_perm_products)

theorem uniform_points_criterion (uniform_points_polynomial_condition_1 : UniformPoints_1.subfield_generation_condition) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) : UniformPoints_1.field_polynomial_hypothesis := by
  intro k K _ _ _ _ fg σ _ _ u D exists_valuation_comparison_family m f pole g_of_lefschetz_and_symmetric_operators
  obtain ⟨η, q, χ, A, B, i, D', top, h_loc_15331, minimal_relation_of_independent_eval, z, q0, bracket_quadratic_form_le, representation_mem_of_pair, real_coordinate, e⟩ := pole
  have id := ((uniform_points_polynomial_condition_1 k K σ).2 η h_loc_15331.tb.1).1 χ z minimal_relation_of_independent_eval
  obtain ⟨O, exists_monic_division_degree_bound, m1, integral_matrix_hypotheses_of_growth, dot_product_singleton_words, st⟩ := exists_alg_closed_valuation_extension top (o := none) (i := some i) (Option.some_ne_none i).symm (h_loc_15331.tb.1.ne_zero i) z
    (fun a p => Ideal.mem_span_singleton.1 (id.le p)) q0 bracket_quadratic_form_le real_coordinate
  obtain ⟨w, hw, l⟩ := g_of_lefschetz_and_symmetric_operators O ⟨exists_monic_division_degree_bound, fun c => by simpa using m1 (C c)⟩
  have ch := ((exists_homogeneous_of_bounded_polynomial k K fg σ u exists_valuation_comparison_family.tb).2 _ D' h_loc_15331).2 D exists_valuation_comparison_family w
  have derivation_coordinate_eq_sum : O.valuation (eval_complexity_bound D' w) ≤ 1 := eval_le_of_perm_products w fun τ => Finset.prod_le_one' fun b _ => (O.valuation_le_one_iff _).2 (st _ (fun j p => by
    obtain ⟨j, rfl⟩ := Option.ne_none_iff_exists'.1 p
    rw [show D' (τ b) (η (some j)) = _ from h_loc_15331.dual (τ b) j]
    split_ifs
    · exact one_mem _
    · exact zero_mem _) _ (hw b))
  have ad_cube_apply_eq_ad_apply : f * eval_complexity_bound D' u ^ m ∈ O := by
    rw [← O.valuation_le_one_iff, map_mul, map_pow]
    rw [one_mul] at l
    refine (mul_le_mul' l le_rfl).trans ?_
    rw [← mul_pow, ← map_mul, mul_comm, ← ch]
    exact pow_le_one' derivation_coordinate_eq_sum m
  obtain ⟨exi_122, mul_pair_indexed_matrix_apply⟩ := dot_product_singleton_words B representation_mem_of_pair
  refine integral_matrix_hypotheses_of_growth ?_
  rw [show (η (some i))⁻¹ = aeval η A * (f * eval_complexity_bound D' u ^ m) * (aeval η B)⁻¹ from inv_eq_of_mul_eq_one_right (by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← e, mul_inv_cancel₀ exi_122])]
  exact mul_mem (mul_mem (m1 A) ad_cube_apply_eq_ad_apply) mul_pair_indexed_matrix_apply
end UniformPoints_1.FieldOfDefinition
