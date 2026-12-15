import P.WeightedIrreducibilityBounds_M55354
import P.ExistsIntermediateFieldWithIndepGenera_M67057

set_option autoImplicit false
namespace UniformPoints_1.UniformPointSpecialization
open MvPolynomial Set
theorem uniform_points_of_homogenization (integral_condition_of_valuation_subalgebra : UniformPoints_1.integral_extension_condition_6) (analytic_reduction_of_algebraic_bounds : UniformPoints_1.finite_comparison_of_smooth_adjoin) (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) : UniformPoints_1.symplectic_transport_of_irreducible := by
  intro n P ir
  obtain ⟨K, _, _, z, h, t⟩ := gen ir.prime
  obtain ⟨s, hs⟩ := is_transcendence_basis_sum_elim ir.prime h t
  have fg : (⊤ : IntermediateField ℂ K).FG := t ▸ IntermediateField.fg_adjoin_of_finite (finite_range z)
  obtain ⟨M, x, joint_or_coordinate_function, t', hx⟩ := integral_condition_of_valuation_subalgebra ℂ K n s hs fg
  obtain ⟨D, exists_valuation_comparison_family, -⟩ := (exists_homogeneous_of_bounded_polynomial ℂ K fg (Fin n) s hs).1
  have tg := fun c => analytic_reduction_of_algebraic_bounds ℂ K fg (Fin n) s D exists_valuation_comparison_family (Fin (M + 1)) _ (exists_intermediate_field_with_indep_generators joint_or_coordinate_function t' (hx c).1) (hx c).2
  obtain ⟨A, g, f, h1, h2⟩ := exists_quartic_duplication_matrix ir.prime h t joint_or_coordinate_function t' fun c => (hx c).1
  obtain ⟨exi_122, hb⟩ := generic_point_degree_comparison fun c => ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing ℂ fun i => x i / x c
  obtain ⟨evr_100, d1⟩ := Finite.exists_le fun i => (A i).totalDegree
  obtain ⟨blm_100, d2⟩ := Finite.exists_le fun o : Option (Fin (n + 1)) => (o.elim g f).totalDegree
  obtain ⟨F, pri_104, hF⟩ := hb (M + exi_122 + evr_100 + blm_100) (by omega)
  refine ⟨M + exi_122 + evr_100 + blm_100, M, by omega, A, fun o => o.elim g f, F, fun i => (d1 i).trans (by omega), fun o => (d2 o).trans (by omega), pri_104, h1,
    fun w q k => (h2 w 0 q k.1 k.2.1 k.2.2).1 rfl, fun w c q k l => (h2 w c q k.1 k.2.1 k.2.2).2 _ ((hF c).le (Ideal.subset_span ⟨l, rfl⟩)), fun c q k => ?_⟩
  obtain ⟨J, blo_104⟩ := tg c q fun G hG => (eval_and_directional_vanish_of_mem_span k G ((hF c).ge hG)).1
  exact ⟨J, fun w hw => blo_104 w fun G hG => (eval_and_directional_vanish_of_mem_span k G ((hF c).ge hG)).2 w hw⟩
end UniformPoints_1.UniformPointSpecialization
