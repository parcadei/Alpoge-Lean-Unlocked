import Mathlib
import P.ExistsFixedTripotentOfIdempotent_M34023
import P.FiniteRelationWitnesses_M63547

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_2

open Filter Topology MvPolynomial AnalyticFieldExtensions_2.B
open AnalyticFieldExtensions_1.Z (analytic_on_complex_ball analytic_parameter_space)

noncomputable section

theorem polynomial_relation_of_even_theta : valuation_extension_assumption → even_theta_relations_compatibility → polynomial_relation_condition_18 := by
  intro hE hΦ
  unfold polynomial_relation_condition_18
  intro n k x J T1 I hP
  classical
  obtain ⟨z, has_fderiv_at_im_of_has_deriv_at, hj, hrel, hcst, h_loc_2849⟩ := exists_theta_coordinate_family hΦ k x J T1 I hP
  choose! o c0 c1 c2 curve_point_vanishing_of_fiber_hypotheses ho hmo using h_loc_2849
  have hdom : IsDomain analytic_on_complex_ball := AnalyticFieldExtensions_1.Z.AnalyticPolynomial_4.analytic_zero_bound
  have h_loc_15299 : AnalyticFieldExtensions_1.Z.intermediate_field_condition_88 := AnalyticFieldExtensions_1.Z.AnalyticPolynomial_4.analytic_extension_ring_property
  obtain ⟨padic_field_derivation, hD0, exists_det_difference_representation⟩ := @h_loc_15299 hdom
  obtain ⟨s0⟩ : Nonempty analytic_parameter_space := ⟨⟨1 / 2, by norm_num [Set.mem_Ioo]⟩⟩
  let exists_uniform_exponent_for_matrix_coefficients : Fin n → Fin 4 → ℂ := fun i => ![c0 i, c1 i, c2 i, curve_point_vanishing_of_fiber_hypotheses i]
  obtain ⟨E, φ, D, y', l', -, hy, -⟩ := hE k (FractionRing analytic_on_complex_ball) (FiniteRelationWitnesses n) Empty (analytic_relation_fraction z has_fderiv_at_im_of_has_deriv_at exists_uniform_exponent_for_matrix_coefficients)
    (fun j => padic_field_derivation (analytic_relation_fraction z has_fderiv_at_im_of_has_deriv_at exists_uniform_exponent_for_matrix_coefficients j)) Empty.elim hP.lie_102 fun G hG => by rw [← derivation_aeval_eq_sum_7 padic_field_derivation _ G, hG, map_zero]
  have hy1 : ∀ j, (y' j : FractionRing analytic_on_complex_ball) = analytic_relation_fraction z has_fderiv_at_im_of_has_deriv_at exists_uniform_exponent_for_matrix_coefficients j := fun j => (hy j).1
  have level_ne_one : ∀ j, (l' j : FractionRing analytic_on_complex_ball) = padic_field_derivation (analytic_relation_fraction z has_fderiv_at_im_of_has_deriv_at exists_uniform_exponent_for_matrix_coefficients j) := fun j => (hy j).2.1
  have hD : ∀ j, D (φ (y' j)) = φ (l' j) := fun j => (hy j).2.2
  refine ⟨D, fun i => φ (y' (.inl (i, 0))), fun i => φ (y' (.inl (i, 1))), fun i => φ (y' (.inl (i, 2))),
    fun i => φ (y' (.inl (i, 3))), fun q => φ (y' (optional_relation_witness q)), o, fun i e => φ (y' (.inr (.inl (i, e)))),
    fun G => (analytic_intermediate_field_criterion_2 z has_fderiv_at_im_of_has_deriv_at exists_uniform_exponent_for_matrix_coefficients hj φ y' hy1 s0 G).trans (hrel G), fun i =>
      ⟨analytic_ball_derivation_lift z has_fderiv_at_im_of_has_deriv_at exists_uniform_exponent_for_matrix_coefficients padic_field_derivation hD0 φ D y' l' hy1 level_ne_one hD s0 i, (fraction_field_derivation_representation z has_fderiv_at_im_of_has_deriv_at exists_uniform_exponent_for_matrix_coefficients padic_field_derivation exists_det_difference_representation φ D y' l' level_ne_one hD i).trans (hcst i),
        analytic_coordinate_field_relation_1 z has_fderiv_at_im_of_has_deriv_at exists_uniform_exponent_for_matrix_coefficients padic_field_derivation φ D y' l' level_ne_one hD i, fun hi =>
          ⟨ho i hi, analytic_coordinate_field_relation z has_fderiv_at_im_of_has_deriv_at exists_uniform_exponent_for_matrix_coefficients φ y' hy1 s0 i (o i) (hmo i hi)⟩⟩⟩

end

end AnalyticFieldExtensions_2
