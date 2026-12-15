import P.PairedCoreHypotheses_M65686
import P.RelativeBoundsAndRelativeAbc_M05736
import P.RationalBoxApproximationOfLocalBounds_M67523

set_option autoImplicit false
namespace BasicConstructions_4
open PolynomialMethods PolynomialMethods.J Foundations_1
theorem eval_weighted_homogeneous_scale (h : ArithmeticDifferentials.FiniteScaleHypotheses) {P : Prop} (k : ∀ F, (∀ i ≤ 99, EffectiveMatrixTransfer (mem_succ_of_bounded_iteration^[i] F) ∧ valuation_reduction_principle (mem_succ_of_bounded_iteration^[i] F) ∧ exists_compatible_level_operators (mem_succ_of_bounded_iteration^[i] F)) → P) : P :=
  have o : PairedCoreHypotheses := ⟨h⟩
  (exists_explicit_unit_ratio_bounds (fixed_subfield_valuation_of_core o)).elim fun S n => use 14 fun F e g l => k (mem_succ_of_bounded_iteration^[900] F) fun i _ => by
    rw [← Function.iterate_add_apply]
    exact ⟨⟨⟨coeff_eq_zero_of_independent_powers.at g l _ (by decide) (by omega), small_range_sequence_bound e _ (by decide) (by omega)⟩, fixed_subfield_valuation_of_core o,
      (degree_generators o).at g l _ (by decide) (by omega), (finite_index_generators_1 o S n).at g l _ (by decide) (by omega),
      (theta_field_generators o S n).at g l _ (by decide) (by omega)⟩, (valuation_differential_generators_1 o).at g l _ (by decide) (by omega),
      (differential_system_of_paired_core o).at g l _ (by decide) (by omega)⟩
theorem relative_bounds_and_relative_abc (h : ArithmeticDifferentials.FiniteScaleHypotheses) : RelativeForm_1 := eval_weighted_homogeneous_scale h fun _ k => IntegralExtensionTheory.relative_bounds_and_relative_abc (padic_complex_valuation_partial_deriv h) _ (k 0 (by decide)).1
theorem exists_bezout_on_zero_locus (o : CoreConstructions.PairedCoreHypotheses) : B.finite_encoding_bound :=
  have v := U.box_parametrization_principle.quadratic_growth_remainder_bounds o
  B.ValuedSubfields_1.exists_bezout_on_zero_locus v.n1 (CoreConstructions.complex_matrix_of_core o) (CoreConstructions.siegel_zilber_pink_height_bound o) v.exists_bounded_integer_kernel_generators v.p2 v.lv v.count_le_succ_height_mul_pi v.lie_compatible_arithmetic_action v.al v.symplectic_comparison_of_auxiliary_bounds v.reindex_sigma_of_admissible v.ho v.zero_free_polydisc_iff_ring_bifiltration v.exists_valuation_comparison_family v.sp v.bounded_aeval_int
theorem vandermonde_norm_bound (h : ArithmeticDifferentials.FiniteScaleHypotheses) : denominator_number_field_valuation_condition :=
  have o := padic_complex_valuation_partial_deriv h
  eval_weighted_homogeneous_scale h fun F k => Q.rational_box_approximation_of_local_bounds (CoreConstructions.canonical_heights_of_paired_core_1 o) (CoreConstructions.lie_trace_nondegenerate_of_core o) (CoreConstructions.fiber_condition_of_paired_core o) (CoreConstructions.box_approximation_of_paired_core_1 o) (CoreConstructions.approximation_of_paired_core o)
    (CoreConstructions.box_approximation_of_paired_core o) (CoreConstructions.finite_fiber_closure_of_paired o) (CoreConstructions.box_approximation_of_paired o) (CoreConstructions.dehomogenization_coeff_of_paired_core o) (CoreConstructions.valuation_condition_of_paired_core_1 o) (exists_bezout_on_zero_locus o) (CoreConstructions.exists_symplectic_shift_of_paired_core o)
    (PolynomialMethods.F.box_parametrization_principle.map_aeval_eq_zero_of_ker_le o) (PolynomialMethods.F.box_parametrization_principle.exists_fraction_of_adjoin_eq o) F (k 0 (by decide)).1.transfer_invariant_valuation_predicate.1 (ite_102 F ▸ (k 3 (by decide)).2.1) (fou_104 F ▸ (k 4 (by decide)).1)
end BasicConstructions_4
