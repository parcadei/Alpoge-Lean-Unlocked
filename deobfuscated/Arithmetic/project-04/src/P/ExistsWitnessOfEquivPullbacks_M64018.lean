import P.WeightedIrreducibilityBounds_M55354
import P.ExistsUniformWitnesses_M46801
import P.ExistsUniformBoundOfInduction_M45353
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.ArithmeticFunctionFamilies
open IntermediateField GT Set UniformBounds_1 UniformBounds_1.PlaneCurveCoordinates
open DynamicalSetting_1 (base_field)
theorem uniform_points_of_ideal_extension (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (exi_145 : UniformBounds_1.mv_polynomial_elimination_condition) (uniform_bound_of_auxiliary_estimates : UniformBounds_1.intermediate_field_ideal_condition_3) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [Algebra base_field k] {n m : ℕ} (h : UniformPoints_1.SurjectiveParabolicLieEndomorphism n m)
    (exists_iterate_stable_prime_subset : GeometricReductionHypotheses k K) (t : Algebra.trdeg k K = n) (gt : GeneralType_1 k K) : Ari_100 k K m := by
  obtain ⟨k₁, K₁, fr, f₁, f₂, h_arg_12190⟩ := AlgebraicSubextensions.lifted_constraint_subspace base_field gt.1 exists_iterate_stable_prime_subset
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero base_field k₁
  exact UniformPoints_1.IntegralFieldExtensions_3.arithmetic_family_base_change exists_homogeneous_of_bounded_polynomial uniform_bound_of_auxiliary_estimates uniform_algebra_bounds_of_dehomogenization K₁.val h_arg_12190 fr (h k₁ K₁ f₁ h_arg_12190 (fr.2.symm.trans t) (exi_145 k₁ k K K₁ K₁.val f₂ fr gt))
theorem exists_witness_of_equiv_pullbacks (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (sub : UniformBounds_1.parabolic_automorphism_condition) (exi_145 : UniformBounds_1.mv_polynomial_elimination_condition) (exists_ring_model_of_product_independence : UniformBounds_1.prime_arithmetic_condition) (uniform_bound_of_auxiliary_estimates : UniformBounds_1.intermediate_field_ideal_condition_3) (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) : UniformPoints_1.polynomial_condition_of_valuation := by
  rintro ⟨f, cf, hf⟩
  obtain ⟨c, cc, hc⟩ := exists_uniform_bound_of_induction (H := UniformPoints_1.SurjectiveParabolicLieEndomorphism) (fun d m j eventually_eq_of_equal_invariants h k K _ _ _ _ _ fg exists_iterate_stable_prime_subset t gt => by
    have l := h k K fg exists_iterate_stable_prime_subset t gt
    obtain ⟨σ, _, _, z, D, exists_valuation_comparison_family, -⟩ := id l
    exact ((uniform_algebra_bounds_of_dehomogenization k K exists_valuation_comparison_family.fg σ z D exists_valuation_comparison_family m).2.2.2.2.1 l).1 j eventually_eq_of_equal_invariants) cf hf
  refine ⟨c, cc, fun n => ⟨(hc n).1, fun k K _ _ _ _ exists_iterate_stable_prime_subset le gt => ?_⟩⟩
  obtain ⟨d, z, -, -, -, tb, -⟩ := gt.2
  have t : Algebra.trdeg k K = d := tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin d)
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra base_field F) := by
    have : Algebra.IsAlgebraic ℚ base_field := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
      ⟨(IsAlgClosed.lift : base_field →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := exists_ring_model_of_product_independence.2 k K gt.1 F
  exact UniformPoints_1.IntegralFieldExtensions_3.arithmetic_function_family_descent exists_homogeneous_of_bounded_polynomial uniform_bound_of_auxiliary_estimates uniform_algebra_bounds_of_dehomogenization j gt.1 exists_iterate_stable_prime_subset fr (uniform_points_of_ideal_extension exists_homogeneous_of_bounded_polynomial exi_145 uniform_bound_of_auxiliary_estimates uniform_algebra_bounds_of_dehomogenization ((hc n).2 d (Nat.cast_le.1 (t.ge.trans le))) (exists_ring_model_of_product_independence.1 k F L K j gt.1 exists_iterate_stable_prime_subset fr).1 (fr.2.trans t)
    (sub k F L K j gt (IntermediateFieldGenerators_1.fg_of_adjoin_range_eq_top j fr.1 gt.1) (IntermediateFieldGenerators_1.is_algebraic_of_adjoin_eq_top_1 _ fr.1)))
end UniformPoints_1.ArithmeticFunctionFamilies
