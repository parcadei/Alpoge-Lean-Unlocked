import P.HeightParameterEstimate_M41854
import P.PrimeDegreeCondition_M47634
import P.ExtensionDegreeBoundOfFunctions_M41202
import P.UnramifiedOutsideWith_M23269
import P.TorsionBound_M36443
import P.AbsDiscrLeOfEmbeddingBound_M09632
import P.NumberFieldPrimeEstimate_M50657
import P.BoundedDiscrSubsetUnion_M58567
import P.NumberFieldPrimeCondition_M64306
import P.FourCoordinatesIntegral_M41150
import P.NumberFieldIntegerEstimate_M04926
import P.ExpNatLeThreePow_M15351
import P.ExistsPrimeDivisorMemPrimeIdeal_M79783
import P.NormalClosureRestrictionIdentity_M53185
import P.ValuationReductionInTower_M67616
import P.PrimeStabilizerConditionOfMemInertia_M06117
import P.RadicalDiscriminantSupportHolds_M48006
import P.EllipticRelationDescent_M70567

section

namespace ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1 w_arith.Variants_1.ExplicitInequalities_1.Torsion_1 CountingFieldsBounds_1.subgroup_growth_polynomial_condition

theorem counts_five_exponentials_of_bound (k : WittHomogeneityHypotheses) (count : subgroup_growth_polynomial_condition.intermediate_field_bound_24 class_field_degree_bound) :
    CountsFiveExponentials_1 := by
  have core := subgroup_growth_polynomial_condition.prime_degree_estimate _ NumberFieldIdeals_1.ArithmeticModel.discriminant_dvd_rank_pow
      (subgroup_growth_polynomial_condition.intermediate_field_estimate_4 subgroup_growth_polynomial_condition.intermediate_degree_bound _ k.discriminant k.generated count)
  have h : UnramifiedOutsideWith_1 fiveExponentialsConstant_1 := fun d g m hm =>
    four_term_bounds.at_most_mono (core d g m hm) subset_rfl
        (CountingFieldsBounds_1.product_rpow_bound (class_group_condition_2.1 d g) (Nat.cast_nonneg m) _)
  exact ⟨h, subgroup_growth_polynomial_condition.number_field_prime_estimate_1 _ h, subgroup_growth_polynomial_condition.number_field_finset_bound_6 _
      (subgroup_growth_polynomial_condition.number_field_prime_estimate_1 _ h),
    subgroup_growth_polynomial_condition.number_field_prime_condition_34 _ (NumberFieldIdeals_1.ArithmeticModel.adic_valuation_criterion_1
        NumberFieldIdeals_1.ArithmeticModel.adic_valuation_condition_holds NumberFieldIdeals_1.ArithmeticModel.adic_valuation_bound) h,
            fun d l g hl K _ _ hK =>
      (subgroup_growth_polynomial_condition.number_field_integer_estimate _ (subgroup_growth_polynomial_condition.subfield_degree_estimate _
          NumberFieldIdeals_1.ArithmeticModel.radical_discriminant_support_holds NumberFieldIdeals_1.ArithmeticModel.radical_class_card_bound_holds h) d
              l g hl K hK).trans
        (CountingFieldsBounds_1.product_rpow_bound (class_group_condition_2.2 d l g) (abs_nonneg _) _)⟩

theorem five_exponentials_of_field_condition (k : WittHomogeneityHypotheses) (s : ModelLiftingPrinciples) (witt_transform_of_linear_independent : NumberFieldPolynomials_7.dedekind_domain_field_condition_2.arithmetic_polynomial_condition_107) :
    CountsFiveExponentials_1 :=
  have polynomial_family_2 := s.polynomial_family_2 k.exists_bihomogeneous_coordinates k.short
      (s.frames s.cut (s.step s.presentation_relation (s.local_exponent_sum_sub_correction k.finite_place_sum_bound) k.mono s.height witt_transform_of_linear_independent))
  have linear := s.linear k.exists_bihomogeneous_coordinates (s.speed k.exists_bihomogeneous_coordinates k.roots.dual k.roots.product k.roots.separation
    k.roots.vector (s.analytic_immersion_algebraic_dependence k.exists_bihomogeneous_coordinates (k.roots.roots k.exists_bihomogeneous_coordinates)))
  counts_five_exponentials_of_bound k (class_group_condition_holds k.generated_cotangent_of_homogeneous_system linear
    (s.eq_of_coefficient_map_eq k.roots.inertia_action_of_finite_order k.roots.coordinate_factor k.roots.split
    (s.integral k.exists_finsupp_finite_place_exponents k.radical k.roots.inertia_action_of_finite_order k.roots.strict))
        (s.count s.avoid s.cells (s.cluster k.exists_bihomogeneous_coordinates polynomial_family_2 s.nonarchimedean_bound_for_lifted_family)))

end ExplicitBounds_1.CountingFieldsBounds_1.Tow_100
