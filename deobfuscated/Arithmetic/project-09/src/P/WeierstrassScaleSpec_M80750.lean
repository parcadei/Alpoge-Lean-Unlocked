import P.ModelLiftingPrinciples_M37723
import P.HeightBoundOfLogEstimate_M43078
import P.RingExprEquivariantRadialContraction_M73376
import P.OneAddLogAbsDiscrNonneg_M13578
import P.BombieriLangConditionHolds_M31601
import P.DerivationVanishesOnBaseField_M11986
import P.ChartFiberConditionProd_M90066
import P.RegularOnOfSubset_M53582
import P.HasTrdegOverRatOfNumberField_M98780

namespace w_arith.SearchHeights_1

open V.SchemeSetting_1

theorem weierstrass_scale_spec : exceptional_or_specialization_height_bound_1 NumberFieldProjectiveHeights.weierstrass_scale := fun g P T m f a b c d e i j k l F _ _ y s =>
  (NaturalNumberBounds.tendsto_inner_completion_zero.2.2.2.1 g P T m f ⟨⟨a, b, c, d⟩, e, i⟩ ⟨j, k⟩ l F y s).imp_right fun h => by simpa using h

theorem exists_computable_counterexample_bound : polynomial_degree_condition := polynomial_degree_of_height_bound (weierstrass_scale_spec.mono NaturalNumberBounds.weierstrass_scale_le_ack) finite_matrix_condition_holds_5
  bombieri_lang_condition_holds_1 bombieri_lang_conjecture_holds_2 valuation_prime_model_exists

theorem projective_valuation_transfer : projective_valuation_iso_condition :=
  field_equiv_invariance_holds has_trdeg_over_rat_of_number_field bombieri_lang_condition_holds_1 bombieri_lang_conjecture_holds_2

theorem number_field_extension_condition_6 : adjoin_condition_of_homogeneous_separation := number_field_valuation_condition_holds_2 Hyperbolic_1.bombieri_lang_height_bound_holds projective_valuation_transfer

theorem number_field_polynomial_condition_46 : bombieri_lang_height_condition_21 :=
  admissibility_condition_holds bombieri_lang_height_bound_5 recursive_predicate_closure computable_predicate_rules ring_expr_equivariant_radial_contraction exists_computable_counterexample_bound projective_valuation_transfer number_field_extension_condition_6

end w_arith.SearchHeights_1
