import P.LogHeightRatioLe_M37641
import P.MvPolynomialRestrictionHolds_M09139
import P.VariableDegreeEstimate_M96520
import P.FilteredModelLiftAeval_M72905
import P.SequenceRelationAnd_M35271
import P.ExistsNormalizedGenericPoint_M51526
import P.SearchValEqAeval_M89411
import P.DifferentialMembershipIff_M34122
import P.TransportDerivationApply_M82384
import P.LocalImplicitFunctionEstimate_M60107
import P.DifferentialMembershipIff_M77621
import P.ExistsEmbeddingTensorRetraction_M25468
import P.ExistsFieldModelOfSaturation_M79664
import P.Cone_M39539
import P.NormKroneckerEqMul_M61878
import P.ValuationRestrictionHolds_M46577
import P.SequenceRelationAnd_M33063
import P.SequenceRelationOrderedRootData_M68078
import P.CoeAevalIntermediateField_M13257
import P.ValEqAeval_M98733
import P.ResidueCongrMul_M76159
import P.BombieriLangHeightConjectureHolds_M88644

namespace w_arith.SearchHeights_1

open V.SchemeSetting_1 V.EffectiveForm_1

theorem computable_predicate_closure : ComputablePredicateClosure := variable_degree_estimate bombieri_lang_height_bound_5 recursive_predicate_closure

theorem computable_predicate_rules : ComputablePredicateRules := mv_polynomial_specialization_holds bombieri_lang_height_bound_5 computable_predicate_closure

theorem ring_expr_equivariant_radial_contraction : ComputableRingExprRules := polynomial_predicate_computable bombieri_lang_height_bound_5 computable_predicate_closure computable_predicate_rules

theorem exceptional_or_specialization_height_bound_1.mono {G G' : ℕ → ℕ} (h : exceptional_or_specialization_height_bound_1 G) (le : ∀ g, G g ≤ G' g) : exceptional_or_specialization_height_bound_1 G' :=
  fun g P T m f a b c d e i j k l F _ _ y s => (h g P T m f a b c d e i j k l F y s).imp
    (Exists.imp fun H p => ⟨p.1, (bombieri_lang_height_conjecture_holds_1 _ Unit _ _ H H).1 (le g) p.2.1, p.2.2⟩) fun p =>
      p.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le _))
        (add_nonneg zero_le_one ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)))

theorem polynomial_degree_of_height_bound {k : ℕ} (bound : exceptional_or_specialization_height_bound_1 fun g => ack k (g + 5)) (log : regular_differential_of_det_expansions)
    (basis : bombieri_lang_condition_4) (filtered_piece_le_homogeneous_image : bombieri_lang_conjecture_15) (model : regularity_on_projective_image_local_rings) : polynomial_degree_condition :=
  have dual := valuation_support_bound bombieri_lang_height_bound_5 basis
  have clear := mv_polynomial_restriction_holds bombieri_lang_height_bound_5
  intermediate_field_reduction_holds ⟨_, computable₂_ack.comp (.const k) (Primrec.nat_add.comp .id (.const 5)).to_comp,
      fun _ _ h => ack_mono_right k (Nat.add_le_add_right h 5), bound⟩ bombieri_lang_height_conjecture_holds_1 recursive_predicate_closure
    (valuation_restriction_holds_5 bombieri_lang_height_bound_5 bombieri_lang_height_conjecture_holds_1 computable_predicate_closure recursive_predicate_closure) polynomial_subspace_growth_holds
    (integral_valuation_implication_holds bombieri_lang_height_bound_5 bombieri_lang_height_conjecture_holds_1 computable_predicate_closure recursive_predicate_closure computable_predicate_rules ring_expr_equivariant_radial_contraction clear
      (polynomial_expansion_formula bombieri_lang_height_bound_5 computable_predicate_closure recursive_predicate_closure computable_predicate_rules ring_expr_equivariant_radial_contraction clear)
      (ramification_condition_holds computable_predicate_closure computable_predicate_rules ring_expr_equivariant_radial_contraction)
      (valuation_comparison_holds bombieri_lang_height_bound_5 bombieri_lang_height_conjecture_holds_1 computable_predicate_closure log dual)
      (valuation_normalization_holds bombieri_lang_height_bound_5 dual (polynomial_zero_condition_holds filtered_piece_le_homogeneous_image model))
      (local_valuation_condition_holds_1 bombieri_lang_height_bound_5) (subfield_continuity_holds bombieri_lang_height_bound_5))

end w_arith.SearchHeights_1
