import P.ExistsComplementaryRankMinor_M59138
import P.TendstoOfFlatValuationTransfer_M13895
import P.EncardGeOfShortVector_M25587
import P.ExistsLipschitzRemainder_M54498
import P.HomogeneousEvalDiv_M50683
import P.ExistsIndependentSubfamilySpanEq_M08862
import P.BoundedOfLift_M51942
import P.ModelLiftingPrinciples_M33423
import P.ExistsNormalizedGenericPoint_M51526
import P.ResidueCongrMul_M76159
import P.BombieriLangConditionHolds_M31601
import P.DerivationVanishesOnBaseField_M11986
import P.HasTrdegOverRatOfNumberField_M98780

namespace w_arith.ValuedPolynomialExtensions

open V.SchemeSetting_1

theorem arithmetic_growth_of_auxiliary_bounds (h : WeightedSequenceRelations fun n => 2 ^ 2 ^ (n + 12)) : projective_valuation_matrix_condition ∧ dyadic_derivation_condition ∧ Hyperbolic_1 := by
  have exi_138 := number_field_valuation_condition_62 bombieri_lang_conjecture_holds_2
  obtain ⟨field, point, hyp⟩ := exists_complementary_rank_minor ProjectiveHeights_1.number_field_extension_condition_holds_3 (le_refl 16)
    (intermediate_field_valuation_theorem _ (fun _ => Nat.two_pow_pos _) h)
    (number_field_specialization_2 has_trdeg_over_rat_of_number_field Hyperbolic_1.Log_1.bombieri_lang_height_bound_holds exi_138)
  exact ⟨fun g M r e B X hd hX ne gen => field g M r B _ X hd hX ne fun n₀ =>
      polynomial_valuation_bound_25 exi_138 M r e X B n₀ (fun j => (hd.2.1 j).1) gen,
    fun g M r e B hd F _ _ y hy ne => (point g M r B _ hd F y hy ne).imp_right fun ⟨X, a, b, c, d, no⟩ =>
      ⟨X, a, b, c, d, fun gen => no (polynomial_valuation_bound_25 exi_138 M r e X B a (fun j => (hd.2.1 j).1) gen)⟩, hyp⟩

theorem derivations_of_transcendence_basis : SearchHeights_1.adapted_derivation_basis :=
  SearchHeights_1.valuation_support_bound bombieri_lang_height_bound_5 bombieri_lang_condition_holds_1

theorem exists_marked_curve_family : EquivariantVectorCovectorFamily := integral_intermediate_field_condition_2 derivations_of_transcendence_basis

end w_arith.ValuedPolynomialExtensions
