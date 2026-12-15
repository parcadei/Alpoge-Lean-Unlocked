import P.ConstantH_M44363
import P.Tower_M26075
import P.VanishingOfOppositeLinearForms_M23309
import P.ExponentGrowth_M14770
import P.PrimeIndexCountEqCard_M04007
import P.FilteredSpanBound_M60705
import P.PolynomialAtlasHypotheses_M38138
import P.AdBracketEigenvalueAdd_M17587
import P.ExistsUniformRelationBounds_M72764
import P.ConstantSizeC_M35199
import P.MemIffSupportWeightLe_M28137
import P.IsTermGroupedCoefficients_M56307
import P.PolynomialDegreeHypothesisHolds_M34170
import P.EncodingSizeBounds_M89925
import P.TensorMapOfPureTensorFormula_M05968
import P.InitialTermMemWeightFiltration_M31552
import P.UniversalPolynomialCoeffZero_M79082
import P.DefinableExistsOfReindexing_M11191
import P.HermitianPairingEqTwiceNormSq_M04901
import P.PrimitiveElementConstant_M44652
import P.PolynomialCoordinateEndomorphism_M93498
import P.ExistsUniformTraceBound_M44118
import P.TruncateEqIffCoeffEq_M14500
import P.TensorPowerHeightLe_M37527
import P.NumberFieldCoordinateConditions_M43051
import P.Bounded_M85888
import P.FgAdjoinAndIsTranscendenceBasis_M11848
import P.PadicInvNormLeOfDvd_M01568
import P.IdealNormConditionHolds_M91635
import P.DivisionParametersOfSqLt_M82907
import P.ExistsSmallPrincipalMultiple_M79669
import P.BlockIndex_M33352
import P.PrimeSubmoduleBound_M80970
import P.WeightSingle_M81211
import P.FgAdjoinAndIsTranscendenceBasis_M81492
import P.ExistsValuationAdaptedCoordinates_M05060
import P.MemBinaryPadicWeightFiltrationOfLe_M40448
import P.ExistsHomogeneousPair_M42316
import P.SubmoduleMulMono_M14841
import P.CubicSplittingSizeBounds_M19687
import P.ModularPrimeConditionHolds_M78325
import P.SixteenMulPowLe_M15264
import P.PrimeModularRelation_M28769
import P.FiniteResidueCriterion_M33051
import P.PrimeResidueClassTheorem_M68042
import P.PrimeModularRelation_M29501
import P.PrimeResidueConditionHolds_M00409
import P.LogarithmicBoundData_M65696
import P.TotalDegreeConstAndCoeffLe_M28530
import P.EtaleSolutionCombinedBound_M98778
import P.ExistsNonzeroIntegerSpecialization_M38878
import P.ExistsIntegralLiftOfInteger_M71588
import P.MemBinaryPadicWeightFiltrationOfLe_M64377
import P.WittConditionOfPrimePowerWeights_M39091
import P.ExistsUpperTriangularFactor_M34259
import P.WeightMapDomain_M04260
import P.LocalSqErrorCutoffEstimate_M31250
import P.AffineChartOfStalkCondition_M73618
import P.HeightBoundOfDegreewiseEstimate_M26213

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.Tow_100
open E Ari_102 MvPolynomial
open E.finsupp_integer_weight_compatibility

theorem card_augmented_index_le {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (hn : 0 < n)
    (hna : n ≤ a)
    (hs : s ≤ a) (hak : a ≤ k) :
    Fintype.card (augmented_variable_index ι φ s) ≤ 6 * a ^ 2 ∧ Fintype.card (base_or_paired_fiber_index κ φ s) ≤ 6 * a ^ 2 ∧
      Fintype.card φ ≤ 6 * a ^ 2 ∧ n ≤ 6 * a ^ 2 ∧ s ≤ 6 * a ^ 2 ∧ 6 * a ^ 2 ≤ trace_projected_ad_mul_ad k := by
  have ha : 1 ≤ a := by omega
  have hk : 1 ≤ k := by omega
  have h_loc_20446 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have idempotent_1 : a ≤ a ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left a ha
  have h_le_5842 : a ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hak 2
  have h_le_8543 : s * Fintype.card φ ≤ a ^ 2 := by rw [sq]; exact Nat.mul_le_mul hs hφ
  have h_loc_4624 : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  simp only [trace_projected_ad_mul_ad, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

end w_arith.Tow_100

end

end

namespace w_arith.Tow_100
open E translated_modular_norm E.finite_set_log_bound

theorem filtered_lift_pow {y c a b j : ℕ} (ha : rooted_direction_relation 0 y c a) (hb : b ≤ 2 ^ j) :
    rooted_direction_relation 0 (y + j) c (a ^ b) := by
  have ha' : a ≤ 2 ^ 2 ^ (y + c) := ha
  change a ^ b ≤ 2 ^ 2 ^ (y + j + c)
  refine (Nat.pow_le_pow_left ha' b).trans ?_
  rw [← pow_mul, add_right_comm, pow_add 2 (y + c)]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hb)

end w_arith.Tow_100
