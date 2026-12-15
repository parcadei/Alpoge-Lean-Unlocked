import P.VanishingOfOppositeLinearForms_M23309
import P.ExponentGrowth_M14770
import P.PrimeIndexCountEqCard_M04007
import P.FilteredSpanBound_M60705
import P.PolynomialAtlasHypotheses_M38138
import P.EventualResidueModel_M46456
import P.PreservedByAdjointTranslation_M61670
import P.FieldRangeLeOfRatiosGenerate_M07370
import P.TendstoFstUltrafilter_M98904
import P.ExistsBoundedCounterexampleCondition_M60024
import P.ExistsUniformRelationBounds_M72764
import P.ConstantSizeC_M35199
import P.PrimeIndexConditionHolds_M60053
import P.MemIffSupportWeightLe_M28137
import P.IsTermGroupedCoefficients_M56307
import P.PolynomialDegreeHypothesisHolds_M34170
import P.EncodingSizeBounds_M89925
import P.TensorMapOfPureTensorFormula_M05968
import P.MemBinaryWeightFiltrationOfLe_M67784
import P.InitialTermMemWeightFiltration_M31552
import P.UniversalPolynomialCoeffZero_M79082
import P.DefinableExistsOfReindexing_M11191
import P.PrimeFamilyIndexLe_M44421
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
import P.DiagonalComparisonConstantSpec_M99170
import P.ConstantH_M44363
import P.CubicSplittingSizeBounds_M19687
import P.ExistsCoordinateRepresentatives_M73812
import P.LogarithmicBoundData_M65696
import P.TotalDegreeConstAndCoeffLe_M28530
import P.EtaleSolutionCombinedBound_M98778

namespace w_arith.Tow_100
open E translated_modular_norm

def recursive_index_bound (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F (6 * a ^ 2) (1000 * k ^ 8) + 1)) ^ 2

end w_arith.Tow_100
