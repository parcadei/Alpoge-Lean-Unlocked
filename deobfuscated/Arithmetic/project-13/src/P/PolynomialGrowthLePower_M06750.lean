import P.ExistsUniformRelationBounds_M72764
import P.VanishingOfOppositeLinearForms_M23309
import P.ExponentGrowth_M14770
import P.PrimeIndexCountEqCard_M04007
import P.FilteredSpanBound_M60705
import P.PolynomialAtlasHypotheses_M38138
import P.AdBracketEigenvalueAdd_M17587
import P.ConstantSizeC_M35199
import P.MemIffSupportWeightLe_M28137
import P.IsTermGroupedCoefficients_M56307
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
import P.ConstantH_M44363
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
import P.PolynomialDegreeHypothesisHolds_M34170

namespace w_arith.ConstantTuple_1.Sized_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2

section powers
variable {a k s : ℕ}

theorem nonarchimedean_quartic_le (k : ℕ) : 16 * k ^ 4 + 16 * k ^ 3 + 16 ≤ (2 * k + 2) ^ 4 := by
  have : (2 * k + 2) ^ 4 = 16 * k ^ 4 + 16 * k ^ 3 + 16 +
      (48 * k ^ 3 + 96 * k ^ 2 + 64 * k) := by ring
  omega

theorem polynomial_growth_le_power (hk : 1 ≤ k) (hs : s ≤ a) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ (2 * k + 2) ^ (4 * a + 11) := by
  have q := nonarchimedean_quartic_le k
  have h₁ : 960 ≤ (2 * k + 2) ^ 5 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (show 4 ≤ 2 * k + 2 by omega) 5)
  have h₂ : k ^ 2 + k ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ a :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  calc _ ≤ (2 * k + 2) ^ 5 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 2 * ((2 * k + 2) ^ 4) ^ a :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * a)]

theorem diagonal_degree_weight_le_pow (hk : 1 ≤ k) (hs : s ≤ a) : degree_weight_3 k s s ≤
    ((2 * k + 2 : ℕ) : ℝ) ^ (4 * (a + 1) + (4 * a + 11)) := by
  have h_loc_23798 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * assemble_modular_levels k) = 4 * (k : ℝ) ^ 4 := by unfold assemble_modular_levels; field_simp; ring
  have hc : tot_100 k s 1 * assemble_modular_levels k = 20 * (k : ℝ) ^ 2 * period_point_functional k s := by unfold period_point_functional; field_simp
  have q := nonarchimedean_quartic_le k
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤
      (2 * k + 2) ^ (4 * (a + 1) + (4 * a + 11)) := by
    rw [pow_add (2 * k + 2) (4 * (a + 1)), pow_mul]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega)))
          (polynomial_growth_le_power hk hs)
  unfold degree_weight_3
  rw [he, hc, complexity_factor_eq_reciprocal k s hk, mul_one_div, div_div_eq_mul_div]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  exact_mod_cast hN
end powers

end w_arith.ConstantTuple_1.Sized_1
