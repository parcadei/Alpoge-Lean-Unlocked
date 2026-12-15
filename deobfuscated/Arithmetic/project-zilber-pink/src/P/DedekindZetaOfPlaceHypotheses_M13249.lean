module
public import P.ArithmeticPlaceHypotheses_M66326
public import P.GaloisNumberFieldCondition_M71675
public import P.GaloisLogEstimate_M83457
public import P.GaloisMeasureConditionOfLog_M04788
public import P.ParameterBoundMono_M37116
public import P.GaloisBoundOfMeasureCondition_M49954
public import P.GaloisScalePrimeEstimate_M52691
public import P.ExistsConstantOfGaloisMeasure_M24888
public import P.GaloisMeasureImplication_M03564
public import P.PolarConeIsBoxCone_M96684
public import P.GaloisConditionOfMeasure_M00907
public import P.LogPowerProductLe_M25603
public import P.PrimeMeasureOfGalois_M62381
public import P.PrimeSetBoundOfSmallDelta_M98999
public import P.DedekindZetaOfPrimeWeight_M58923
public import P.GaloisPrimeWeightCondition_M48539

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125.Field.Quantitative_1

theorem galois_prime_weight_exceptional_bound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hw : galois_number_field_condition_1 L) :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → shift_set_condition (galois_prime_weight L) (exceptional_primes L) δ := by
  have h_loc_20917 : galois_measure_condition L := galois_measure_condition_of_log (galois_log_estimate (L := L))
  have h_loc_16275 : galois_measure_condition_1 L := galois_measure_condition_step h_loc_20917
  have h_loc_16300 : galois_field_measure_condition L := galois_measure_of_principle (galois_bound_of_measure_condition L h_loc_16275)
  have h_loc_21157 : galois_number_field_condition_7 L := galois_measure_implication h_loc_16275 (galois_field_of_measure_condition L h_loc_20917) h_loc_20917
  intro δ prime_bound_le hδ
  exact prime_measure_of_galois (L := L) hw h_loc_16300 h_loc_21157 (log_bound_of_galois_field_measure (L := L) h_loc_16300) (galois_condition_of_measure (L := L) h_loc_16300)
    (subspace_bound_condition.galois_condition_of_measure_1 (L := L) h_loc_16300) δ prime_bound_le hδ

theorem dedekind_zeta_of_place_hypotheses (h : ArithmeticPlaceHypotheses) : dedekind_zeta_condition_1 :=
  dedekind_zeta_of_prime_weight fun L _ _ _ δ prime_bound_le hδ =>
    prime_set_bound_of_small_delta (galois_prime_weight_condition L) prime_bound_le hδ.le
      (galois_prime_weight_exceptional_bound L (galois_field_of_place_hypotheses h L) δ prime_bound_le hδ)

end com_125.Field.Quantitative_1
